//! Negative and regression tests for the space proof verifier and the audit
//! round checker. A valid proof is still accepted: the full prove-and-verify
//! path is exercised by the lab, which generates a real file set.

use cess_pois_rust::acc::multi_level_acc::{verify_mutilevel_acc_for_batch, WitnessNode};
use cess_pois_rust::acc::RsaKey;
use cess_pois_rust::pois::challenge::new_challenge_handle;
use cess_pois_rust::pois::prove::{MhtProof, SpaceProof};
use cess_pois_rust::pois::verify::Verifier;
use num_bigint_dig::BigUint;
use sha2::{Digest, Sha256};

const ID: [u8; 32] = [7; 32];
const TEE: [u8; 32] = [0; 32];

// The shape checks run before any accumulator maths, so a toy key is enough.
fn toy_key() -> RsaKey {
    RsaKey::new(BigUint::from(3233u32), BigUint::from(2u32))
}

fn verifier_with_256_files() -> (Verifier, Vec<i64>) {
    let v = Verifier::new(8, 1024, 64);
    v.register_prover_node(&ID, toy_key(), &[2], 0, 256);
    (v, vec![8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199])
}

// Each entry passes the per-entry index and Merkle checks: the index matches
// the challenge and the root is the hash of the empty label with an empty path.
// Only the list lengths are wrong, so a rejection comes from the length check.
fn space_proof(chals: &[i64], files: usize, per_file: usize) -> SpaceProof {
    let row: Vec<MhtProof> = chals[..per_file]
        .iter()
        .map(|&c| MhtProof {
            index: c as _,
            ..Default::default()
        })
        .collect();
    SpaceProof {
        left: 1,
        right: 257,
        proofs: vec![row; files],
        roots: vec![Sha256::digest(b"").to_vec(); files],
        wit_chains: vec![WitnessNode::default(); files],
    }
}

#[test]
fn empty_space_proof_is_rejected() {
    let (v, chals) = verifier_with_256_files();
    let node = v.get_node(&ID).unwrap();
    let mut proof = space_proof(&chals, 0, 0);
    let err = v.verify_space(&node, chals, &mut proof).unwrap_err();
    assert!(err.to_string().contains("does not cover"), "{err}");
}

#[test]
fn partial_space_proof_is_rejected() {
    let (v, chals) = verifier_with_256_files();
    let node = v.get_node(&ID).unwrap();
    let mut proof = space_proof(&chals, 1, chals.len());
    let err = v.verify_space(&node, chals, &mut proof).unwrap_err();
    assert!(err.to_string().contains("does not cover"), "{err}");
}

#[test]
fn short_inner_list_is_an_error_not_a_panic() {
    let (v, chals) = verifier_with_256_files();
    let node = v.get_node(&ID).unwrap();
    let mut proof = space_proof(&chals, 256, chals.len() - 1);
    let err = v.verify_space(&node, chals, &mut proof).unwrap_err();
    assert!(err.to_string().contains("does not cover"), "{err}");
}

#[test]
fn empty_witness_batch_does_not_verify() {
    assert!(!verify_mutilevel_acc_for_batch(&toy_key(), 1, vec![], &[2]));
}

#[test]
fn witness_without_parent_is_rejected() {
    // Index 1 is inside a leaf, so it must carry its leaf accumulator.
    let wits = vec![WitnessNode::default(), WitnessNode::default()];
    assert!(!verify_mutilevel_acc_for_batch(&toy_key(), 1, wits, &[2]));
}

#[test]
fn audit_rounds_match_the_prover() {
    // Same vector as the tutorial's check script: these ranges come from the
    // crate's prover and ceseal's verifier accepts them.
    let chal: Vec<i64> = (1000..1008).collect();
    let mut check = new_challenge_handle(&ID, &TEE, &chal, 0, 10240, 3).expect("3 rounds fit");
    assert!(check(&[], 2561, 2817), "round 1");
    assert!(check(&[1; 32], 4353, 4609), "round 2");
    assert!(check(&[2; 32], 8449, 8705), "round 3");
}

#[test]
fn wrong_audit_range_is_rejected() {
    let chal: Vec<i64> = (1000..1008).collect();
    let mut check = new_challenge_handle(&ID, &TEE, &chal, 0, 10240, 3).unwrap();
    assert!(!check(&[], 2562, 2817));
}

#[test]
fn round_starting_at_front_skips_the_deleted_file() {
    // front = 257, rear = 512: one set, so the hash can only pick it and the
    // raw start is 257 = front. File 257 was deleted, so the round starts at 258.
    let chal: Vec<i64> = (1000..1008).collect();
    let mut check = new_challenge_handle(&ID, &TEE, &chal, 257, 512, 1).unwrap();
    assert!(check(&[], 258, 513));
}

#[test]
fn long_prior_hash_does_not_panic() {
    let chal: Vec<i64> = (1000..1008).collect();
    let mut check = new_challenge_handle(&ID, &TEE, &chal, 0, 10240, 3).unwrap();
    assert!(check(&[], 2561, 2817));
    // Go's copy() keeps the first 32 bytes. A 64-byte hash must behave the same.
    let mut long = vec![1u8; 32];
    long.extend_from_slice(&[9; 32]);
    assert!(check(&long, 4353, 4609));
}
