//! Tests for accumulator insertion and deletion proofs: a forged first insertion
//! is rejected, honest insertions still pass, and a deletion that empties a leaf
//! produces a proof that verifies.

use cess_pois_rust::acc::file_manage::DEFAULT_LEVEL;
use cess_pois_rust::acc::generate_acc;
use cess_pois_rust::acc::multi_level_acc::{
    verify_delete_update, verify_insert_update, MutiLevelAcc, WitnessNode,
};
use cess_pois_rust::acc::RsaKey;
use num_bigint_dig::BigUint;
use num_traits::One;
use sha2::{Digest, Sha256};
use std::path::PathBuf;
use std::sync::Arc;

// A fixed 2048-bit modulus keeps the tests fast and repeatable. Nobody needs
// to keep its factors secret here: the tests check the update rules, not the
// strong RSA assumption.
fn test_key() -> RsaKey {
    let n = (BigUint::one() << 2048usize) - BigUint::from(159u32);
    RsaKey::new(n, BigUint::from(3u32))
}

fn elems(from: u32, to: u32) -> Vec<Vec<u8>> {
    (from..to)
        .map(|i| Sha256::digest(i.to_be_bytes()).to_vec())
        .collect()
}

struct TempAcc {
    dir: PathBuf,
    acc: Arc<MutiLevelAcc>,
}

impl Drop for TempAcc {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.dir).ok();
    }
}

fn new_acc(name: &str) -> TempAcc {
    let dir = std::env::temp_dir().join(format!("acc-updates-{name}-{}", std::process::id()));
    std::fs::remove_dir_all(&dir).ok();
    std::fs::create_dir_all(&dir).unwrap();
    let acc = MutiLevelAcc::new(dir.to_str().unwrap(), test_key()).unwrap();
    TempAcc { dir, acc }
}

// The prover commits each accepted update before it starts the next one.
fn commit(acc: &MutiLevelAcc) {
    assert!(acc.update_snapshot());
}

fn value(acc: &MutiLevelAcc) -> Vec<u8> {
    acc.get_snapshot().accs.value.clone()
}

#[test]
fn honest_first_insertion_verifies() {
    let t = new_acc("first-honest");
    let old = value(&t.acc);
    let added = elems(0, 256);
    let (exist, accs) = t.acc.add_elements_and_proof(added.clone()).unwrap();
    assert!(
        exist.acc.is_none(),
        "a first insertion has a one-entry chain"
    );
    assert!(verify_insert_update(
        test_key(),
        Some(Box::new(exist)),
        added,
        accs,
        old
    ));
}

#[test]
fn forged_first_insertion_is_rejected() {
    let key = test_key();
    let t = new_acc("first-forged");
    let old = value(&t.acc);
    let added = elems(0, 256);
    let (exist, accs) = t.acc.add_elements_and_proof(added.clone()).unwrap();

    // Keep the honest leaf and build the middle and top from an unrelated element.
    let g = key.g.to_bytes_be();
    let fake_mid = generate_acc(&key, &g, vec![Sha256::digest(b"unrelated").to_vec()]).unwrap();
    let mut forged = accs.clone();
    forged[1] = fake_mid.clone();
    forged[2] = generate_acc(&key, &g, vec![fake_mid]).unwrap();
    assert!(!verify_insert_update(
        key.clone(),
        Some(Box::new(exist.clone())),
        added.clone(),
        forged,
        old.clone()
    ));

    // A wrong top value over an honest middle is rejected as well.
    let mut forged_top = accs;
    forged_top[DEFAULT_LEVEL - 1] = g;
    assert!(!verify_insert_update(
        key,
        Some(Box::new(exist)),
        added,
        forged_top,
        old
    ));
}

#[test]
fn second_insertion_still_verifies() {
    let t = new_acc("second");
    t.acc.add_elements_and_proof(elems(0, 256)).unwrap();
    commit(&t.acc);
    let old = value(&t.acc);
    let added = elems(256, 512);
    let (exist, accs) = t.acc.add_elements_and_proof(added.clone()).unwrap();
    assert!(verify_insert_update(
        test_key(),
        Some(Box::new(exist)),
        added,
        accs,
        old
    ));
}

#[test]
fn deletion_that_empties_a_leaf_verifies() {
    let key = test_key();
    let t = new_acc("delete");
    t.acc.add_elements_and_proof(elems(0, 256)).unwrap();
    commit(&t.acc);
    t.acc.add_elements_and_proof(elems(256, 512)).unwrap();
    commit(&t.acc);

    // Deleting part of the first leaf keeps it non-empty.
    let old = value(&t.acc);
    let (mut exist, accs) = t.acc.delete_elements_and_proof(8).unwrap();
    assert!(verify_delete_update(
        key.clone(),
        &mut exist,
        elems(0, 8),
        accs,
        &old
    ));
    commit(&t.acc);

    // Deleting the rest empties the leaf, so its new value is g.
    let old = value(&t.acc);
    let (mut exist, accs) = t.acc.delete_elements_and_proof(248).unwrap();
    assert_eq!(accs[0], key.g.to_bytes_be());
    assert!(verify_delete_update(
        key,
        &mut exist,
        elems(8, 256),
        accs,
        &old
    ));
}

#[test]
fn extra_acc_path_entry_is_rejected() {
    let key = test_key();
    let t = new_acc("extra-entry");
    t.acc.add_elements_and_proof(elems(0, 256)).unwrap();
    commit(&t.acc);
    let old = value(&t.acc);
    let added = elems(256, 512);
    let (exist, mut accs) = t.acc.add_elements_and_proof(added.clone()).unwrap();
    commit(&t.acc);

    // The verifiers store the last entry of acc_path as the new accumulator, so
    // an unchecked extra entry would replace it with any value.
    accs.push(key.g.to_bytes_be());
    assert!(!verify_insert_update(
        key.clone(),
        Some(Box::new(exist)),
        added,
        accs,
        old
    ));

    let old = value(&t.acc);
    let (mut exist, mut accs) = t.acc.delete_elements_and_proof(8).unwrap();
    accs.push(key.g.to_bytes_be());
    assert!(!verify_delete_update(
        key,
        &mut exist,
        elems(0, 8),
        accs,
        &old
    ));
}

#[test]
fn chain_longer_than_acc_path_does_not_panic() {
    let key = test_key();
    let t = new_acc("long-chain");
    t.acc.add_elements_and_proof(elems(0, 256)).unwrap();
    commit(&t.acc);
    let old = value(&t.acc);
    let added = elems(256, 512);
    let (exist, _) = t.acc.add_elements_and_proof(added.clone()).unwrap();

    // Put a placeholder entry under the honest chain. Its parent's value equals
    // its witness, so the chain check skips it, and the chain now has one link
    // more than acc_path has levels. Every acc_path value is built so that the
    // per-level checks pass, which leaves the out-of-range read as the only stop.
    let start = Sha256::digest(b"placeholder").to_vec();
    let mut accs = vec![generate_acc(&key, &start, added.clone()).unwrap()];
    accs.push(generate_acc(&key, &exist.elem, vec![accs[0].clone()]).unwrap());
    accs.push(generate_acc(&key, &exist.wit, vec![accs[1].clone()]).unwrap());
    let long = WitnessNode {
        elem: start,
        wit: exist.elem.clone(),
        acc: Some(Box::new(exist)),
    };
    assert!(!verify_insert_update(
        key,
        Some(Box::new(long)),
        added,
        accs,
        old
    ));
}
