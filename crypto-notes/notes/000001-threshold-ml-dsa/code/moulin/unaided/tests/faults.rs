//! Honest runs, which still sign under each change in faults.tsv. The variable FULL adds many keys and large
//! committees, for the changes that act there alone. No run meets the rare cases of b06 and b23.
mod common;

use common::{Group, LOPSIDED, STANDARD, batch, keygen, last_signers, lucky, reshare, sign};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_unaided::Crs;
use moulin_unaided::engine::{Engine, Lattice, Plain};

const SEEDS: Seeds = Seeds::Fixed("faults");

fn full() -> bool {
    std::env::var_os("FULL").is_some()
}

fn key<E: Engine + Send>(crs: &mut Crs, size: (usize, usize), set: u8, number: u64) -> Group {
    lucky(|k| keygen::<E>(&mut Meter::new(size.1), crs, size, set, SEEDS, number + k)).unwrap()
}

fn moved<E: Engine + Send>(crs: &mut Crs, old: &Group, size: (usize, usize)) -> Group {
    let (mut meter, signers) = (Meter::new(old.shares.len() + size.1), last_signers(old));
    let new = lucky(|k| reshare::<E>(&mut meter, crs, old, &signers, size, SEEDS, k)).unwrap();
    assert_eq!(old.key.public_key(), new.key.public_key());
    new
}

/// A batch whose attempts sign in pairs. It gives the attempts that were not void and the count of signatures.
fn spent<E: Engine + Send>(
    crs: &mut Crs,
    group: &Group,
    set: &[u8],
    attempts: u8,
    number: u64,
) -> (Vec<u8>, usize) {
    let mut meter = Meter::new(group.first + group.shares.len());
    let mut ready = lucky(|k| batch::<E>(&mut meter, crs, group, set, attempts, SEEDS, number + k)).unwrap();
    let (left, mut signed) = (ready.coordinator.left(), 0);
    for pair in left.rchunks(2) {
        for signature in sign(&mut meter, &mut ready, pair, b"m").unwrap() {
            stock::assert_verifies(group.key.public_key(), b"", b"m", &signature);
            signed += 1;
        }
    }
    (left, signed)
}

fn signs<E: Engine + Send>(size: (usize, usize), set: u8, to: Option<(usize, usize)>, attempts: u8) {
    let mut crs = Crs::new();
    let old = key::<E>(&mut crs, size, set, 0);
    let group = if let Some(to) = to { moved::<E>(&mut crs, &old, to) } else { old };
    let signed = spent::<E>(&mut crs, &group, &last_signers(&group), attempts, 0).1;
    assert!(8 * signed >= attempts as usize, "{signed} of {attempts}");
}

/// Batches of 32, up to the first with a void attempt before its last four. It tells whether this came.
fn until_void() -> bool {
    let mut crs = Crs::new();
    let group = key::<Plain>(&mut crs, (2, 3), STANDARD, 0);
    (1..41).any(|number| {
        let (left, signed) = spent::<Plain>(&mut crs, &group, &[2, 3], 32, number);
        assert!(signed >= 4);
        (0..28).any(|a| !left.contains(&a))
    })
}

#[test]
fn a_moved_key() {
    signs::<Plain>((2, 3), STANDARD, Some((4, 5)), 8);
    signs::<Plain>((4, 5), LOPSIDED, Some((2, 3)), 12);
}

#[test]
fn long_batches() {
    signs::<Plain>((2, 3), LOPSIDED, None, 20);
    until_void();
}

#[test]
fn control_of_the_void_attempt() {
    assert!(until_void());
}

#[test]
fn more_signers() {
    signs::<Plain>((6, 7), STANDARD, None, 16);
}

#[test]
fn the_lattice_engine() {
    signs::<Lattice>((2, 2), STANDARD, Some((2, 3)), 12);
}

#[test]
fn many_keys() {
    let (mut crs, mut signed, keys) = (Crs::new(), 0, if full() { 60 } else { 0 });
    for k in 0..keys {
        let group = key::<Plain>(&mut crs, (2, 2), STANDARD, 16 * k);
        signed += spent::<Plain>(&mut crs, &group, &[1, 2], 4, 0).1 as u64;
    }
    assert!(signed >= keys);
}

#[test]
fn large_committees() {
    if full() {
        signs::<Plain>((71, 71), 3, None, 8);
        signs::<Plain>((2, 66), STANDARD, Some((2, 3)), 8);
        let mut crs = Crs::new();
        let group = key::<Plain>(&mut crs, (2, 33), 2, 0);
        assert!(spent::<Plain>(&mut crs, &group, &Vec::from_iter(1..=33), 8, 0).1 > 0);
    }
}
