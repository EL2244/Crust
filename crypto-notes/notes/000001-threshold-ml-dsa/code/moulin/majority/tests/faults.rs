//! Honest runs, which still sign under each change in faults.tsv. The variable FULL adds many keys and a large
//! committee, for the changes that act there alone.
mod common;

use common::run::{World, framed};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_majority::committee::Task;

enum Next {
    /// The first parties, so many of them, move the key to a committee of T of N.
    Move(u8, usize, usize),
    /// A batch on the first parties: their count, attempts, packing, holders, and attempts in each phase.
    Batch(u8, usize, usize, usize, usize),
    /// The number of the next session.
    At(u64),
}
use Next::{At, Batch, Move};

fn full() -> bool {
    std::env::var_os("FULL").is_some()
}

/// A key in the session after this number, and then the steps. For each batch it gives the attempts that were not
/// void and the count of signatures.
fn run(sealed: bool, t: usize, n: usize, number: u64, steps: &[Next]) -> Vec<(Vec<u8>, usize)> {
    let (mut world, mut meter) = (World::new(n + 16, Seeds::Fixed("faults")), Meter::new(n + 16));
    (world.sealed, world.count) = (sealed, number);
    let (committee, mut first, mut next, mut out) = (world.committee(t, 0, n), 0, n, Vec::new());
    let mut on = world.keygen(&mut meter, &committee, 0).ok().expect("key generation");
    let key = on.key.bytes().to_vec();
    for step in steps {
        match *step {
            At(number) => world.count = number - 1,
            Move(size, t, n) => {
                let (set, to) = (Vec::from_iter(1..=size), world.committee(t, next, n));
                on = world.reshare(&mut meter, &on, first, &set, &to, next).ok().expect("resharing");
                (first, next) = (next, next + n);
            }
            Batch(size, attempts, k, w, phase) => {
                let task = Task::batch(&on, &Vec::from_iter(1..=size), attempts, k, w).expect("task");
                let mut batch = world.prepare(&mut meter, &on, first, task.clone()).ok().expect("batch");
                let (left, mut signed) = (batch.left(), 0);
                for numbers in left.chunks(phase) {
                    let got =
                        world.sign(&mut meter, &mut batch, first, &task, numbers, &framed(b"", numbers));
                    for signature in got.ok().expect("online phase") {
                        stock::assert_verifies(&key, b"", numbers, &signature);
                        signed += 1;
                    }
                }
                out.push((left, signed));
            }
        }
    }
    out
}

fn signs(sealed: bool, t: usize, n: usize, steps: &[Next]) {
    for (left, signed) in run(sealed, t, n, 0, steps) {
        assert!(8 * signed >= left.len(), "{signed} of {}", left.len());
    }
}

/// Plain batches of 32, up to the first with a void attempt before its last four. It tells whether this came.
fn until_void() -> bool {
    (16..56).any(|number| {
        let (left, signed) = run(false, 3, 3, 0, &[At(number), Batch(3, 32, 0, 0, 4)]).remove(0);
        assert!(signed >= 4);
        (0..28).any(|a| !left.contains(&a))
    })
}

#[test]
fn long_plain_batches() {
    until_void();
    signs(true, 3, 3, &[Batch(3, 32, 0, 0, 1)]);
}

#[test]
fn control_of_the_void_attempt() {
    assert!(until_void());
}

#[test]
fn packed_batches() {
    signs(false, 3, 7, &[Batch(7, 16, 3, 3, 2)]);
    signs(true, 3, 5, &[Batch(5, 32, 2, 3, 1)]);
}

#[test]
fn moved_keys() {
    signs(true, 5, 5, &[Batch(5, 8, 0, 0, 2), Move(5, 3, 5), Batch(5, 8, 2, 3, 1)]);
    signs(false, 3, 5, &[Move(5, 5, 7), Batch(5, 8, 0, 0, 1), Move(5, 3, 4), Batch(4, 8, 0, 0, 2)]);
}

#[test]
fn many_keys() {
    let keys = if full() { 60 } else { 0 };
    let signed = (0..keys).map(|k| run(false, 3, 3, 16 * k, &[Batch(3, 4, 0, 0, 4)])[0].1 as u64);
    assert!(signed.sum::<u64>() >= keys);
}

#[test]
fn a_large_committee() {
    if full() {
        signs(true, 65, 65, &[Batch(65, 8, 0, 0, 1)]);
    }
}
