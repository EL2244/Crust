//! A value that is formed twice and compared, in a small model with no crate behind it. A party weighs its share, a
//! vector modulo q, and sends the sum under a pad only if a second forming agrees. The forming has no side effect, so
//! the compiler may keep one call where both read the same values. The fault makes the share read as zeros
//! for one forming (eight loads) or for both. The adversary gains if the reply leaves on zeros, and so shows the pad.
//! A test that plants its fault in the first result sees a refusal, also where one forming alone is left.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "guards/strike.rs"]
mod strike;

use attacks_general::report;
use std::hint::black_box;
use strike::{Place, apart, struck};

#[global_allocator]
static ALLOCATOR: strike::Paged = strike::Paged;

const Q: u64 = 8_380_417;
const PAD: u64 = 1_234_567;
type Share = [u32; 8];

#[inline(never)]
fn weighed(share: &Share) -> u64 {
    share.iter().zip(1..).fold(0u64, |sum, (&x, w)| sum.wrapping_add(u64::from(x).wrapping_mul(w)) % Q)
}

#[inline(never)]
fn plain(share: &Share, pad: u64) -> Option<u64> {
    let first = weighed(share);
    (first == weighed(share)).then(|| first.wrapping_add(pad) % Q)
}

#[inline(never)]
fn barred(share: &Share, pad: u64) -> Option<u64> {
    let first = weighed(share);
    (first == weighed(black_box(share))).then(|| first.wrapping_add(pad) % Q)
}

/// The plain form with the hook of a test, which changes the first result.
#[inline(never)]
fn hooked(share: &Share, pad: u64) -> Option<u64> {
    let first = weighed(share) ^ black_box(1);
    (first == weighed(share)).then(|| first.wrapping_add(pad) % Q)
}

#[test]
fn a_fault_in_a_forming() {
    let share = apart(|| Box::new(black_box([7_000_001; 8])));
    for (play, call, reads, expected) in [
        ("control, no fault", plain as fn(&Share, u64) -> Option<u64>, 0..0, false),
        ("no barrier, the first forming is struck", plain, 1..9, true),
        ("no barrier, a test plants its fault in the first result", hooked, 0..0, false),
        ("a barrier, the first forming is struck", barred, 1..9, false),
        ("a barrier, both formings are struck", barred, 1..17, true),
    ] {
        let (reply, count) = struck(Place::of(&*share), &[0; 32], reads, 1, || call(&share, black_box(PAD)));
        let end = if reply.is_some() { "the reply leaves" } else { "refused" };
        report(play, reply == Some(PAD), expected, &format!("{end}, {count} loads of the eight values"));
    }
}
