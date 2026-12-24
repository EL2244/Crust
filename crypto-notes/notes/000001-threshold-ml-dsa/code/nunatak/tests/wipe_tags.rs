//! The key tags clear their sums of products on the stack of a caller that forms them itself.
#![cfg(feature = "parts")]
#![allow(unsafe_code)]
#[path = "common/frames.rs"]
mod frames;

use frames::{DEPTH, below, dead, fill};
use nunatak::tags::{self, Chi};
use std::hint::black_box;

/// Whether the dead frames of a call hold 64 words in a row of the size of a sum of products, 2^32 to 2^50.
fn sums_left<T>(call: impl FnOnce() -> T) -> bool {
    let mut stack = vec![0; DEPTH - 512];
    fill();
    black_box(below(call));
    dead(&mut stack);
    let sized = |word: &[u8; 8]| (1 << 32..1 << 50).contains(&u64::from_ne_bytes(*word));
    stack.as_chunks::<8>().0.windows(64).any(|run| run.iter().all(sized))
}

fn run() {
    let (chi, masks) = (Chi::of(&[1; 32], &[2; 64]), tags::key_masks(&[1; 32], &[2; 64]));
    let piece = |n: u32| (1..=n).map(|i| i * 5003).collect::<Vec<u32>>();
    let (s1, s2) = (piece(1280), piece(1536));
    assert!(!sums_left(|| tags::key_tags(&chi, &masks, &s1, &s2)));
    assert!(sums_left(|| black_box(&mut [0u64; 256]).fill(1 << 47)), "the control");
}

#[test]
fn key_tags_leave_no_sum_on_the_stack() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}
