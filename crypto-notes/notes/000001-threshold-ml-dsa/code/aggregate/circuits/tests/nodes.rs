//! One node of a tree under SHA-512 is the node that eight lanes give.
#![allow(unsafe_code)]
use aggregate_circuits::boolean::merkle::{DIG, Tag, node_at, nodes8};
use aggregate_circuits::boolean::simd::{V, splat, store};
use aggregate_circuits::outer::hash::NO_SALT;

fn lane(v: V) -> u64 {
    let mut out = [0; 8];
    // SAFETY: out holds the eight words that store writes.
    unsafe { store(out.as_mut_ptr(), v) };
    out[3]
}

#[test]
fn one_node_under_sha512_is_that_of_the_lanes() {
    let tag = Tag { level: 0xc504_0107, salt: NO_SALT, start: Some([3; 8]) };
    let children = Vec::from_iter((1..=2 * DIG as u64).map(|x| x << 40 | x));
    let eight = nodes8(tag, 2, splat(5), |side, k| splat(children[side * DIG + k]));
    assert_eq!(eight.map(lane), node_at(tag, 2, 5, &children));
}
