//! Tests of the comparison.
#![allow(missing_docs)]
use super::*;

fn same_reads_each_bit_and_the_length() {
    let a: Vec<u8> = (0..65).collect();
    assert!(same(&a, &a.clone()) && same(&[], &[]) && !same(&a, &a[..64]));
    for bit in 0..8 * a.len() {
        let mut b = a.clone();
        b[bit / 8] ^= 1 << (bit % 8);
        assert!(!same(&a, &b));
    }
}

pub const ALL: &[(&str, fn())] =
    &[("same_reads_each_bit_and_the_length", same_reads_each_bit_and_the_length)];
