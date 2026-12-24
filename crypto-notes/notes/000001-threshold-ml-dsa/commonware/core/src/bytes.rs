//! Fixed-width fields.

use crate::{DIGEST, Digest};
use alloc::vec::Vec;

/// Whether two strings are equal. All strings here are public.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    let mut equal = a.len() == b.len();
    let mut i = 0;
    while equal && i < a.len() {
        equal = a[i] == b[i];
        i += 1;
    }
    equal
}

/// Appends `value` in eight bytes, the most significant first.
pub fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_be_bytes());
}

/// Reads eight bytes at `at`, the most significant first. The caller has checked the length.
pub fn get_u64(input: &[u8], at: usize) -> u64 {
    let mut value: u64 = 0;
    let mut i = 0;
    while i < 8 {
        value = (value << 8) | input[at + i] as u64;
        i += 1;
    }
    value
}

/// Appends a count below 65,536 in two bytes, the most significant first.
pub fn put_u16(out: &mut Vec<u8>, value: usize) {
    out.push((value >> 8) as u8);
    out.push(value as u8);
}

/// Reads the count in the first two bytes. The caller has checked the length.
pub fn get_u16(input: &[u8]) -> usize {
    (input[0] as usize) * 256 + input[1] as usize
}

/// Reads a digest at `at`. The caller has checked the length.
pub fn get_digest(input: &[u8], at: usize) -> Digest {
    let mut out = [0u8; DIGEST];
    out.copy_from_slice(&input[at..at + DIGEST]);
    out
}
