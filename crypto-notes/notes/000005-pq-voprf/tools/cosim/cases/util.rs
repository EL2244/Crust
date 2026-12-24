//! Helpers for the cases.
use alloc::vec::Vec;

/// n words from a xorshift generator.
pub fn words(seed: u64, n: usize) -> Vec<u64> {
    let mut s = seed | 1;
    let mut r = Vec::new();
    let mut i = 0;
    while i < n {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        r.push(s);
        i += 1;
    }
    r
}

pub fn below(seed: u64, n: usize, q: u64) -> Vec<u64> {
    let mut r = words(seed, n);
    let mut i = 0;
    while i < n {
        r[i] %= q;
        i += 1;
    }
    r
}

pub fn bytes(seed: u64, n: usize) -> Vec<u8> {
    let w = words(seed, n);
    let mut r = Vec::new();
    let mut i = 0;
    while i < n {
        r.push((w[i] >> 32) as u8);
        i += 1;
    }
    r
}

pub fn widen(b: &[u8]) -> Vec<u64> {
    let mut r = Vec::new();
    let mut i = 0;
    while i < b.len() {
        r.push(b[i] as u64);
        i += 1;
    }
    r
}

pub fn unsigned(b: &[i64]) -> Vec<u64> {
    let mut r = Vec::new();
    let mut i = 0;
    while i < b.len() {
        r.push(b[i] as u64);
        i += 1;
    }
    r
}

pub fn opt(x: Option<u64>, out: &mut Vec<u64>) {
    match x {
        Some(v) => {
            out.push(1);
            out.push(v)
        }
        None => out.push(0),
    }
}
