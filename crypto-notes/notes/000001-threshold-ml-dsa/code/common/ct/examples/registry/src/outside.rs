//! A crate from crates.io for the control. The report knows one by the folders registry/src.
use std::hint::black_box;

#[inline(never)]
pub fn product(x: u64) {
    black_box(f64::from_bits(x) * 1.5);
}

/// The remainder is a call of code in integers.
#[inline(never)]
pub fn remainder(x: u64) {
    black_box(f64::from_bits(x << 32) % 0.75);
}
