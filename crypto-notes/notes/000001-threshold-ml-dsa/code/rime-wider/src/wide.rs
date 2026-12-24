//! Unsigned numbers below 2^384 in six words, least first, for the squared sides of the test and the key check. No
//! branch follows a value.
use core::hint::black_box;

/// Words of a wide number.
const WORDS: usize = 6;
/// A number below 2^384.
#[derive(Clone, Copy)]
pub(crate) struct Wide(pub [u64; WORDS]);

/// a b, for a and b below 2^128.
pub(crate) fn product(a: u128, b: u128) -> Wide {
    let mut x = [0u64; WORDS];
    x[0] = a as u64;
    x[1] = (a >> 64) as u64;
    times(Wide(x), b)
}

/// x times a, for a product below 2^384.
pub(crate) fn times(x: Wide, a: u128) -> Wide {
    let words = [a as u64, (a >> 64) as u64];
    let mut out = [0u64; WORDS];
    for k in 0..2 {
        let mut carry = 0u128;
        for j in 0..WORDS - k {
            let cur = out[j + k] as u128 + x.0[j] as u128 * words[k] as u128 + carry;
            out[j + k] = cur as u64;
            carry = cur >> 64;
        }
    }
    Wide(out)
}

/// x + y, for a sum below 2^384.
pub(crate) fn add(x: Wide, y: Wide) -> Wide {
    let mut out = [0u64; WORDS];
    let mut carry = 0u128;
    for j in 0..WORDS {
        let cur = x.0[j] as u128 + y.0[j] as u128 + carry;
        out[j] = cur as u64;
        carry = cur >> 64;
    }
    Wide(out)
}

/// x - 1 if down is 1, else x, for x above 0 when down is 1.
pub(crate) fn less_one(x: Wide, down: u64) -> Wide {
    let mut out = [0u64; WORDS];
    let mut borrow = down as u128;
    for j in 0..WORDS {
        let cur = (1u128 << 64) + x.0[j] as u128 - borrow;
        out[j] = cur as u64;
        borrow = 1 - (cur >> 64);
    }
    Wide(out)
}

/// All ones if a >= b, else 0.
pub(crate) fn reaches(a: Wide, b: Wide) -> u64 {
    let mut borrow = 0u128;
    for j in 0..WORDS {
        let cur = (1u128 << 64) + a.0[j] as u128 - b.0[j] as u128 - borrow;
        borrow = 1 - (cur >> 64);
    }
    black_box((borrow as u64).wrapping_sub(1))
}

/// |x| as an unsigned number, and all ones if x is negative, else 0.
pub(crate) fn magnitude(x: i128) -> (u128, u64) {
    let sign = (x >> 127) as u128;
    (((x as u128) ^ sign).wrapping_sub(sign), black_box(sign as u64))
}
