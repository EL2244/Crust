//! Fixed point with 127 fractional bits. No step branches on a value, since values can be secret.
use core::hint::black_box;

/// 1 as a working value.
pub(crate) const ONE: u128 = 1 << 127;
/// ONE over k!, rounded down.
const INVERSE: [u128; 16] = inverses();

const fn inverses() -> [u128; 16] {
    let mut out = [ONE; 16];
    let (mut k, mut factorial) = (1, 1u128);
    while k < 16 {
        factorial *= k as u128;
        out[k] = ONE / factorial;
        k += 1;
    }
    out
}

/// The product of two working values, low by less than four units. The true product must lie below 2.
#[inline(always)]
pub(crate) fn mul(a: u128, b: u128) -> u128 {
    let (a1, a0) = (a >> 64, a & 0xffff_ffff_ffff_ffff);
    let (b1, b0) = (b >> 64, b & 0xffff_ffff_ffff_ffff);
    (a1.wrapping_mul(b1) << 1).wrapping_add(a1.wrapping_mul(b0) >> 63).wrapping_add(a0.wrapping_mul(b1) >> 63)
}

/// All ones if the bit is 1, and zero if it is 0. black_box keeps the compiler from reading the mask as a condition.
#[inline(always)]
pub(crate) fn mask(bit: u64) -> u128 {
    let word = black_box(bit.wrapping_neg());
    (u128::from(word) << 64) | u128::from(word)
}
/// a under a mask of ones, and b under a mask of zeros.
#[inline(always)]
pub(crate) fn choose(mask: u128, a: u128, b: u128) -> u128 {
    let (word, differ) = (mask as u64, a ^ b);
    let high = (b >> 64) as u64 ^ (word & (differ >> 64) as u64);
    (u128::from(high) << 64) | u128::from(b as u64 ^ (word & differ as u64))
}

/// The even and the odd part of the series of exp(x), to degree 2 n + 1.
#[inline(always)]
fn series(x: u128, n: usize) -> (u128, u128) {
    let square = mul(x, x);
    let (mut even, mut odd) = (INVERSE[2 * n], INVERSE[2 * n + 1]);
    for step in 0..n {
        let k = n - 1 - step;
        even = INVERSE[2 * k].wrapping_add(mul(even, square));
        odd = INVERSE[2 * k + 1].wrapping_add(mul(odd, square));
    }
    (even, mul(odd, x))
}

/// Exp: exp(y) and exp(-y) for y = 2^s x, with n at most 7. exp(y) must lie below 2.
#[inline(always)]
pub(crate) fn exp_both(x: u128, s: u32, n: usize) -> (u128, u128) {
    let (even, odd) = series(x, n);
    let (mut up, mut down) = (even.wrapping_add(odd), even.wrapping_sub(odd));
    for _ in 0..s {
        up = mul(up, up);
        down = mul(down, down);
    }
    (up, down)
}

/// The second value of Exp alone.
#[inline(always)]
pub(crate) fn exp_down(x: u128, s: u32, n: usize) -> u128 {
    let (even, odd) = series(x, n);
    let mut down = even.wrapping_sub(odd);
    for _ in 0..s {
        down = mul(down, down);
    }
    down
}

/// The integer of twelve bytes from place at on.
#[inline(always)]
pub(crate) fn coin(b: &[u8], at: usize) -> u128 {
    let mut word = [0u8; 16];
    word[..12].copy_from_slice(&b[at..at + 12]);
    u128::from_le_bytes(word)
}

#[cfg(feature = "trial-rows")]
pub mod units;
