//! Arithmetic modulo p' = 2^20 - 3, the modulus of shares, masks and responses on small groups.
use core::hint::black_box;

pub(crate) const PRIME: u32 = (1 << 20) - 3;
const P: u64 = PRIME as u64;
const LOW: u64 = (1 << 20) - 1;

/// One fold, since 2^20 is 3.
#[inline(always)]
fn fold(x: u64) -> u64 {
    (x >> 20).wrapping_mul(3).wrapping_add(x & LOW)
}
/// x modulo the prime: three folds bring x below twice the prime, and one subtraction follows.
pub(crate) fn reduce(x: u64) -> u32 {
    let less = fold(fold(fold(x))).wrapping_sub(P);
    less.wrapping_add(P & black_box(less >> 63).wrapping_neg()) as u32
}
/// The same for a signed x of size below 2^61.
pub(crate) fn reduce_signed(x: i64) -> u32 {
    reduce(x.wrapping_add((P << 42) as i64) as u64)
}
/// a b modulo the prime.
pub(crate) fn mul(a: u32, b: u32) -> u32 {
    reduce(u64::from(a).wrapping_mul(u64::from(b)))
}
/// The inverse of a public x that the prime does not divide.
pub(crate) fn inverse(x: u32) -> u32 {
    let (mut base, mut e, mut acc) = (x, P - 2, 1u32);
    while e > 0 {
        if e & 1 == 1 {
            acc = mul(acc, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    acc
}

#[cfg(feature = "trial-rows")]
pub mod units;
