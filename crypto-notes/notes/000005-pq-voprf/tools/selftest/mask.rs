//! Constant-time masks and selection.

use sylvanite_ct::barrier64;

/// All ones if the low bit of `bit` is set, else zero.
#[inline(always)]
pub fn mask64(bit: u64) -> u64 {
    0u64.wrapping_sub(barrier64(bit & 1))
}

/// `a` if the low bit of `bit` is set, else `b`.
#[inline(always)]
pub fn select64(bit: u64, a: u64, b: u64) -> u64 {
    let m = mask64(bit);
    (a & m) | (b & !m)
}
