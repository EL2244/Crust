//! Two states at once with NEON.
use crate::keccak::Lanes;
use crate::keccak::Wide;
use crate::keccak::rounds;
use core::arch::aarch64::*;
#[derive(Clone, Copy)]
struct N(uint64x2_t);
impl Lanes for N {
    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        // SAFETY: NEON is part of the build's target.
        unsafe { Self(veorq_u64(a.0, b.0)) }
    }
    #[inline(always)]
    fn xor5(a: Self, b: Self, c: Self, d: Self, e: Self) -> Self {
        // SAFETY: as xor.
        unsafe { Self(veorq_u64(veorq_u64(veorq_u64(a.0, b.0), veorq_u64(c.0, d.0)), e.0)) }
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(a: Self) -> Self {
        const { assert!(L > 0 && L < 64 && L + R == 64) }
        // A shift left by L, then the shift right by R inserted into the low L bits.
        // SAFETY: as xor.
        unsafe { Self(vsriq_n_u64::<R>(vshlq_n_u64::<L>(a.0), a.0)) }
    }
    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        // vbicq_u64(c, b) is c & !b.
        // SAFETY: as xor.
        unsafe { Self(veorq_u64(a.0, vbicq_u64(c.0, b.0))) }
    }
    #[inline(always)]
    fn splat(x: u64) -> Self {
        // SAFETY: as xor.
        unsafe { Self(vdupq_n_u64(x)) }
    }
}
/// The states at and at + 1 of s.
///
/// # Safety
/// at is even and below 8.
pub(crate) unsafe fn two(s: &mut Wide, at: usize, rc: &[u64]) {
    let at = at & 6;
    // SAFETY: NEON is part of the build's target.
    let mut v = [N(unsafe { vdupq_n_u64(0) }); 25];
    for w in 0..25 {
        // SAFETY: at is even and at most 6, so words at, at + 1 of each eight-word row lie within it.
        v[w] = N(unsafe { vld1q_u64(s[w][at..].as_ptr()) })
    }
    rounds::<N>(&mut v, rc);
    for w in 0..25 {
        // SAFETY: as the loads: two words within row s[w].
        unsafe { vst1q_u64(s[w][at..].as_mut_ptr(), v[w].0) }
    }
}
