//! Four lanes of u32 with NEON. The module is built only where NEON is part of the target.
use crate::register::fq::Md;
use crate::register::fq::Q;
use crate::register::v32::V32;
use core::arch::aarch64::*;

#[derive(Clone, Copy)]
pub(crate) struct N<const M: u32 = Q>(uint32x4_t);

impl<const M: u32> V32 for N<M> {
    const W: usize = 4;
    const MD: Md = Md::of(M);
    /// The sums of lanes 0 and 1, and of lanes 2 and 3.
    type Acc = (uint64x2_t, uint64x2_t);
    #[inline(always)]
    fn load(p: &[u32], at: usize) -> Self {
        // SAFETY: NEON, and the slice has the words that the access touches.
        unsafe { Self(vld1q_u32(p[at..at + 4].as_ptr())) }
    }
    #[inline(always)]
    fn store(self, p: &mut [u32], at: usize) {
        // SAFETY: NEON, and the slice has the words that the access touches.
        unsafe { vst1q_u32(p[at..at + 4].as_mut_ptr(), self.0) }
    }
    #[inline(always)]
    fn splat(x: u32) -> Self {
        // SAFETY: NEON.
        unsafe { Self(vdupq_n_u32(x)) }
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        // SAFETY: NEON.
        unsafe { Self(vaddq_u32(self.0, b.0)) }
    }
    #[inline(always)]
    fn sub(self, b: Self) -> Self {
        // SAFETY: NEON.
        unsafe { Self(vsubq_u32(self.0, b.0)) }
    }
    #[inline(always)]
    fn mont(self, b: Self) -> Self {
        // SAFETY: NEON.
        unsafe {
            let lo = vmull_u32(vget_low_u32(self.0), vget_low_u32(b.0));
            Self::acc_redc((lo, vmull_high_u32(self.0, b.0)))
        }
    }
    #[inline(always)]
    fn mont_s(self, b: Self) -> Self {
        self.mont(b)
    }
    #[inline(always)]
    fn lower(self) -> Self {
        // SAFETY: NEON.
        unsafe {
            let mut x = self.0;
            for _ in 0..if M == Q { 1 } else { 2 } {
                let h = vshrq_n_u32::<23>(x);
                let l = vandq_u32(x, vdupq_n_u32(0x7f_ffff));
                let up = if M == Q { vshlq_n_u32::<13>(h) } else { vshlq_n_u32::<17>(h) };
                x = vaddq_u32(l, vsubq_u32(up, h))
            }
            Self(x)
        }
    }
    #[inline(always)]
    fn canon(self) -> Self {
        // x - M wraps above x when x < M, so the minimum picks the right one. SAFETY: NEON.
        unsafe { Self(vminq_u32(self.0, vsubq_u32(self.0, vdupq_n_u32(M)))) }
    }
    #[inline(always)]
    fn acc_zero() -> Self::Acc {
        // SAFETY: NEON.
        unsafe { (vdupq_n_u64(0), vdupq_n_u64(0)) }
    }
    #[inline(always)]
    fn acc_mac((lo, hi): Self::Acc, a: Self, b: Self) -> Self::Acc {
        // SAFETY: NEON.
        unsafe {
            let lo = vmlal_u32(lo, vget_low_u32(a.0), vget_low_u32(b.0));
            (lo, vmlal_high_u32(hi, a.0, b.0))
        }
    }
    #[inline(always)]
    fn acc_redc((lo, hi): Self::Acc) -> Self {
        // SAFETY: NEON.
        unsafe {
            let (low, q) = (vuzp1q_u32(vreinterpretq_u32_u64(lo), vreinterpretq_u32_u64(hi)), vdupq_n_u32(M));
            let m = vmulq_u32(low, vdupq_n_u32(Self::MD.qn));
            let lo = vmlal_u32(lo, vget_low_u32(m), vget_low_u32(q));
            let hi = vmlal_high_u32(hi, m, q);
            Self(vuzp2q_u32(vreinterpretq_u32_u64(lo), vreinterpretq_u32_u64(hi)))
        }
    }
}
