//! Elements of F, the field of half 0, on eight lanes of 52-bit multiplies (AVX-512 IFMA): the sums of
//! products that the ring check's prover forms, reduced by the caller.

use super::*;

/// Eight elements of F, one vector of eight 64-bit lanes for each coordinate. The lanes hold integers
/// congruent to the coordinates, and their bounds are the caller's to keep.
#[derive(Copy, Clone)]
#[repr(C, align(64))]
pub struct F8(pub [V; DF]);
/// Eight elements of F stored as 32-bit coordinates.
#[derive(Copy, Clone, Default)]
#[repr(C, align(32))]
pub struct F8s(pub [[u32; 8]; DF]);
// SAFETY: F8s holds only u32 and has no padding, since its size is a multiple of its alignment, so every bit
// pattern is an F8s.
unsafe impl crate::boolean::simd::Pod for F8s {}
/// A constant c of F prepared for multiplication: entry DF - 1 + d is coordinate d of c, and entry DF - 1 - d
/// is NU times coordinate DF - d, all below q.
#[derive(Copy, Clone)]
pub struct Mat(pub [u64; 2 * DF - 1]);
impl F8 {
    /// Eight zeros.
    #[inline(always)]
    pub fn zero() -> F8 {
        F8([vz(); DF])
    }
    /// The eight elements of s.
    #[inline(always)]
    pub fn load(s: &F8s) -> F8 {
        // SAFETY: s.0[t] is a [u32; 8], the 32 bytes that load32 reads.
        F8(crate::boolean::arr::from_fn(|t| unsafe { load32(s.0[t].as_ptr()) }))
    }
    /// Writes the low 32 bits of each lane to s.
    #[inline(always)]
    pub fn store(self, s: &mut F8s) {
        for t in 0..DF {
            // SAFETY: s.0[t] is a [u32; 8], the 32 bytes that store32 writes.
            unsafe { store32(s.0[t].as_mut_ptr(), self.0[t]) }
        }
    }
    /// The eight elements. The lanes must be canonical, below q.
    #[inline]
    pub fn to_array(self) -> [F; 8] {
        let mut s = F8s::default();
        self.store(&mut s);
        crate::boolean::arr::from_fn(|i| G(crate::boolean::arr::from_fn(|t| s.0[t][i])))
    }
    /// The lane-wise sum, unreduced.
    #[inline(always)]
    #[expect(clippy::should_implement_trait, reason = "the sum is not reduced, so it is no field addition")]
    pub fn add(self, o: F8) -> F8 {
        F8(crate::boolean::arr::from_fn(|t| vadd(self.0[t], o.0[t])))
    }
    /// Adds a b to self, unreduced: each lane gains at most DF NU |a| |b|, and NU |a| |b| must stay below
    /// 2^52, the width of mac's product.
    #[inline(always)]
    pub fn add_prod(&mut self, a: F8, b: F8) {
        const { assert!(NU == 2) };
        let n: [V; DF] = crate::boolean::arr::map(b.0, |x| vadd(x, x));
        for t in 0..DF {
            for u in 0..DF {
                self.0[t] = mac(self.0[t], a.0[u], if u <= t { b.0[t - u] } else { n[t + DF - u] });
            }
        }
    }
    /// Adds a m to self for a constant m in Mat's form, unreduced: each lane gains at most DF q |a|.
    #[inline(always)]
    pub fn add_mat(&mut self, a: F8, m: &Mat) {
        for t in 0..DF {
            for u in 0..DF {
                self.0[t] = mac(self.0[t], a.0[u], sp(m.0[DF - 1 + t - u]));
            }
        }
    }
    /// Adds x f to self, for lanes x of the base field and the coordinates f of a constant below q: each lane
    /// gains at most q |x|.
    #[inline(always)]
    pub fn add_base(&mut self, x: V, f: &[u64; DF]) {
        for t in 0..DF {
            self.0[t] = mac(self.0[t], x, sp(f[t]));
        }
    }
}
/// The coordinates of f as 64-bit words.
pub fn wide(f: F) -> [u64; DF] {
    crate::boolean::arr::map(f.0, u64::from)
}
