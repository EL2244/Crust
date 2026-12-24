//! Eight elements of the field F of moraine-flat.md, section 2, held coordinate by coordinate in vector lanes.
//! The degree and the nonresidue are those of the verifier's F, with X^DEG = NU.
//! Sums may run unreduced, and each method states the growth that it adds to the lanes.
use aggregate_simd::isa::*;
use engine::boolean::arr;
use engine::lattice::fq::V;
use engine::lattice::fq::csub;
use engine::lattice::fq::load32;
use engine::lattice::fq::mac;
use engine::lattice::fq::red52;
use engine::lattice::fq::red64;
use engine::lattice::fq::sp;
use engine::lattice::fq::store32;
use engine::lattice::fq::vadd;
use engine::lattice::fq::vsub;
use engine::lattice::fq::vz;
use flat_verify::fq::DEGREE as DEG;
use flat_verify::fq::F;
use flat_verify::fq::NONRESIDUE as NU;
use flat_verify::fq::Q;
use flat_verify::fq::mulq;

/// Eight elements of F, one vector for each coordinate; the caller tracks the bounds on the lanes.
#[derive(Copy, Clone)]
#[repr(C, align(64))]
pub struct F8(
    /// Coordinate t of the eight elements, one element in each 64-bit lane.
    pub [V; DEG],
);
/// Eight elements of F stored as 32-bit coordinates.
#[derive(Copy, Clone, Default)]
#[repr(C, align(32))]
pub struct F8s(
    /// Coordinate t of element i is at `[t][i]`.
    pub [[u32; 8]; DEG],
);
// SAFETY: F8s holds only u32 and has no padding (its size is a multiple of its alignment), so every bit pattern is an F8s.
unsafe impl engine::boolean::simd::Pod for F8s {}
/// A constant prepared for multiplication, with all entries below q.
#[derive(Copy, Clone)]
pub struct Mat(
    /// Entry `[DEG - 1 + d]` is coordinate d, and entry `[DEG - 1 - d]` is NU times coordinate DEG - d.
    pub [u64; 2 * DEG - 1],
);
impl Mat {
    /// Prepares the constant f for `F8::add_mat` and `F8::mul_mat`.
    pub fn new(f: F) -> Mat {
        Mat(arr::from_fn(|i| if i >= DEG - 1 { f.0[i + 1 - DEG] } else { mulq(f.0[i + 1], NU) } as u64))
    }
}
impl F8 {
    /// Eight zero elements.
    #[inline(always)]
    pub fn zero() -> F8 {
        F8([vz(); DEG])
    }
    /// Eight copies of f.
    #[inline(always)]
    pub fn splat(f: F) -> F8 {
        F8(arr::map(f.0, |x| sp(x as u64)))
    }
    /// Loads eight elements from their 32-bit coordinates.
    #[inline(always)]
    pub fn load(s: &F8s) -> F8 {
        // SAFETY: s.0[t] is a [u32; 8], the 32 bytes that load32 reads.
        F8(arr::from_fn(|t| unsafe { load32(s.0[t].as_ptr()) }))
    }
    /// Stores the low 32 bits of each lane.
    #[inline(always)]
    pub fn store(self, s: &mut F8s) {
        for t in 0..DEG {
            // SAFETY: s.0[t] is a [u32; 8], the 32 bytes that store32 writes.
            unsafe { store32(s.0[t].as_mut_ptr(), self.0[t]) }
        }
    }
    /// Returns the eight elements; the lanes must be canonical, below q.
    #[inline]
    pub fn to_array(self) -> [F; 8] {
        let mut s = F8s::default();
        self.store(&mut s);
        arr::from_fn(|i| F(arr::from_fn(|t| s.0[t][i])))
    }
    /// Lane-wise sum, unreduced.
    #[inline(always)]
    pub fn add(self, o: F8) -> F8 {
        F8(arr::from_fn(|t| vadd(self.0[t], o.0[t])))
    }
    /// Computes self - o + k q lane by lane; each lane of o must be at most k q.
    #[inline(always)]
    pub fn sub_k(self, o: F8, k: u64) -> F8 {
        F8(arr::from_fn(|t| vsub(vadd(self.0[t], sp(k * u64::from(Q))), o.0[t])))
    }
    /// Adds a b unreduced, at most DEG NU |a| |b| a lane; NU |a| |b| must stay below 2^52.
    #[inline(always)]
    pub fn add_prod(&mut self, a: F8, b: F8) {
        const { assert!(NU == 7 || NU == 2) }
        // n holds NU b, the coefficients that wrap past X^DEG.
        let n: [V; DEG] =
            arr::map(b.0, |x| if NU == 7 { vsub(_mm512_slli_epi64::<3>(x), x) } else { vadd(x, x) });
        for t in 0..DEG {
            for u in 0..DEG {
                self.0[t] = mac(self.0[t], a.0[u], if u <= t { b.0[t - u] } else { n[t + DEG - u] });
            }
        }
    }
    /// Adds a times the constant m unreduced, at most DEG q |a| a lane.
    #[inline(always)]
    pub fn add_mat(&mut self, a: F8, m: &Mat) {
        for t in 0..DEG {
            for u in 0..DEG {
                self.0[t] = mac(self.0[t], a.0[u], sp(m.0[DEG - 1 + t - u]));
            }
        }
    }
    /// Adds x f for lanes x of the base field, at most q |x| a lane.
    #[inline(always)]
    pub fn add_base(&mut self, x: V, f: &[u64; DEG]) {
        for t in 0..DEG {
            self.0[t] = mac(self.0[t], x, sp(f[t]));
        }
    }
    /// Reduces each lane below 2^52 into `[0, 2q)`.
    #[inline(always)]
    pub fn red52(self) -> F8 {
        F8(arr::map(self.0, red52))
    }
    /// Reduces each lane of any 64-bit value into `[0, 2q)`.
    #[inline(always)]
    pub fn red64(self) -> F8 {
        F8(arr::map(self.0, red64))
    }
    /// Maps each lane from `[0, 2q)` to `[0, q)`.
    #[inline(always)]
    pub fn canon(self) -> F8 {
        F8(arr::map(self.0, csub))
    }
    /// Product with the constant m into `[0, 2q)`; lanes of self may reach 7q, so DEG q |a| < 2^52.
    #[inline(always)]
    pub fn mul_mat(self, m: &Mat) -> F8 {
        let mut a = F8::zero();
        a.add_mat(self, m);
        a.red52()
    }
    /// Product into `[0, 2q)`; the lanes of both factors may reach 2q.
    #[inline(always)]
    pub fn mul(self, o: F8) -> F8 {
        let mut a = F8::zero();
        a.add_prod(self, o);
        a.red64()
    }
    /// Sum of the eight elements, for lanes of any 64-bit value.
    pub fn hsum(self) -> F {
        self.red64().canon().to_array().into_iter().sum()
    }
}
/// The coordinates of f as 64-bit words, the form that `F8::add_base` takes.
pub fn wide(f: F) -> [u64; DEG] {
    arr::map(f.0, u64::from)
}

#[cfg(test)]
mod tests;
