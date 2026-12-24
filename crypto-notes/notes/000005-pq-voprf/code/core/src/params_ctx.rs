//! Everything that is derived from a suite's constants alone.

use crate::fp::{Fp, FpCtx};
use crate::fp_lanes::pow_all;
use crate::linalg::{scatter, slot_base, to_ntt};
use crate::nizk::params_a;
use crate::nizk_a::ParamsA;
use crate::params::{Suite, FP_BYTES, FP_LIMBS};
use crate::ring::Ring;
use crate::params_prf::{PRF_G, PRF_L, PRF_P, TP0_256, TP0_64, Y0_256, Y0_64};
use crate::slot::Slots;
use crate::zq::Zq;
use alloc::vec::Vec;

/// An element of F_p.
pub type F = Fp<FP_LIMBS>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    Deserialize,
    InvalidKey,
    InvalidInput,
    InvalidRequest,
    Verify,
    Blind,
    KeyGen,
}

pub struct Ctx {
    pub s: Suite,
    pub rg: Ring,
    pub fc: FpCtx<FP_LIMBS>,
    pub sl: Slots<FP_LIMBS>,
    /// t and t^-1 in R_q, on values.
    pub th: Vec<u64>,
    pub tinv: Vec<u64>,
    pub pa: ParamsA,
    /// PRF_G, here so that the check value of a key covers it.
    pub g: [u64; PRF_G.len()],
}

fn log2(n: usize) -> usize {
    let mut k = 0;
    while (1usize << k) < n {
        k += 1;
    }
    k
}

fn widen(a: &[i32]) -> Vec<i64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() {
        out.push(a[i] as i64);
        i += 1;
    }
    out
}

fn inverses(rg: &Ring, a: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() {
        out.push(rg.zq.inv(a[i]));
        i += 1;
    }
    out
}

/// An element of R_d as an element of R_q, on values.
pub fn embed(rg: &Ring, s: usize, a: &[i64]) -> Vec<u64> {
    let mut up = alloc::vec![0i64; rg.n];
    scatter(a, 0, s, &mut up);
    to_ntt(rg, &up)
}

impl Ctx {
    pub fn new(s: &Suite) -> Ctx {
        let psi = Zq::new(s.q).pow(s.prim, (s.q - 1) / (2 * s.deg as u64));
        let rg = Ring::new(s.q, psi, log2(s.deg));
        let fc = FpCtx::new(&PRF_P, FP_BYTES);
        let t = widen(&s.t[0..s.d]);
        let y0 = if s.d == 256 { Y0_256 } else { Y0_64 };
        let tp0 = if s.d == 256 { TP0_256 } else { TP0_64 };
        let sl = Slots::new(&fc, &t, &fc.from_wide(&y0), &fc.from_wide(&tp0));
        let th = embed(&rg, s.s, &t);
        let tinv = inverses(&rg, &th);
        let pa = params_a(s, &rg.zq);
        Ctx { s: *s, rg, fc, sl, th, tinv, pa, g: PRF_G }
    }

    /// Coefficients in n, m and tau m ring elements.
    pub fn len_n(&self) -> usize {
        self.s.n * self.s.deg
    }

    pub fn len_m(&self) -> usize {
        self.s.m * self.s.deg
    }

    pub fn len_beta(&self) -> usize {
        self.s.tau * self.s.m * self.s.deg
    }

    /// Slots in one ciphertext.
    pub fn slots_per_ct(&self) -> usize {
        self.s.m * self.s.s
    }

    /// Entries of A.
    pub fn a_entries(&self) -> usize {
        self.s.n * self.s.n
    }

    /// z^g.
    pub fn chi(&self, z: &F) -> F {
        self.fc.pow_pub(z, &self.g)
    }

    /// chi of every entry.
    pub fn chi_all(&self, z: &[F]) -> Vec<F> {
        pow_all(&self.fc, z, &self.g)
    }

    /// y^l for every entry.
    pub fn order_all(&self, y: &[F]) -> Vec<F> {
        pow_all(&self.fc, y, &PRF_L)
    }

    /// y^(l - 1) for every entry: the inverse of a value of chi.
    pub fn inv_image_all(&self, y: &[F]) -> Vec<F> {
        let mut e = PRF_L;
        e[0] -= 1;
        pow_all(&self.fc, y, &e)
    }

    /// The field elements in the slots of ring elements with integer coefficients a.
    pub fn slots(&self, a: &[i64]) -> Vec<F> {
        let n = a.len() / self.s.d;
        let mut out = Vec::new();
        let mut j = 0;
        while j < n {
            let off = slot_base(self.s.deg, self.s.s, j);
            out.push(self.sl.pi(&self.fc, a, off, self.s.s));
            j += 1;
        }
        out
    }

    /// The number of hashed chunks.
    pub fn chunks(&self) -> usize {
        (self.s.slots - self.s.n_main + self.s.fold - 1) / self.s.fold
    }

    /// fold_u(z) of SPEC.md 9.3.
    pub fn fold(&self, z: &[F], u: usize) -> F {
        let lo = self.s.n_main + u * self.s.fold;
        let end = lo + self.s.fold;
        let hi = if end < self.s.slots { end } else { self.s.slots };
        self.fc.fold(&z[lo..hi])
    }

    /// fold_u(z) for every chunk u.
    pub fn folds(&self, z: &[F]) -> Vec<F> {
        let n = self.chunks();
        let mut out = Vec::new();
        let mut u = 0;
        while u < n {
            out.push(self.fold(z, u));
            u += 1;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn logarithms_round_up() {
        assert_eq!([1, 2, 3, 4, 5, 256, 257].map(log2), [0, 1, 2, 2, 3, 8, 9]);
    }
}
