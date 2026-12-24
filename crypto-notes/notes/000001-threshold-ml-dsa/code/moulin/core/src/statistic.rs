//! The scalar rejection test. With the nonce x, u = sum_b scale_b x_b s_b* and the Gram values G of the key, the
//! parties open v = -12 (<c, u> + (cc*)_0 G_0 + 2 sum_(0 < i < 128) (cc*)_i G_i) + E + r mod P, which is
//! 6 alpha theta + E + r. Once c is public, v is linear in shared values, and this module gives the factors.
//!
//! In slots, <c, u> is 1/256 of the sum over k of slot 255 - k of c times slot k of u. The key enters as s = m + d, for
//! a shared mask m and a public d, so u is the product of x with m, made ahead, plus a public map of x.
use crate::dist::{CELL_LOG, CELLS, COORDINATES};
use crate::field::{Fp, Scalar};
use crate::ntt::{self, N};
use crate::params::{POLYNOMIALS, Params};

/// The place of the Gram values among the values that v reads. Before them stand the 2,816 slots of x, by polynomial,
/// and the 256 slots of the product of x with m.
pub const GRAM: usize = COORDINATES + N;
/// The place of E + r, which is the last.
pub const MASKED_NOISE: usize = GRAM + 128;

/// The factor on the terms of the key: 6 alpha theta = -3 (2 <x, a> + |a|^2) for the shift a_b = 2 scale_b c s_b.
pub const WEIGHT: i64 = -12;

/// The factor on G_i. cc* and G are self-conjugate, so each i above 0 stands for two coefficients.
fn gram_weight(cc: &[i64; N], i: usize) -> Fp {
    Fp::small(WEIGHT * cc[i] * if i == 0 { 1 } else { 2 })
}

/// The factors on the slots of u.
fn on_cross(c: &[i64; N]) -> Vec<Fp> {
    let (mut slots, mut factors) = (Vec::with_capacity(N), Vec::with_capacity(N));
    for i in 0..N {
        slots.push(Fp::small(c[i]));
    }
    ntt::forward(&mut slots);
    turned(&mut factors, Fp::small(WEIGHT) * Fp::small(N as i64).inv(), &slots);
    factors
}

/// Appends the weight times slot 255 - k for each k.
fn turned(out: &mut Vec<Fp>, weight: Fp, slots: &[Fp]) {
    for k in 0..N {
        out.push(weight * slots[N - 1 - k]);
    }
}

/// Appends the factors on the slots of one polynomial of x, for its scale and the slots of its d.
fn on_nonce(out: &mut Vec<Fp>, on_u: &[Fp], scale: Fp, d: &[Fp]) {
    for k in 0..N {
        out.push(on_u[k] * scale * d[N - 1 - k]);
    }
}

fn on_gram(out: &mut Vec<Fp>, cc: &[i64; N]) {
    for i in 0..N / 2 {
        out.push(gram_weight(cc, i));
    }
}

/// The factors for scaled Gram values.
fn factors(params: &Params, c: &[i64; N], cc: &[i64; N], d: &[Fp]) -> Vec<Fp> {
    assert!(d.len() == COORDINATES, "d has 2,816 slots");
    let (on_u, mut out) = (on_cross(c), Vec::with_capacity(MASKED_NOISE + 1));
    for b in 0..POLYNOMIALS {
        on_nonce(&mut out, &on_u, Fp::small(params.scale(b)), &d[N * b..N * b + N]);
    }
    out.extend_from_slice(&on_u);
    on_gram(&mut out, cc);
    out.push(Fp::ONE);
    out
}

/// v in the clear, from u and the Gram values as integers.
#[cfg(any(test, feature = "testing"))]
pub fn plain(c: &[i64; N], cc: &[i64; N], u: &[i64], gram: &[i64], e: u64, r: u64) -> Fp {
    let sum = (0..N).fold(Fp::ZERO, |sum, i| sum + Fp::small(c[i]) * Fp::small(u[i]));
    let grams = (0..128).fold(Fp::ZERO, |sum, i| sum + gram_weight(cc, i) * Fp::small(gram[i]));
    Fp::small(WEIGHT) * sum + grams + Fp::small(e as i64) + Fp::small(r as i64)
}

/// The first and the last value of cell j.
pub fn ends(j: usize) -> [u64; 2] {
    let lo = (j as u64) << CELL_LOG;
    let next = lo + (1 << CELL_LOG);
    [lo, if next < Fp::MODULUS { next } else { Fp::MODULUS } - 1]
}

/// The cells that v admits: those whose every value r puts v - r mod P in the window. The accept bit is 1 just if the
/// cell of the mask is admitted, so it is a sum of the shared one-hot bits of the cell.
pub fn admitted(params: &Params, v: Fp) -> [bool; CELLS] {
    let mut admitted = [false; CELLS];
    for j in 0..CELLS {
        let ends = ends(j);
        let (up, down) = ((v - Fp::small(ends[0] as i64)).value(), (v - Fp::small(ends[1] as i64)).value());
        admitted[j] = params.window[0] <= down && down <= up && up < params.window[1];
    }
    admitted
}

/// The cell of a mask.
#[cfg(any(test, feature = "testing"))]
pub fn cell(r: u64) -> usize {
    (r >> CELL_LOG) as usize
}

/// The form in which a protocol stores the Gram values of its key. A wrong scale still gives signatures, with a bias
/// that no run shows, so a protocol must store and read them in one form. No type ties the two sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gram {
    /// Gamma = g_1^2 Gamma_1 + g_2^2 Gamma_2, which binds the key to one parameter set.
    Scaled,
    /// Gamma' = Gamma/g_1^2, which serves all sets with one ratio of the scales.
    ScaleFree,
}

impl Gram {
    /// The weights of the parts of s1 and of s2 in the stored values.
    pub fn weights(self, params: &Params) -> [i64; 2] {
        let (first, second) = (params.scales[0], params.scales[1]);
        let ratio = (second as u64 / first as u64) as i64;
        match self {
            Gram::Scaled => [first * first, second * second],
            Gram::ScaleFree => [1, ratio * ratio],
        }
    }

    /// The factor from the stored values to Gamma, which v reads.
    fn to_scaled(self, params: &Params) -> Fp {
        match self {
            Gram::Scaled => Fp::ONE,
            Gram::ScaleFree => Fp::small(params.scales[0] * params.scales[0]),
        }
    }

    /// The factor from the stored values to Gamma', which the key test reads.
    pub fn to_scale_free(self, params: &Params) -> Fp {
        match self {
            Gram::Scaled => Fp::small(params.scales[0] * params.scales[0]).inv(),
            Gram::ScaleFree => Fp::ONE,
        }
    }
}

/// The factor of v on each value that it reads, for a challenge c with cc = cc*, the slots of d and Gram values in
/// this form.
pub fn factors_on(gram: Gram, params: &Params, c: &[i64; N], cc: &[i64; N], d: &[Fp]) -> Vec<Fp> {
    let (mut out, scale) = (factors(params, c, cc, d), gram.to_scaled(params));
    for i in GRAM..MASKED_NOISE {
        out[i] = out[i] * scale;
    }
    out
}

#[cfg(test)]
mod tests;
