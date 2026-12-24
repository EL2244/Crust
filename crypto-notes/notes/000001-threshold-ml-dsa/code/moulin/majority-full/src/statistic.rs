//! The scalar rejection test on public values: the factors of v on an attempt's stored values, and the cells
//! that an opened v admits (section 7 of the signing layer).
//!
//! v = -12 (sum_i c_i u_i + cc_0 Γ_0 + 2 sum_(i = 1 to 127) cc_i Γ_i) + E + r, where cc = c c^* and u = sum_b
//! g_b x_b s_b^*. The sum over i of c_i u_i is the constant term of c^* u, so in the NTT domain it is 1/256
//! of the sum over k of NTT value 255 - k of c times NTT value k of u. With s = m + d, for the mask m and the
//! public difference d, NTT value k of u is that of the product of x with m, plus, for each polynomial b, g_b
//! times NTT value k of x_b times NTT value 255 - k of d_b.
use crate::dist::{CELL_LOG, CELLS, COORDINATES};
use crate::field::{Fp, Scalar};
use crate::ntt::{self, N};
use crate::params::{POLYNOMIALS, Params};

/// Offset of Γ in the values that v reads. In order these are the 2,816 NTT values of the nonce x (value k of
/// polynomial b at 256b + k), the 256 NTT values of the product of x with the mask, the 128 values of Γ, and
/// E + r at `MASKED_NOISE`.
pub const GRAM: usize = COORDINATES + N;
pub const MASKED_NOISE: usize = GRAM + 128;

/// The weight of v on the challenge's sums.
pub const WEIGHT: i64 = -12;

/// The weight of Γ_i in v: -12 cc_0 at i = 0, and -24 cc_i above.
fn gram_weight(cc: &[i64; N], i: usize) -> Fp {
    Fp::small(WEIGHT * cc[i] * if i == 0 { 1 } else { 2 })
}

/// The factors of v on the NTT values of u: -12/256 times NTT value 255 - k of c at place k.
fn on_cross(c: &[i64; N]) -> Vec<Fp> {
    let (mut slots, mut factors) = (Vec::with_capacity(N), Vec::with_capacity(N));
    for i in 0..N {
        slots.push(Fp::small(c[i]));
    }
    ntt::forward(&mut slots);
    turned(&mut factors, Fp::small(WEIGHT) * Fp::small(N as i64).inv(), &slots);
    factors
}

/// Appends the weight times NTT value 255 - k, for each k.
fn turned(out: &mut Vec<Fp>, weight: Fp, slots: &[Fp]) {
    for k in 0..N {
        out.push(weight * slots[N - 1 - k]);
    }
}

/// Appends the factors of v on the NTT values of one polynomial of x, given its scale g and the NTT values of
/// its part of d.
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

/// The factor of v on each value listed at `GRAM`, for the parameter set, a challenge c with cc = c c^*, and
/// the NTT values of d.
pub fn factors(params: &Params, c: &[i64; N], cc: &[i64; N], d: &[Fp]) -> Vec<Fp> {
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

/// The ends of cell j, both included: lo = 2^37 j and hi = min(lo + 2^37, P) - 1.
pub fn ends(j: usize) -> [u64; 2] {
    let lo = (j as u64) << CELL_LOG;
    let next = lo + (1 << CELL_LOG);
    [lo, if next < Fp::MODULUS { next } else { Fp::MODULUS } - 1]
}

/// Whether v admits each cell. With up = (v - lo) mod P and down = (v - hi) mod P, a cell is admitted if wlo
/// <= down <= up < whi, so that v - r lies in the window for every r of the cell, with no wrap.
pub fn admitted(params: &Params, v: Fp) -> [bool; CELLS] {
    let mut admitted = [false; CELLS];
    for j in 0..CELLS {
        let ends = ends(j);
        let (up, down) = ((v - Fp::small(ends[0] as i64)).value(), (v - Fp::small(ends[1] as i64)).value());
        admitted[j] = params.window[0] <= down && down <= up && up < params.window[1];
    }
    admitted
}
