//! What a stock signature shows of t0: the vector u = A z - c t1 2^d - 2 gamma2 w1 = r0 + c t0.
use crate::{K, N, TAU};
use mldsa::ring::{centre, sub, vector_norm};
use mldsa::{MAX_K, MAX_L, PublicKey, Set, encode, hash, round, sample};

const SET: Set = Set::MlDsa65;

/// The challenge c, as the places and signs of its nonzero coefficients.
#[derive(Clone, Copy)]
pub struct Challenge {
    /// The places.
    pub at: [u8; TAU],
    /// The signs, 1 or -1.
    pub sign: [i8; TAU],
}

/// What one signature shows.
pub struct Opened {
    /// Whether the signature verifies.
    pub valid: bool,
    /// The challenge.
    pub c: Challenge,
    /// u = r0 + c t0, as integers.
    pub u: [[i32; N]; K],
    /// The high bits w1.
    pub w1: [[u8; N]; K],
    /// The hint.
    pub hint: [[bool; N]; K],
}

/// Runs the verifier (Algorithm 8) on a message with an empty context, and keeps its values. It gives None for a
/// malformed signature or a key of another set.
pub fn open(key: &PublicKey, message: &[u8], sig: &[u8]) -> Option<Opened> {
    let p = SET.params();
    let (mut z, mut h) = ([[0; N]; MAX_L], [[false; N]; MAX_K]);
    if key.set != SET || !encode::sig_decode(SET, sig, &mut z, &mut h) {
        return None;
    }
    let (mut w, mut w1) = ([[0; N]; K], [[0; N]; K]);
    key.estimate(sig, &z, &mut w);
    let c = Challenge { at: [0; TAU], sign: [0; TAU] };
    let mut out = Opened { valid: false, c, u: [[0; N]; K], w1: [[0; N]; K], hint: [[false; N]; K] };
    for r in 0..K {
        w1[r] = round::use_hints(SET, &h[r], &w[r]);
        for j in 0..N {
            // Decompose gives r = 2 gamma2 r1 + r0 modulo q in each cell, the cell of 0 included.
            out.u[r][j] = centre(sub(w[r][j], 2 * p.gamma2 * w1[r][j]));
            out.w1[r][j] = w1[r][j] as u8;
        }
        out.hint[r] = h[r];
    }
    let c = sample::challenge(SET, sig);
    let mut n = 0;
    for j in 0..N {
        if c[j] != 0 {
            (out.c.at[n], out.c.sign[n]) = (j as u8, centre(c[j]) as i8);
            n += 1;
        }
    }
    let again = hash::commitment_hash(SET, &hash::mu(&key.tr, &[], message)?, &w1);
    out.valid = vector_norm(&z, p.l) < p.gamma1 - p.beta && again[..p.hash] == sig[..p.hash];
    Some(out)
}

impl Challenge {
    /// The product c x in Z[X]/(X^256 + 1).
    pub fn times(&self, x: &[i32; N]) -> [i32; N] {
        let mut y = [0; N];
        for k in 0..TAU {
            let (a, s) = (self.at[k] as usize, self.sign[k] as i32);
            for j in a..N {
                y[j] += s * x[j - a];
            }
            for j in 0..a {
                y[j] -= s * x[N + j - a];
            }
        }
        y
    }
}
