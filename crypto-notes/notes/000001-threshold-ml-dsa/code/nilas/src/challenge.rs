//! From the opened sum of the nonce commitments to the challenge. All inputs are public. The hashes of FIPS 204 are
//! written again over [h], so that the proof can read them as one oracle.
use crate::commit::digest_from;
use crate::hash::h;
use crate::suite::{HASH, SET, TAU};
use crate::vector::{K, VecK, put_polys};
use mldsa::ring::{add_assign, intt, size};
use mldsa::round::{high_bits, low_bits};
use mldsa::{Matrix, Poly, Q};

/// The number of offsets among which the parties choose.
pub const OFFSETS: u16 = 16;
/// Half the width of a rounding cell. It is the same in ML-DSA-65 and ML-DSA-87, as are the 4 bits of a value of w1.
const GAMMA2: u32 = 261888;

/// The first column of the matrix, out of the transform.
pub fn first_column(a: &Matrix) -> VecK {
    let mut column = [[0; 256]; K];
    for i in 0..K {
        column[i] = a.rows[i][0];
        intt(&mut column[i]);
    }
    column
}

/// w + X^kappa column.
fn shifted(w: &VecK, column: &VecK, kappa: u16) -> VecK {
    let mut out = *w;
    for i in 0..K {
        add_assign(&mut out[i], &crate::vector::rotate(&column[i], kappa));
    }
    out
}

/// The sum of the squares by which values come nearer than radius to an edge of their rounding cell.
fn poly_score(p: &Poly, radius: u32) -> u64 {
    let low = low_bits(SET, p);
    let mut score = 0;
    for j in 0..256 {
        let reach = radius + size(low[j]);
        if reach > GAMMA2 {
            let over = (reach - GAMMA2) as u64;
            score += over * over;
        }
    }
    score
}

fn score(w: &VecK, radius: u32) -> u64 {
    let mut total = 0;
    for i in 0..K {
        total += poly_score(&w[i], radius);
    }
    total
}

/// The exponent of the offset with the least score, and the smallest one on a tie.
pub fn steer(w: &VecK, column: &VecK, radius: u32) -> u16 {
    let mut best = 0;
    let mut least = u64::MAX;
    for kappa in 0..OFFSETS {
        let s = score(&shifted(w, column, kappa), radius);
        if s < least {
            least = s;
            best = kappa;
        }
    }
    best
}

/// tr, the hash of a public key.
pub fn key_hash(pk: &[u8]) -> [u8; 64] {
    digest_from(&h(pk), 0)
}

/// mu for a message under a context of at most 255 bytes (FIPS 204, Algorithms 2 and 7).
pub fn message_hash(tr: &[u8; 64], ctx: &[u8], message: &[u8]) -> Option<[u8; 64]> {
    if ctx.len() > 255 {
        return None;
    }
    let mut input = tr.to_vec();
    input.push(0);
    input.push(ctx.len() as u8);
    input.extend_from_slice(ctx);
    input.extend_from_slice(message);
    Some(digest_from(&h(&input), 0))
}

/// SampleInBall (Algorithm 29) on 256 bytes of the hash. If they run out, which has chance below 2^-256, c has fewer
/// than TAU nonzero coefficients and the signature fails.
pub fn ball(bytes: &[u8; 256]) -> Poly {
    let mut c = [0; 256];
    let mut i = 256 - TAU;
    for at in 8..256 {
        let j = bytes[at] as usize;
        if i < 256 && j <= i {
            let n = i + TAU - 256;
            c[i] = c[j];
            c[j] = if (bytes[n / 8] >> (n % 8)) % 2 == 1 { Q - 1 } else { 1 };
            i += 1;
        }
    }
    c
}

/// What a session derives from the commitment w and the message representative.
pub struct Challenge {
    /// The exponent of the offset. X^kappa joins the first element of the response.
    pub kappa: u16,
    /// The high bits of the shifted commitment.
    pub w1: VecK,
    /// The commitment hash.
    pub c_tilde: [u8; HASH],
    /// The challenge polynomial.
    pub c: Poly,
}

impl Challenge {
    /// Steers w away from the edges, rounds it and hashes it as FIPS 204 does.
    pub fn new(w: &VecK, column: &VecK, radius: u32, mu: &[u8; 64]) -> Challenge {
        let kappa = steer(w, column, radius);
        let moved = shifted(w, column, kappa);
        let mut w1 = [[0; 256]; K];
        for i in 0..K {
            w1[i] = high_bits(SET, &moved[i]);
        }
        let mut input = mu.to_vec();
        put_polys(&mut input, &w1, K, 4);
        let mut c_tilde = [0; HASH];
        c_tilde.copy_from_slice(&h(&input)[..HASH]);
        Challenge { kappa, w1, c_tilde, c: ball(&h(&c_tilde)) }
    }
}
