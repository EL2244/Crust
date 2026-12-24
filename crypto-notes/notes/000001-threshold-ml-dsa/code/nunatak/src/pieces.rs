//! The pieces of a nonce and of an attempt, each expanded from the key of the pair that holds it (the specification's
//! section 3), and the commitment that a holder forms from them.
use crate::adder::{Side, index};
use crate::hash::{self, Key, Sid};
use crate::params::{COMMIT_LEN, G, K, L, NONCE_LEN, Q};
use mldsa::ring::{add, from_signed, mul, reduce, sub};
use mldsa::{Matrix, Poly};
use zeroize::Zeroize;

/// One piece of a nonce, X_J = 8 Y_J + u_J, uniform on Z_8q: Y_J below q and the dither u_J below 8.
pub struct NoncePiece {
    /// Y_J.
    pub y: Vec<u32>,
    /// u_J.
    pub dither: Vec<u8>,
}

impl Drop for NoncePiece {
    fn drop(&mut self) {
        self.y.zeroize();
        self.dither.zeroize();
    }
}

impl NoncePiece {
    /// The piece of nonce number of the batch sid, from the pair key.
    pub fn expand(key: &Key, sid: &Sid, number: u32) -> NoncePiece {
        let (y, dither) = hash::nonce_piece(key, sid, number);
        NoncePiece { y, dither }
    }

    /// X_J of coordinate i, in [0, 8 q).
    pub fn x(&self, i: usize) -> u64 {
        8 * self.y[i] as u64 + self.dither[i] as u64
    }

    /// xi_J = X_J mod q.
    pub fn xi(&self) -> Vec<u32> {
        let mut out = vec![0; NONCE_LEN];
        for i in 0..NONCE_LEN {
            out[i] = reduce(self.x(i));
        }
        out
    }

    /// The indices I(X_J) at precision 16.
    pub fn indices(&self) -> Vec<u32> {
        let mut out = vec![0; NONCE_LEN];
        for i in 0..NONCE_LEN {
            out[i] = index(Side::Nonce, self.x(i));
        }
        out
    }
}

/// One piece of the masks and dither of an attempt: m_J, m'_J and u'_J.
pub struct AttemptPiece {
    /// m_J, in [-171, 170].
    pub mask: Vec<i32>,
    /// m'_J, in [-9, 8].
    pub mask2: Vec<i32>,
    /// u'_J, below 16.
    pub dither2: Vec<u8>,
}

impl Drop for AttemptPiece {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.mask2.zeroize();
        self.dither2.zeroize();
    }
}

impl AttemptPiece {
    /// The piece of attempt number of the batch sid, from the pair key.
    pub fn expand(key: &Key, sid: &Sid, number: u32) -> AttemptPiece {
        let (mask, mask2, dither2) = hash::attempt_piece(key, sid, number);
        AttemptPiece { mask, mask2, dither2 }
    }
}

/// eta_J of attempt number, below 16, for pieces A and B.
pub fn eta(key: &Key, sid: &Sid, number: u32) -> Vec<u8> {
    hash::eta(key, sid, number)
}

/// The first n polynomials of a vector, 256 coefficients each; the others are zero.
fn polys(v: &[u32], n: usize) -> [Poly; 6] {
    let mut out = [[0; 256]; 6];
    for p in 0..n {
        for j in 0..256 {
            out[p][j] = v[256 * p + j];
        }
    }
    out
}

/// W_J = A (Y_J - m_J - shift) + m'_J mod q, where the shift 2 G g + G enters piece C alone (rounding is g).
pub fn commitment(
    a: &Matrix,
    nonce: &NoncePiece,
    attempt: &AttemptPiece,
    rounding: Option<&[u8]>,
) -> Vec<u32> {
    let mut v = vec![0u32; NONCE_LEN];
    for i in 0..NONCE_LEN {
        v[i] = sub(nonce.y[i], from_signed(attempt.mask[i]));
        if let Some(g) = rounding {
            v[i] = sub(v[i], add(mul(2 * G, g[i] as u32), G));
        }
    }
    let mut input = polys(&v, L);
    v.zeroize();
    let mut w = [[0u32; 256]; 6];
    a.times(&input, &mut w);
    input.zeroize();
    let mut out = vec![0u32; COMMIT_LEN];
    for p in 0..K {
        for j in 0..256 {
            out[256 * p + j] = add(w[p][j], from_signed(attempt.mask2[256 * p + j]));
        }
    }
    w.zeroize();
    out
}

/// X'_J = 16 W_J + u'_J, plus 8 G for piece C (common), mod 16 q.
pub fn commit_x(w: &[u32], dither2: &[u8], common: bool) -> Vec<u64> {
    let (modulus, shift) = (16 * Q as u64, if common { 8 * G as u64 } else { 0 });
    let mut out = vec![0u64; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        let x = 16 * w[i] as u64 + dither2[i] as u64 + shift;
        // Subtract 16 q when x reaches it, with no branch.
        let over = ((modulus - 1).wrapping_sub(x) >> 63) & 1;
        out[i] = x.wrapping_sub(over.wrapping_mul(modulus));
    }
    out
}

/// xi'_J = X'_J mod q.
pub fn commit_xi(x: &[u64]) -> Vec<u32> {
    let mut out = vec![0u32; x.len()];
    for i in 0..x.len() {
        out[i] = reduce(x[i]);
    }
    out
}

/// The indices I(X'_J) at precision 14, with eta_J in the top four bits for pieces A and B.
pub fn commit_indices(x: &[u64], eta: Option<&[u8]>) -> Vec<u32> {
    let mut out = vec![0u32; x.len()];
    for i in 0..x.len() {
        out[i] = index(Side::Commit, x[i]);
        if let Some(e) = eta {
            out[i] = out[i].wrapping_add((e[i] as u32) << 14) & ((1 << 18) - 1);
        }
    }
    out
}
