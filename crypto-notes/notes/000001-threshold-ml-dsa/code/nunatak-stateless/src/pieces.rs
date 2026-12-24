//! The pieces of a nonce and of an attempt, each expanded from one seed k_j under labels of the message, the
//! commitment piece X'_j, the public shift X'_sh, and the index of a piece (specification, sections 5.1 and 5.2).
//!
//! A seed k_j is held by every party but j. Its piece of nonce nu is X_j, uniform on Z_8q for each of the 1280
//! coordinates, held as Y_j = floor(X_j / 8) below q and the dither u_j = X_j mod 8. Its piece of attempt (nu, a) is
//! the masks m_j in [-126, 125] and m'_j in [-9, 8] and the dither u'_j below 16.
use crate::oracle::{Key, View, attempt_piece, nonce_piece};
use crate::params::{COMMIT_LEN, G, K, L, NONCE_LEN, Q};
use mldsa::ring::{add, from_signed, mul, reduce, sub};
use mldsa::{MAX_K, MAX_L, Matrix, Poly};
use zeroize::Zeroize;

/// One piece of a nonce: X_j = 8 Y_j + u_j.
pub struct Nonce {
    /// Y_j, below q.
    pub y: Vec<u32>,
    /// u_j, below 8.
    pub dither: Vec<u8>,
}

impl Drop for Nonce {
    fn drop(&mut self) {
        self.y.zeroize();
        self.dither.zeroize();
    }
}

impl Nonce {
    /// The piece of seed key for nonce nu of the message mu: F(k_j; mu, nu), by the oracle [nonce_piece].
    pub fn expand(key: &Key, kd: &View, mu: &[u8; 64], nu: u32) -> Nonce {
        let (y, dither) = nonce_piece(key, kd, mu, nu);
        Nonce { y, dither }
    }

    /// X_j of coordinate i, in [0, 8 q).
    pub fn x(&self, i: usize) -> u64 {
        8 * self.y[i] as u64 + self.dither[i] as u64
    }

    /// xi_j = X_j mod q, for all coordinates.
    pub fn xi(&self) -> Vec<u32> {
        let mut out = vec![0u32; NONCE_LEN];
        for i in 0..NONCE_LEN {
            out[i] = reduce(self.x(i));
        }
        out
    }
}

/// One piece of an attempt: m_j, m'_j and u'_j.
pub struct Masks {
    /// m_j, in [-126, 125].
    pub mask: Vec<i32>,
    /// m'_j, in [-9, 8].
    pub mask2: Vec<i32>,
    /// u'_j, below 16.
    pub dither2: Vec<u8>,
}

impl Drop for Masks {
    fn drop(&mut self) {
        self.mask.zeroize();
        self.mask2.zeroize();
        self.dither2.zeroize();
    }
}

impl Masks {
    /// The piece of seed key for attempt (nu, a) of the message mu: F(k_j; mu, nu, a), by the oracle
    /// [attempt_piece].
    pub fn expand(key: &Key, kd: &View, mu: &[u8; 64], nu: u32, a: u32) -> Masks {
        let (mask, mask2, dither2) = attempt_piece(key, kd, mu, nu, a);
        Masks { mask, mask2, dither2 }
    }
}

/// The l polynomials of a vector of 1280 values.
fn nonce_polys(v: &[u32]) -> [Poly; MAX_L] {
    let mut out = [[0u32; 256]; MAX_L];
    for p in 0..L {
        for j in 0..256 {
            out[p][j] = v[256 * p + j];
        }
    }
    out
}

/// A v for a vector v of 1280 values mod q, as 1536 values.
pub fn times_a(a: &Matrix, v: &[u32]) -> Vec<u32> {
    let mut input = nonce_polys(v);
    let mut w = [[0u32; 256]; MAX_K];
    a.times(&input, &mut w);
    input.zeroize();
    let mut out = vec![0u32; COMMIT_LEN];
    for p in 0..K {
        for j in 0..256 {
            out[256 * p + j] = w[p][j];
        }
    }
    w.zeroize();
    out
}

/// 16 w + u + shift mod 16 q, for w below q, with no branch.
fn widen(w: u32, dither: u32, shift: u64) -> u64 {
    let modulus = 16 * Q as u64;
    let x = 16 * w as u64 + dither as u64 + shift;
    let over = ((modulus - 1).wrapping_sub(x) >> 63) & 1;
    x - over * modulus
}

/// X'_j = 16 (A (Y_j - m_j) + m'_j mod q) + u'_j, in [0, 16 q).
pub fn commit_piece(a: &Matrix, nonce: &Nonce, masks: &Masks) -> Vec<u64> {
    let mut v = vec![0u32; NONCE_LEN];
    for i in 0..NONCE_LEN {
        v[i] = sub(nonce.y[i], from_signed(masks.mask[i]));
    }
    let mut w = times_a(a, &v);
    v.zeroize();
    let mut out = vec![0u64; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        out[i] = widen(add(w[i], from_signed(masks.mask2[i])), masks.dither2[i] as u32, 0);
    }
    w.zeroize();
    out
}

/// The public shift X'_sh = 16 (-A (2 G g + G) mod q) + 8 G mod 16 q, for the rounding g of the nonce (1280 values
/// below 8).
pub fn shift(a: &Matrix, g: &[u8]) -> Vec<u64> {
    let mut v = vec![0u32; NONCE_LEN];
    for i in 0..NONCE_LEN {
        v[i] = sub(0, add(mul(2 * G, g[i] as u32), G));
    }
    let w = times_a(a, &v);
    let mut out = vec![0u64; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        out[i] = widen(w[i], 0, 8 * G as u64);
    }
    out
}

/// xi'_j = X'_j mod q.
pub fn commit_xi(x: &[u64]) -> Vec<u32> {
    let mut out = vec![0u32; x.len()];
    for i in 0..x.len() {
        out[i] = reduce(x[i]);
    }
    out
}

/// floor(x / q) for x below 2^43, by a product and one correction.
fn quotient(x: u64) -> u64 {
    let estimate = ((x as u128 * 2_201_172_575_745u128) >> 64) as u64;
    let rest = x - estimate * Q as u64;
    estimate + ((Q as u64 - 1).wrapping_sub(rest) >> 63)
}

/// The index I_b(X) = floor(2^b X / q) of a piece X below 2^43 / 2^b.
pub fn index(x: u64, b: usize) -> u32 {
    quotient(x << b) as u32
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_is_the_floor_of_the_scaled_piece() {
        for (b, k) in [(17usize, 8u64), (15, 16)] {
            let top = k * Q as u64;
            for x in [0, 1, Q as u64 - 1, Q as u64, top / 2, top / 3 + 7, top - 1] {
                assert_eq!(index(x, b) as u64, (x << b) / Q as u64);
            }
        }
    }

    #[test]
    fn widen_reduces_mod_16q() {
        assert_eq!(
            widen(Q - 1, 15, 8 * G as u64),
            (16 * (Q as u64 - 1) + 15 + 8 * G as u64) % (16 * Q as u64)
        );
        assert_eq!(widen(3, 2, 0), 50);
    }
}
