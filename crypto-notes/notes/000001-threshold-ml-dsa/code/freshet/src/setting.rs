//! The sizes that follow from the number of parties.
use crate::{Abort, SIG_LEN};
use mldsa::Q;
use mldsa::ring::{mul, sub};
use nilas::draw::Weights;
use quorum_lock::field::BYTES;
use range_keys::share::inverse;

/// Weights of the first part of a key lot, of deviation 90.5.
pub const KEY_FIRST: Weights = [1, 7, 0, 0, 0, 0];
/// Weights of the second part of a key lot, of deviation 40.5.
pub const KEY_SECOND: Weights = [1, 3, 0, 0, 0, 0];
/// Weights of the first part of a nonce lot, of deviation 8,009.
pub const NONCE_FIRST: Weights = [1, 7, 49, 346, 519, 0];
/// Polynomials in two variables for each view: three for the first lock and one for the second.
pub const LOCKS: usize = 4;
/// The bytes of a polynomial mod q.
pub const POLY_LEN: usize = 736;
/// The bytes of a tag.
pub const TAG_LEN: usize = 10;
/// The bytes of the value under which a voter hashes its tags.
pub const SPICE_LEN: usize = 16;

/// The parameters for N parties.
#[derive(Clone)]
pub struct Setting {
    /// The number of parties, which are numbered from 1.
    pub n: usize,
    /// The most corrupt parties borne.
    pub f: usize,
    /// The quorum N - f.
    pub t: usize,
    /// The values that share one polynomial.
    pub slots: usize,
    /// The degree of such a polynomial.
    pub degree: usize,
    /// The ring elements in a share of a vector of five.
    pub groups: usize,
    /// Bits of a value of the body of a nonce lot.
    pub bits: u32,
    /// The most views that one key serves.
    pub span: usize,
    /// Weights of the second part of a nonce lot, of deviation 2,144, 1,650 or 1,304 by the span.
    pub nonce_second: Weights,
    inverses: Vec<u32>,
}

impl Setting {
    /// The setting for 4 to 128 parties.
    pub fn new(n: usize) -> Result<Setting, Abort> {
        if n < 4 || n > 128 {
            return Err(Abort::Members);
        }
        let f = (n - 1) / 3;
        let slots = if f >= 4 {
            5
        } else if f == 1 {
            2
        } else {
            3
        };
        let (span, last) = if f <= 12 {
            (1024, 160)
        } else if f <= 21 {
            (512, 119)
        } else {
            (256, 89)
        };
        let mut inverses = Vec::new();
        inverses.push(0);
        for d in 1..n {
            inverses.push(inverse(d as u32));
        }
        Ok(Setting {
            n,
            f,
            t: n - f,
            slots,
            degree: f + slots - 1,
            groups: (5 + slots - 1) / slots,
            bits: if f <= 8 { 13 } else { 14 },
            span,
            nonce_second: [1, 7, 49, last, 0, 0],
            inverses,
        })
    }

    /// The point of slot s, which is no party's.
    pub fn slot(&self, s: usize) -> u32 {
        Q - 1 - s as u32
    }

    /// The inverse of a - b, for two different parties.
    pub fn inverse_gap(&self, a: u32, b: u32) -> u32 {
        if a > b { self.inverses[(a - b) as usize] } else { sub(0, self.inverses[(b - a) as usize]) }
    }

    fn weight(&self, points: &[u32], j: usize, at: u32) -> u32 {
        let mut w = 1;
        for k in 0..points.len() {
            if k != j {
                w = mul(mul(w, sub(at, points[k])), self.inverse_gap(points[j], points[k]));
            }
        }
        w
    }

    /// The Lagrange weights that carry values at distinct parties to the value at any point, with no inversion.
    pub fn weights(&self, points: &[u32], at: u32) -> Vec<u32> {
        let mut out = Vec::with_capacity(points.len());
        for j in 0..points.len() {
            out.push(self.weight(points, j, at));
        }
        out
    }

    /// The bytes of a row, and of an opened polynomial.
    pub fn row_len(&self) -> usize {
        BYTES * (self.f + 1)
    }

    /// The bytes of a share of five ring elements.
    pub fn share_len(&self) -> usize {
        POLY_LEN * self.groups
    }

    /// The bytes of a notarize vote without its signature.
    pub fn first_len(&self) -> usize {
        32 + SPICE_LEN + self.row_len() + TAG_LEN * self.n
    }

    /// The bytes of a finalize vote.
    pub fn second_len(&self) -> usize {
        24 + SPICE_LEN + self.row_len() + TAG_LEN * self.n + self.share_len()
    }

    /// The bytes of a list of count signatures.
    pub fn list_len(&self, count: usize) -> usize {
        2 + (self.n + 7) / 8 + SIG_LEN * count
    }

    /// The bytes of a notarization before its list.
    pub fn claim_len(&self) -> usize {
        64 + self.row_len()
    }

    /// The bytes that a party keeps for each view: four rows, four columns and a share.
    pub fn record_len(&self) -> usize {
        LOCKS * BYTES * (self.n + 1) + self.share_len()
    }
}
