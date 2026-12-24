//! The digest: the sum of each key's matrix times its signature's digits, rounded.
use crate::digits::{Digits, code, in_range, uncode};
use crate::matrix::KeyMatrix;
use crate::ring::{self, P, Poly};
use alloc::boxed::Box;
use alloc::vec::Vec;

/// The entries of a digest: 16 upper rows for each of 6 columns, and one lower entry for each digit.
pub(crate) const ENTRIES: usize = 107;
const WORDS: usize = 96 * ENTRIES;
/// The bytes of a digest.
pub const DIGEST_BYTES: usize = 8 * WORDS;
/// The largest remainder that an opening may have in a coefficient, 1,654 + 64 * 65,535. Honest rounding drops
/// at most 63 + 64 * 65,535, and the inner proof holds the low part in a digit that may reach 1,654.
pub const REMAINDER: u64 = 4195894;
const OMEGA: u64 = 64 * 1048183;

/// The row and the column of entry e.
fn place(e: usize) -> (usize, usize) {
    if e < 96 { (e % 16, e / 16) } else { (16 + (e - 96) / 6, (e - 96) % 6) }
}

/// The transforms of the digits.
fn transform_digits(x: &Digits) -> [Poly; 11] {
    let mut y = [[0; 256]; 11];
    for i in 0..11 {
        for u in 0..256 {
            y[i][u] = x[i][u] as u64;
        }
        ring::ntt(&mut y[i]);
    }
    y
}

/// The transforms of a matrix's entries.
fn transform_matrix(m: &KeyMatrix) -> [Poly; 36] {
    let mut y = *m.entries;
    for i in 0..36 {
        ring::ntt(&mut y[i]);
    }
    y
}

/// An exact sum of products G_j X_j over G'_j X_j, before rounding.
pub struct Sum {
    /// The transform of entry (t, g) stands at place 16 g + t for t below 16, and that of entry (16 + c, g)
    /// at 96 + 6 c + g.
    pub(crate) transforms: Box<[Poly; ENTRIES]>,
}

/// A rounded sum. Each coefficient keeps 24 of its 46 bits.
pub struct Digest {
    words: Box<[u64; WORDS]>,
}

impl Sum {
    /// The empty sum.
    pub fn zero() -> Self {
        Self { transforms: Box::new([[0; 256]; ENTRIES]) }
    }

    /// Adds one signature's digits under its key's matrix.
    pub fn add(&mut self, m: &KeyMatrix, x: &Digits) {
        let m = transform_matrix(m);
        let x = transform_digits(x);
        for e in 0..ENTRIES {
            let (t, g) = place(e);
            ring::add_product(&mut self.transforms[e], &m[2 * t], &x[g]);
            // The last column holds one digit.
            if g < 5 {
                ring::add_product(&mut self.transforms[e], &m[2 * t + 1], &x[6 + g]);
            }
        }
    }

    /// Entry e of the sum.
    pub(crate) fn entry(&self, e: usize) -> Poly {
        let mut f = self.transforms[e];
        ring::intt(&mut f);
        f
    }

    /// The digest that an honest party computes.
    pub fn round(&self) -> Digest {
        let mut words = Box::new([0; WORDS]);
        for e in 0..ENTRIES {
            let f = self.entry(e);
            for i in 0..96 {
                words[96 * e + i] = word(&f, i / 16, i % 16);
            }
        }
        Digest { words }
    }

    /// Whether this sum is the digest plus a remainder from 0 to REMAINDER in each coefficient. The relation
    /// also asks that digits lie in range, which is_opening tests.
    pub fn opens(&self, d: &Digest) -> bool {
        let mut good = true;
        for e in 0..ENTRIES {
            let f = self.entry(e);
            for u in 0..256 {
                if ring::sub(f[u], d.value(e, u)) > REMAINDER {
                    good = false;
                }
            }
        }
        good
    }
}

/// The relation: whether the digits, one set for each matrix, lie in range and open the digest. It tests neither the
/// count of matrices nor that they differ: the caller keeps to MAX_SIGNATURES keys with distinct addresses.
pub fn is_opening(matrices: &[KeyMatrix], digits: &[Digits], d: &Digest) -> bool {
    if matrices.len() != digits.len() {
        return false;
    }
    let mut sum = Sum::zero();
    let mut good = true;
    for j in 0..matrices.len() {
        good = in_range(&digits[j]) && good;
        sum.add(&matrices[j], &digits[j]);
    }
    good && sum.opens(d)
}

/// A residue is l + 64 m + OMEGA t with l below 64. Rounding keeps the top 4 bits of the code of m and the
/// code of t.
fn round_down(x: u64) -> u64 {
    code(x % OMEGA / 64) / 65536 + 16 * code(x / OMEGA)
}

fn round_up(y: u64) -> u64 {
    64 * uncode(y % 16 * 65536) + OMEGA * uncode(y / 16)
}

/// Word 16 b + w of an entry holds nibble b of the rounded coefficients 16 w to 16 w + 15.
fn word(f: &Poly, b: usize, w: usize) -> u64 {
    let mut x: u64 = 0;
    for k in 0..16 {
        x += ((round_down(f[16 * w + k]) >> (4 * b)) % 16) << (4 * k);
    }
    x
}

impl Digest {
    /// Coefficient u of entry e.
    pub(crate) fn value(&self, e: usize, u: usize) -> u64 {
        let mut y: u64 = 0;
        for b in 0..6 {
            y += ((self.words[96 * e + 16 * b + u / 16] >> (4 * (u % 16))) % 16) << (4 * b);
        }
        round_up(y) % P
    }

    /// The words in order, low byte first.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut y = Vec::new();
        for i in 0..DIGEST_BYTES {
            y.push((self.words[i / 8] >> (8 * (i % 8))) as u8);
        }
        y
    }

    /// Each string of the right length is a digest.
    pub fn from_bytes(y: &[u8]) -> Option<Self> {
        if y.len() != DIGEST_BYTES {
            return None;
        }
        let mut words = Box::new([0; WORDS]);
        for i in 0..DIGEST_BYTES {
            words[i / 8] |= (y[i] as u64) << (8 * (i % 8));
        }
        Some(Self { words })
    }
}
