//! The trapdoor of the security proof, and the decoder. No honest party holds a trapdoor.
use crate::digest::{Digest, REMAINDER, Sum};
use crate::digits::{BOUND, Digits};
use crate::matrix::KeyMatrix;
use crate::ring::{self, P, Poly};
use alloc::boxed::Box;

/// The decoding step. Digits take at most 1,655 values.
pub const LAMBDA: u64 = P / 1655;
/// The most signatures in a digest that a trapdoor decodes.
pub const MAX_SIGNATURES: usize = 4096;

/// A matrix K of 2 rows and 16 columns with coefficients -1, 0 and 1.
pub struct Trapdoor {
    /// The transform of entry (r, t) stands at place 16 r + t.
    transforms: Box<[Poly; 32]>,
}

fn bit(coins: &[u8], i: usize) -> u64 {
    (coins[i / 8] >> (i % 8)) as u64 % 2
}

/// One draw from the centred binomial distribution: eta pairs of coins from pair 'first' on, each pair
/// giving its first coin less its second.
fn binomial(eta: usize, coins: &[u8], first: usize) -> u64 {
    let mut x = 0;
    for i in first..first + eta {
        x = ring::sub(ring::add(x, bit(coins, 2 * i)), bit(coins, 2 * i + 1));
    }
    x
}

/// Polynomial number n of those that the coins give, at 64 eta bytes each.
fn small(eta: usize, coins: &[u8], n: usize) -> Poly {
    let mut f = [0; 256];
    for u in 0..256 {
        f[u] = binomial(eta, coins, eta * (256 * n + u));
    }
    f
}

/// Whether each coefficient lies from -6 to 6.
fn is_error(f: &Poly) -> bool {
    let mut good = true;
    for u in 0..256 {
        if f[u] > 6 && f[u] < P - 6 {
            good = false;
        }
    }
    good
}

/// The middle of digit i's range, rounded up.
fn half(i: usize) -> u16 {
    BOUND[i] - BOUND[i] / 2
}

/// The digits with each coefficient in the middle of its range.
fn middle() -> Digits {
    let mut x = [[0; 256]; 11];
    for i in 0..11 {
        x[i] = [half(i); 256];
    }
    x
}

/// The transform of entry e of the digest, with remainders and digits moved to the middle of their ranges.
/// The sum 'centre' holds the signers' matrices times the middle digits.
fn centred(d: &Digest, centre: &Sum, e: usize) -> Poly {
    let mut f = [0; 256];
    for u in 0..256 {
        f[u] = ring::add(d.value(e, u), REMAINDER / 2);
    }
    ring::ntt(&mut f);
    ring::take_from(&mut f, &centre.transforms[e]);
    f
}

impl Trapdoor {
    /// K from 2,048 bytes of coins, with coefficients from CBD_1.
    pub fn from_coins(coins: &[u8; 2048]) -> Self {
        let mut transforms = Box::new([[0; 256]; 32]);
        for i in 0..32 {
            transforms[i] = ring::transform(&small(1, coins, i));
        }
        Self { transforms }
    }

    /// Entry (r, c) of K G, with LAMBDA added on the diagonal if the key is marked.
    fn image(&self, m: &KeyMatrix, r: usize, c: usize, marked: bool) -> Poly {
        let mut f = [0; 256];
        for t in 0..16 {
            ring::add_product(&mut f, &self.transforms[16 * r + t], &ring::transform(&m.entries[2 * t + c]));
        }
        ring::intt(&mut f);
        if marked && r == c {
            f[0] = ring::add(f[0], LAMBDA);
        }
        f
    }

    /// Replaces G' by K G + E, plus LAMBDA on the diagonal if the key is marked. The 1,536 bytes of coins
    /// give the four entries of E from CBD_6. They must be fresh for each address.
    pub fn encrypt(&self, m: &mut KeyMatrix, coins: &[u8; 1536], marked: bool) {
        for i in 0..4 {
            let mut f = self.image(m, i / 2, i % 2, marked);
            ring::add_to(&mut f, &small(6, coins, i));
            m.entries[32 + i] = f;
        }
    }

    /// Whether G' is K G plus an error of size at most 6, plus LAMBDA on the diagonal if the key is marked.
    pub fn fits(&self, m: &KeyMatrix, marked: bool) -> bool {
        let mut good = true;
        for i in 0..4 {
            let mut f = m.entries[32 + i];
            ring::take_from(&mut f, &self.image(m, i / 2, i % 2, marked));
            good = is_error(&f) && good;
        }
        good
    }

    /// The phase of digit i: its lower entry, less row i / 6 of K times the upper part of column i % 6.
    fn phase(&self, d: &Digest, centre: &Sum, i: usize) -> Poly {
        let mut mask = [0; 256];
        for t in 0..16 {
            let upper = centred(d, centre, 16 * (i % 6) + t);
            ring::add_product(&mut mask, &self.transforms[16 * (i / 6) + t], &upper);
        }
        let mut f = centred(d, centre, 96 + i);
        ring::take_from(&mut f, &mask);
        ring::intt(&mut f);
        f
    }

    /// The digits of the marked key, from the digest and the sum of the signers' matrices. If K fits each
    /// of at most MAX_SIGNATURES matrices, one of them marked, then every opening of the digest has these
    /// digits at the marked key.
    pub fn decode(&self, sum: &KeyMatrix, d: &Digest) -> Digits {
        let mut centre = Sum::zero();
        centre.add(sum, &middle());
        let mut x = [[0; 256]; 11];
        for i in 0..11 {
            let phase = self.phase(d, &centre, i);
            let offset = LAMBDA * half(i) as u64 + LAMBDA / 2;
            for u in 0..256 {
                x[i][u] = (ring::add(phase[u], offset) / LAMBDA) as u16;
            }
        }
        x
    }

    /// The extractor: it tests that K is a trapdoor for the index 'marked' among these matrices, and then
    /// decodes. Every opening of the digest under these matrices has the result at that index.
    pub fn extract(&self, matrices: &[KeyMatrix], marked: usize, d: &Digest) -> Option<Digits> {
        if matrices.len() > MAX_SIGNATURES || marked >= matrices.len() {
            return None;
        }
        let mut sum = KeyMatrix::zero();
        let mut good = true;
        for j in 0..matrices.len() {
            good = self.fits(&matrices[j], j == marked) && good;
            sum.add(&matrices[j]);
        }
        if good { Some(self.decode(&sum, d)) } else { None }
    }
}
