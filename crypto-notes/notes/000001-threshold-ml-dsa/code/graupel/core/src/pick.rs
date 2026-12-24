//! The choice of an offset and, with it, of the challenge. It reads public values alone, but for round_w.
//!
//! The parties open w rounded to 14 bits. A public offset o_k of the nonce y moves w by A o_k. A score ranks 2^13
//! offsets by how far they keep w from the edges of the ranges of HighBits, which saves hints. Of the 16 best offsets
//! the pick is the first whose challenge passes three filters, which with the key test bound the norm of c s.
use crate::fips::{LEN_K, LEN_L, PublicKey, Q, challenge, commitment_hash};
use cosines::COSINES;

pub mod cosines;

/// The offsets that are scored, and the best of them whose challenges are tried.
const OFFSETS: usize = 1 << 13;
const TRIED: usize = 16;
/// The filters: the sum of squares and the largest size of the coefficients 1 to 127 of c c*, and the largest square
/// of c's size at a root of X^256 + 1.
const ENERGY: i64 = 1_250;
const LARGEST: i64 = 12;
const PEAK: i64 = 392;

const N: usize = 256;
const ROWS: usize = LEN_K / N;
/// The modulus of a rounded coefficient of w.
pub const ROUNDED: u64 = 1 << 14;
const MASK: u16 = ROUNDED as u16 - 1;
/// A range of HighBits spans 1,024 rounded values. A value starts to score at a distance of 122 from an edge.
const RANGE: u16 = 1 << 10;
const HALF: u16 = RANGE / 2;
const FREE: u16 = HALF - 122;
/// 2^63/(2q), rounded up.
const RECIPROCAL: u64 = (1 << 63) / (2 * Q) + 1;

/// round(2^14 w/q) modulo 2^14, for w below q, with no branch and no division, since w may be secret. The reciprocal
/// passes 2^63/(2q) by less than 1, so for n below 2^39 the product has the floor of n/(2q).
pub fn round_w(w: u64) -> u16 {
    let n = (w << 15).wrapping_add(Q);
    ((n as u128).wrapping_mul(RECIPROCAL as u128) >> 63) as u16 & MASK
}

/// The rounded coefficients of the first two columns of A. A product with a power of X turns a polynomial a and
/// changes signs. So each entry holds the rounded values of -a, a and -a in a row, and a X^e is a run of 256 of them.
#[derive(Clone)]
pub struct Offsets {
    entries: Vec<[u16; 3 * N]>,
}

/// The rounded values of -a, a and -a for one entry a of A.
fn turns(a: &[u32; N]) -> [u16; 3 * N] {
    let mut out = [0; 3 * N];
    for n in 0..3 * N {
        let x = a[n % N] as u64;
        out[n] = round_w(if n / N == 1 || x == 0 { x } else { Q - x });
    }
    out
}

/// The place in an entry at which a X^e starts, for e below 512.
#[inline(always)]
fn start(e: usize) -> usize {
    if e < N { N - e } else { 3 * N - e }
}

impl Offsets {
    /// The table for the key's matrix.
    pub fn new(key: &PublicKey) -> Self {
        let mut entries = Vec::with_capacity(2 * ROWS);
        for at in 0..2 * ROWS {
            entries.push(turns(&key.entry(at % ROWS, at / ROWS)));
        }
        Self { entries }
    }

    /// w plus the rounded column times X^e.
    fn added(&self, w: &[u16], column: usize, e: usize) -> Vec<u16> {
        let (start, mut sum) = (start(e), Vec::with_capacity(LEN_K));
        for m in 0..LEN_K {
            sum.push(w[m].wrapping_add(self.entries[ROWS * column + m / N][start + m % N]));
        }
        sum
    }

    /// w moved by offset k. The low 14 bits of each value count.
    fn moved(&self, w: &[u16], k: usize) -> Vec<u16> {
        self.added(&self.added(w, 0, k % 512), 1, k / 512)
    }

    /// The score of base plus the first column times X^e.
    fn score(&self, base: &[u16], e: usize) -> u32 {
        let (start, mut sum) = (start(e), 0);
        for i in 0..ROWS {
            sum += polynomial_score(&base[N * i..N * i + N], &self.entries[i][start..start + N]);
        }
        sum
    }

    fn add_scores(&self, w: &[u16], second: usize, scores: &mut Vec<u32>) {
        let base = self.added(w, 1, second);
        for first in 0..512 {
            scores.push(self.score(&base, first));
        }
    }

    /// The score of each offset.
    fn scores(&self, w: &[u16]) -> Vec<u32> {
        let mut scores = Vec::with_capacity(OFFSETS);
        for second in 0..OFFSETS / 512 {
            self.add_scores(w, second, &mut scores);
        }
        scores
    }
}

/// The square of how far a value lies inside the margin of its range. No call here can wrap but the first.
#[inline(always)]
fn cost(p: u16) -> u32 {
    let off = p.wrapping_add(HALF) & (RANGE - 1);
    let far = if off < HALF { HALF.wrapping_sub(off) } else { off.wrapping_sub(HALF) };
    let past = if far < FREE { 0 } else { far.wrapping_sub(FREE) };
    past.wrapping_mul(past) as u32
}

#[inline(always)]
fn polynomial_score(base: &[u16], turned: &[u16]) -> u32 {
    let mut sum = 0u32;
    for n in 0..N {
        sum = sum.wrapping_add(cost(base[n].wrapping_add(turned[n])));
    }
    sum
}

/// The least rank from floor on. The rank of offset k is 2^13 times its score plus k, so ties go to the lower k.
fn next_rank(scores: &[u32], floor: u64) -> u64 {
    let mut least = u64::MAX;
    for k in 0..scores.len() {
        let rank = scores[k] as u64 * OFFSETS as u64 + k as u64;
        if floor <= rank && rank < least {
            least = rank;
        }
    }
    least
}

/// Adds c_j times coefficient j + k of c to e_k, where X^256 = -1.
fn add_products(c: &[i64; N], j: usize, e: &mut [i64; N / 2]) {
    for k in 0..N / 2 {
        if j + k < N {
            e[k] += c[j] * c[j + k];
        } else {
            e[k] -= c[j] * c[j + k - N];
        }
    }
}

/// The weights on Gamma in the statistic: 1, and then the coefficients 1 to 127 of c c*. Gamma's first entry holds the
/// factor 49 that coefficient 0 would give.
pub fn autocorrelation(c: &[i64; N]) -> [i64; N / 2] {
    let mut e = [0; N / 2];
    for j in 0..N {
        if c[j] != 0 {
            add_products(c, j, &mut e);
        }
    }
    e[0] = 1;
    e
}

fn add_cosines(a: i64, i: usize, by: usize, sums: &mut [i64; N / 2]) {
    for j in 0..N / 2 {
        sums[j] += a * COSINES[((2 * j + 1) * i + by) % (2 * N)];
    }
}

/// 2^24 times the real part of c at each root, or for by = 384 the imaginary part.
fn embedded(c: &[i64; N], by: usize) -> [i64; N / 2] {
    let mut sums = [0; N / 2];
    for i in 0..N {
        if c[i] != 0 {
            add_cosines(c[i], i, by, &mut sums);
        }
    }
    sums
}

/// 2^48 times the largest square of c's size at a root.
fn peak(c: &[i64; N]) -> i64 {
    let (real, imaginary, mut peak) = (embedded(c, 0), embedded(c, 3 * N / 2), 0);
    for j in 0..N / 2 {
        let size = real[j] * real[j] + imaginary[j] * imaginary[j];
        if size > peak {
            peak = size;
        }
    }
    peak
}

fn energy(e: &[i64; N / 2]) -> i64 {
    let mut sum = 0;
    for k in 1..N / 2 {
        sum += e[k] * e[k];
    }
    sum
}

fn small(e: &[i64; N / 2]) -> bool {
    let mut small = true;
    for k in 0..N / 2 {
        small = small && -LARGEST <= e[k] && e[k] <= LARGEST;
    }
    small
}

fn weight(c: &[i64; N]) -> usize {
    let mut weight = 0;
    for k in 0..N {
        if c[k] != 0 {
            weight += 1;
        }
    }
    weight
}

/// Whether a value of SampleInBall has its full weight and passes the three filters.
pub fn admissible(c: &[i64; N]) -> bool {
    let e = autocorrelation(c);
    weight(c) == 49 && energy(&e) <= ENERGY && small(&e) && peak(c) <= PEAK << 48
}

/// An offset with the high bits and the challenge that it gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pick {
    /// The number k of the offset.
    pub offset: usize,
    /// w1, 1,536 values below 16.
    pub w1: Vec<i64>,
    /// The commitment hash.
    pub c_tilde: [u8; 48],
    /// The challenge polynomial.
    pub c: [i64; N],
}

impl Pick {
    /// The offset o_k = (X^(k mod 512), X^floor(k/512), 0, 0, 0), where X^256 = -1.
    pub fn shift(&self) -> Vec<i64> {
        let mut y = vec![0; LEN_L];
        y[self.offset % N] = if self.offset % 512 < N { 1 } else { -1 };
        y[N + self.offset / 512] = 1;
        y
    }
}

fn high_bits(moved: &[u16]) -> Vec<i64> {
    let mut w1 = Vec::with_capacity(LEN_K);
    for m in 0..LEN_K {
        w1.push(((moved[m].wrapping_add(HALF) & MASK) / RANGE) as i64);
    }
    w1
}

/// The pick for a rounded w of 1,536 values, or None if none of the 16 best offsets gives an admissible challenge.
pub fn pick(offsets: &Offsets, mu: &[u8; 64], w: &[u16]) -> Option<Pick> {
    let (scores, mut floor, mut tried, mut picked) = (offsets.scores(w), 0, 0, None);
    while tried < TRIED && picked.is_none() {
        let rank = next_rank(&scores, floor);
        picked = try_offset(offsets, mu, w, (rank % OFFSETS as u64) as usize);
        floor = rank + 1;
        tried += 1;
    }
    picked
}

/// The pick at one offset, if its challenge is admissible.
fn try_offset(offsets: &Offsets, mu: &[u8; 64], w: &[u16], offset: usize) -> Option<Pick> {
    let w1 = high_bits(&offsets.moved(w, offset));
    let c_tilde = commitment_hash(mu, &w1);
    let c = challenge(&c_tilde);
    if admissible(&c) { Some(Pick { offset, w1, c_tilde, c }) } else { None }
}
