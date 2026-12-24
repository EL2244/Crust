//! The pick, on public values, but for scores, which a dealer may call on a commitment that it has not opened. The
//! parties may add a public offset o to the nonce y after w opens. Of 2^13 offsets, the 16 that put w + A o farthest
//! from the edges of the ranges of HighBits need the fewest hints. The pick is the first of these whose challenge
//! passes a filter on cc*, which keeps the shift c s short.
//!
//! An offset is a monomial in each of the first two polynomials, and the phases of a X^e are a rotation of those of a,
//! with signs. So a row of the table holds the phases of -a, a and -a, and each rotation is a run of 256 of them.
use crate::field::Fq;
use crate::fips::{LEN_K, LEN_L, Matrix, ball, ctilde, inverse_ntt};
use crate::lift::phase;
use crate::secret::Secret;

/// The offsets that are scored.
pub const OFFSETS: usize = 1 << 13;
/// The best offsets, whose challenges are hashed.
pub const RANKED: usize = 16;
/// The bound on the sum of the squares of (cc*)_1 to (cc*)_127.
pub const FILTER: i64 = 1_250;

/// The coefficients of a polynomial, and the polynomials of w.
const N: usize = 256;
const ROWS: usize = LEN_K / N;
/// A phase is read mod 2^14, and a range of HighBits is 1,024 units wide.
const MASK: u16 = (1 << 14) - 1;
const BUCKET: u16 = 1 << 10;
const HALF: u16 = BUCKET / 2;

/// The phases of columns 0 and 1 of A, with row i of column j at place 6 j + i.
pub struct OffsetTable {
    rows: Vec<[u16; 3 * N]>,
}

/// The row for the entry of A at row i and column j.
fn row(a: &Matrix, i: usize, j: usize) -> [u16; 3 * N] {
    let mut entry = Vec::with_capacity(N);
    for c in 0..N {
        entry.push(a.entry(N * i + c, j));
    }
    inverse_ntt(&mut entry);
    turns(&entry)
}

/// The phases of -a, a and -a in a row.
fn turns(a: &[Fq]) -> [u16; 3 * N] {
    let mut row = [0; 3 * N];
    for n in 0..3 * N {
        let rounded = phase(a[n % N]);
        row[n] = if n / N == 1 { rounded } else { 0u16.wrapping_sub(rounded) & MASK };
    }
    row
}

/// The place in a row at which the phases of a X^e start, for e below 512.
#[inline(always)]
fn start(e: usize) -> usize {
    if e < N { N - e } else { 3 * N - e }
}

impl OffsetTable {
    /// The table of a matrix, which serves all attempts under one key.
    pub fn new(a: &Matrix) -> Self {
        let mut rows = Vec::with_capacity(2 * ROWS);
        for at in 0..2 * ROWS {
            rows.push(row(a, at % ROWS, at / ROWS));
        }
        Self { rows }
    }

    /// w plus the phases of column j times X^e, of which the low 14 bits count.
    fn added(&self, w: &[u16], j: usize, e: usize) -> Vec<u16> {
        let (start, mut sum) = (start(e), Vec::with_capacity(LEN_K));
        for m in 0..LEN_K {
            sum.push(w[m].wrapping_add(self.rows[ROWS * j + m / N][start + m % N]));
        }
        sum
    }

    /// The score of base plus the phases of column 0 times X^e.
    fn total(&self, base: &[u16], e: usize, bias: i32) -> u32 {
        let (start, mut sum) = (start(e), 0);
        for i in 0..ROWS {
            sum += row_score(&base[N * i..N * i + N], &self.rows[i][start..start + N], bias);
        }
        sum
    }

    /// Appends the scores of the 512 offsets that turn column 1 by X^second.
    fn add_scores(&self, w: &[u16], second: usize, bias: i32, scores: &mut Vec<u32>) {
        // A dealer may score a commitment that it has not opened.
        let base = Secret::new(self.added(w, 1, second));
        for first in 0..512 {
            scores.push(self.total(&base, first, bias));
        }
    }
}

/// The phases of w + A o for offset k.
pub fn phases(table: &OffsetTable, w: &[u16], k: usize) -> Vec<u16> {
    let mut p = table.added(&table.added(w, 0, k % 512), 1, k / 512);
    for m in 0..LEN_K {
        p[m] &= MASK;
    }
    p
}

/// The high bits of a phase, from 0 to 15.
#[inline(always)]
pub fn bucket(p: u16) -> u8 {
    ((p.wrapping_add(HALF) & MASK) / BUCKET) as u8
}

/// |x| for x read as a signed number, by a mask from its top bit.
#[inline(always)]
fn absolute(x: u16) -> u16 {
    let below = 0u16.wrapping_sub(x >> 15);
    (x ^ below).wrapping_sub(below)
}

/// The square of how far p reaches into the margin at the edges of its range, for bias = margin - 512 and a margin
/// below 2^14. It takes max(x, 0) as (x + |x|)/2, so no branch reads p, and the wrapping forms let the loop of
/// row_score run on vectors.
#[inline(always)]
fn cost(p: u16, bias: i32) -> u32 {
    let far = absolute((p.wrapping_add(HALF) & (BUCKET - 1)).wrapping_sub(HALF));
    let past = (bias as u16).wrapping_add(far);
    let past = (past.wrapping_add(absolute(past)) >> 1) as u32;
    past.wrapping_mul(past)
}

/// The score of the 256 phases base + rotated.
#[inline(always)]
fn row_score(base: &[u16], rotated: &[u16], bias: i32) -> u32 {
    let mut sum = 0u32;
    for n in 0..N {
        sum = sum.wrapping_add(cost(base[n].wrapping_add(rotated[n]), bias));
    }
    sum
}

/// The score of each offset. Lower is better.
pub fn scores(table: &OffsetTable, margin: i32, w: &[u16]) -> Vec<u32> {
    assert!(w.len() == LEN_K, "w~ has 1,536 values");
    let (bias, mut scores) = (margin - HALF as i32, Vec::with_capacity(OFFSETS));
    for second in 0..OFFSETS / 512 {
        table.add_scores(w, second, bias, &mut scores);
    }
    scores
}

/// The least rank from floor on. A rank is 2^13 times the score plus the number of the offset, which breaks ties.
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

/// Adds c_j c_(j + k) to cc_k, where X^256 = -1.
fn add_products(c: &[i64; N], j: usize, cc: &mut [i64; N]) {
    for k in 0..N {
        if j + k < N {
            cc[k] += c[j] * c[j + k];
        } else {
            cc[k] -= c[j] * c[j + k - N];
        }
    }
}

/// The places at which c is not 0.
fn nonzero(c: &[i64; N]) -> Vec<usize> {
    let mut places = Vec::new();
    for j in 0..N {
        if c[j] != 0 {
            places.push(j);
        }
    }
    places
}

/// cc* over the integers. The sum runs over the 49 places at which c is not 0.
pub fn self_product(c: &[i64; N]) -> [i64; N] {
    let (places, mut cc) = (nonzero(c), [0; N]);
    for i in 0..places.len() {
        add_products(c, places[i], &mut cc);
    }
    cc
}

/// Whether a challenge passes the filter.
pub fn passes(cc: &[i64; N]) -> bool {
    let mut sum = 0;
    for i in 1..N / 2 {
        sum += cc[i] * cc[i];
    }
    sum <= FILTER
}

/// What a pick fixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pick {
    /// The number of the offset.
    pub offset: usize,
    /// The high bits, 1,536 values below 16.
    pub w1: Vec<u8>,
    /// The commitment hash.
    pub ctilde: [u8; 48],
    /// The challenge.
    pub c: [i64; N],
    /// cc*.
    pub cc: [i64; N],
}

impl Pick {
    /// The offset o = (X^(k mod 512), X^floor(k/512), 0, 0, 0), as 1,280 values.
    pub fn offset(&self) -> Vec<i64> {
        let mut y = vec![0; LEN_L];
        y[self.offset % N] = if self.offset % 512 < N { 1 } else { -1 };
        y[N + self.offset / 512] = 1;
        y
    }
}

/// The high bits of each phase.
fn buckets(p: &[u16]) -> Vec<u8> {
    let mut w1 = Vec::with_capacity(LEN_K);
    for m in 0..LEN_K {
        w1.push(bucket(p[m]));
    }
    w1
}

fn widened(w1: &[u8]) -> Vec<i64> {
    let mut wide = Vec::with_capacity(w1.len());
    for m in 0..w1.len() {
        wide.push(w1[m] as i64);
    }
    wide
}

/// The pick at this offset, if its challenge passes the filter.
fn pick_at(table: &OffsetTable, mu: &[u8; 64], w: &[u16], offset: usize) -> Option<Pick> {
    let w1 = buckets(&phases(table, w, offset));
    let ctilde = ctilde(mu, &widened(&w1));
    let c = ball(&ctilde);
    let cc = self_product(&c);
    if passes(&cc) { Some(Pick { offset, w1, ctilde, c, cc }) } else { None }
}

/// The pick on the 1,536 phases of w, or None if none of the 16 best offsets passes. The attempt then ends.
pub fn pick(table: &OffsetTable, margin: i32, mu: &[u8; 64], w: &[u16]) -> Option<Pick> {
    let (scores, mut floor) = (scores(table, margin, w), 0);
    for _ in 0..RANKED {
        let rank = next_rank(&scores, floor);
        if let Some(pick) = pick_at(table, mu, w, (rank % OFFSETS as u64) as usize) {
            return Some(pick);
        }
        floor = rank + 1;
    }
    None
}

#[cfg(test)]
mod tests;
