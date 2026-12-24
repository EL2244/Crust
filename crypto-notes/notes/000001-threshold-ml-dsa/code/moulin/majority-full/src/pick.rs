//! Pick of section 6 of the signing layer, on public values alone. Of the 2^13 offsets o_k, it ranks the 16
//! that keep w farthest from the edges of the ranges of HighBits, and returns the first of these whose
//! challenge passes the challenge filter, or none. Every party and the coordinator make the same pick from
//! w~, mu and the key.
//!
//! The rounding rd of a column of A times a monomial is a rotation of rd of that column, with signs. So each
//! row of the table holds rd(-a), rd(a) and rd(-a) in a row, and the coefficients of a X^e are a run of 256
//! of them.
use crate::field::Fq;
use crate::fips::{LEN_K, LEN_L, Matrix, ball, ctilde, inverse_ntt};
use crate::lift::phase;

/// The number of offsets, the number of best offsets that are hashed, and the cap of the challenge filter.
pub const OFFSETS: usize = 1 << 13;
pub const RANKED: usize = 16;
pub const FILTER: i64 = 1_250;

/// The coefficients of a polynomial, and the polynomials of w.
const N: usize = 256;
const ROWS: usize = LEN_K / N;
/// Rounded values are read modulo 2^14, and a range of HighBits spans 1,024 of their units.
const MASK: u16 = (1 << 14) - 1;
const BUCKET: u16 = 1 << 10;
const HALF: u16 = BUCKET / 2;

/// rd of columns 0 and 1 of A by coefficient. Row i of column j sits at place 6 j + i and holds rd(-a),
/// rd(a), rd(-a) in a row.
pub struct OffsetTable {
    rows: Vec<[u16; 3 * N]>,
}

/// The table row for the entry of A at row i and column j, taken from the NTT domain to coefficients.
fn row(a: &Matrix, i: usize, j: usize) -> [u16; 3 * N] {
    let mut entry = Vec::with_capacity(N);
    for c in 0..N {
        entry.push(a.entry(N * i + c, j));
    }
    inverse_ntt(&mut entry);
    turns(&entry)
}

/// rd(-a), rd(a) and rd(-a) in a row, where rd(-a) is -rd(a) modulo 2^14.
fn turns(a: &[Fq]) -> [u16; 3 * N] {
    let mut row = [0; 3 * N];
    for n in 0..3 * N {
        let rounded = phase(a[n % N]);
        row[n] = if n / N == 1 { rounded } else { 0u16.wrapping_sub(rounded) & MASK };
    }
    row
}

/// The place in a row at which rd(a X^e) starts, for e < 512.
#[inline(always)]
fn start(e: usize) -> usize {
    if e < N { N - e } else { 3 * N - e }
}

impl OffsetTable {
    pub fn new(a: &Matrix) -> Self {
        let mut rows = Vec::with_capacity(2 * ROWS);
        for at in 0..2 * ROWS {
            rows.push(row(a, at % ROWS, at / ROWS));
        }
        Self { rows }
    }

    /// w plus rd of column j times X^e, for e < 512, entry by entry. Only the low 14 bits of each sum count.
    fn added(&self, w: &[u16], j: usize, e: usize) -> Vec<u16> {
        let (start, mut sum) = (start(e), Vec::with_capacity(LEN_K));
        for m in 0..LEN_K {
            sum.push(w[m].wrapping_add(self.rows[ROWS * j + m / N][start + m % N]));
        }
        sum
    }

    /// The score of base plus rd of column 0 times X^e.
    fn total(&self, base: &[u16], e: usize, bias: i32) -> u32 {
        let (start, mut sum) = (start(e), 0);
        for i in 0..ROWS {
            sum += row_score(&base[N * i..N * i + N], &self.rows[i][start..start + N], bias);
        }
        sum
    }

    /// Appends the scores of the 512 offsets k with floor(k/512) = second, in order of k.
    fn add_scores(&self, w: &[u16], second: usize, bias: i32, scores: &mut Vec<u32>) {
        let base = self.added(w, 1, second);
        for first in 0..512 {
            scores.push(self.total(&base, first, bias));
        }
    }
}

/// p_k = w~ + rd(X^(k mod 512) a_0) + rd(X^floor(k/512) a_1) modulo 2^14, for offset k.
pub fn phases(table: &OffsetTable, w: &[u16], k: usize) -> Vec<u16> {
    let mut p = table.added(&table.added(w, 0, k % 512), 1, k / 512);
    for m in 0..LEN_K {
        p[m] &= MASK;
    }
    p
}

/// The high bits w1 of one rounded value: floor(((p + 512) mod 2^14)/1,024).
#[inline(always)]
pub fn bucket(p: u16) -> u8 {
    ((p.wrapping_add(HALF) & MASK) / BUCKET) as u8
}

/// The square of how far p lies beyond 512 - margin from the middle of its range, where bias = margin - 512,
/// or 0 if it lies closer. Since (p mod 2^14 + 512) mod 1,024 equals (p + 512) mod 1,024, p needs no 14-bit
/// mask. No value here can wrap; the wrapping forms keep overflow checks out of the loop of `row_score`, so
/// that it runs on vectors.
#[inline(always)]
fn cost(p: u16, bias: i32) -> u32 {
    let off = p.wrapping_add(HALF) & (BUCKET - 1);
    let far = if off < HALF { HALF.wrapping_sub(off) } else { off.wrapping_sub(HALF) };
    let past = bias.wrapping_add(far as i32);
    let past = if past < 0 { 0 } else { past as u32 };
    past.wrapping_mul(past)
}

/// The score of the 256 sums base + rotated. Each cost is at most margin squared, where bias = margin - 512.
/// For the score of section 6 this is 122^2.
#[inline(always)]
fn row_score(base: &[u16], rotated: &[u16], bias: i32) -> u32 {
    let mut sum = 0u32;
    for n in 0..N {
        sum = sum.wrapping_add(cost(base[n].wrapping_add(rotated[n]), bias));
    }
    sum
}

/// The score of each offset, in order of k. An entry a of p_k adds the square of how far |a mod± 1024|
/// exceeds 512 - `margin`; the score of section 6 has 512 - `margin` = 390.
pub fn scores(table: &OffsetTable, margin: i32, w: &[u16]) -> Vec<u32> {
    assert!(w.len() == LEN_K, "w~ has 1,536 values");
    let (bias, mut scores) = (margin - HALF as i32, Vec::with_capacity(OFFSETS));
    for second in 0..OFFSETS / 512 {
        table.add_scores(w, second, bias, &mut scores);
    }
    scores
}

/// The least rank at or above floor. The rank of offset k is 2^13 times its score plus k, so ranks order
/// offsets by score and then by k.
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

/// Adds c_j times coefficient j + k of c to cc_k, with X^256 = -1.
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

/// `cc` = c c^* over the integers: coefficient k is the sum over j of c_(j + k) c_j, with a sign at each
/// wrap. Since c has 49 nonzero coefficients, the sum runs over their places alone.
pub fn self_product(c: &[i64; N]) -> [i64; N] {
    let (places, mut cc) = (nonzero(c), [0; N]);
    for i in 0..places.len() {
        add_products(c, places[i], &mut cc);
    }
    cc
}

/// Whether c passes the challenge filter: the sum of cc_i^2 over i = 1 to 127 is at most 1,250.
pub fn passes(cc: &[i64; N]) -> bool {
    let mut sum = 0;
    for i in 1..N / 2 {
        sum += cc[i] * cc[i];
    }
    sum <= FILTER
}

/// The outcome of a pick: the offset k, w1, the challenge hash c tilde, the challenge c and its product `cc`
/// = c c^*.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pick {
    pub offset: usize,
    /// w1, 1,536 values from 0 to 15.
    pub w1: Vec<u8>,
    pub ctilde: [u8; 48],
    pub c: [i64; N],
    pub cc: [i64; N],
}

impl Pick {
    /// The offset o_k = (X^(k mod 512), X^floor(k/512), 0, 0, 0) as 1,280 coefficients, with X^256 = -1.
    pub fn offset(&self) -> Vec<i64> {
        let mut y = vec![0; LEN_L];
        y[self.offset % N] = if self.offset % 512 < N { 1 } else { -1 };
        y[N + self.offset / 512] = 1;
        y
    }
}

/// w1, the high bits of each rounded value.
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

/// The pick at this offset, if its challenge passes the challenge filter.
fn pick_at(table: &OffsetTable, mu: &[u8; 64], w: &[u16], offset: usize) -> Option<Pick> {
    let w1 = buckets(&phases(table, w, offset));
    let ctilde = ctilde(mu, &widened(&w1));
    let c = ball(&ctilde);
    let cc = self_product(&c);
    if passes(&cc) { Some(Pick { offset, w1, ctilde, c, cc }) } else { None }
}

/// Pick on w~, 1,536 values below 2^14: the first of the 16 best offsets, by score and then by k, whose
/// challenge passes the challenge filter. Returns `None` if none passes, and the attempt then ends.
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
