//! The sampled key check. The pairs of places and challenge are independent of the piece and may show. The piece, the
//! energies and the hits are secret.
use crate::Digest;
use crate::Key;
use crate::params::MOST_M;
use crate::params::Row;
use crate::samples;
use crate::samples::Sample;
use crate::spectrum::ROOTS;
use crate::spectrum::Tables;
use crate::test::weigh;
use crate::wipe::STEP;
use crate::wipe::Wiped;
use crate::wipe::cut;
use core::hint::black_box;
use mldsa::SignedPoly;

/// Zero if each coefficient lies from -2^nb on and below 2^nb.
fn outside(x: &[SignedPoly], nb: u32) -> u32 {
    let mut any = 0;
    for l in 0..x.len() {
        for j in 0..256 {
            any |= (x[l][j].wrapping_add(1 << nb) as u32) >> (nb + 1);
        }
    }
    any
}
/// The sum of the squares, for coefficients below 2^24 in size.
fn squares(x: &[SignedPoly]) -> u128 {
    let mut sum = 0i64;
    for l in 0..x.len() {
        for j in 0..256 {
            sum = sum.wrapping_add(i64::from(x[l][j]).wrapping_mul(i64::from(x[l][j])));
        }
    }
    sum as u128
}
/// Line 1 of the check, for coefficients below 2^24 in size. The result is still secret.
pub(crate) fn norms(row: &Row, x: &[SignedPoly]) -> bool {
    let (one, two) = (&x[..row.l1()], &x[row.l1()..]);
    let first = u128::from(row.a1 * row.x2).wrapping_mul(squares(one));
    let second = u128::from(row.a2 * row.x1).wrapping_mul(squares(two));
    let bound = u128::from(row.nr) * u128::from(row.x1 * row.x2);
    let over = (bound.wrapping_sub(first.wrapping_add(second)) >> 127) as u32;
    black_box(outside(one, row.nb1) | outside(two, row.nb2) | over) == 0
}

/// Adds coefficients 0 to 127 of p p* to gram.
fn add_gram(p: &SignedPoly, gram: &mut [i64]) {
    for j in 0..ROOTS {
        let mut sum = 0i64;
        for a in j..256 {
            sum = sum.wrapping_add(i64::from(p[a]).wrapping_mul(i64::from(p[a - j])));
        }
        for a in 0..j {
            sum = sum.wrapping_sub(i64::from(p[a]).wrapping_mul(i64::from(p[256 + a - j])));
        }
        gram[j] = gram[j].wrapping_add(sum);
    }
}
/// |c x|^2 from the autocorrelations of c and x.
#[inline(always)]
fn norm_of(auto: &[i32; ROOTS], gram: &[i64]) -> i64 {
    let (gram, mut sum) = (&gram[..ROOTS], 0i64);
    for j in 1..ROOTS {
        sum = sum.wrapping_add(i64::from(auto[j]).wrapping_mul(gram[j]));
    }
    sum.wrapping_mul(2).wrapping_add(i64::from(auto[0]).wrapping_mul(gram[0]))
}
/// One coefficient of c x, from a row of the matrix of c.
#[inline(always)]
fn coefficient(row: &[i16], x: &[i16; 256]) -> i64 {
    let (row, mut sum) = (&row[..256], 0i32);
    for j in 0..256 {
        sum = sum.wrapping_add(i32::from(row[j]).wrapping_mul(i32::from(x[j])));
    }
    i64::from(sum)
}

/// A piece that passed line 1, in the form that the samples read.
pub(crate) struct Sampled {
    row: Row,
    key: Wiped<Key>,
    label: Digest,
    /// The autocorrelations of the first part, of row 0 and of the scored rows, 128 values each.
    gram: Wiped<Vec<i64>>,
    /// The scored rows of the second part, whose bound is at most 2^15.
    two: Wiped<Vec<[i16; 256]>>,
}

/// The secret hits of a range of samples, for one draw of one run.
pub struct Tally {
    pub(crate) label: Digest,
    pub(crate) from: u64,
    pub(crate) to: u64,
    pub(crate) hits: Wiped<Vec<u64>>,
}

impl Sampled {
    pub(crate) fn new(row: &Row, x: &[SignedPoly], key: &Key, label: &Digest) -> Self {
        assert!(row.nb2 <= 15 && row.m <= MOST_M && row.nc < 1 << 40);
        let (l1, scored) = (row.l1(), row.scored());
        let (mut gram, mut two) = (Wiped::new(vec![0; 3 * ROOTS]), Wiped::new(vec![[0i16; 256]; scored]));
        for l in 0..l1 {
            add_gram(&x[l], &mut gram.0[..ROOTS]);
        }
        add_gram(&x[l1], &mut gram.0[ROOTS..2 * ROOTS]);
        for l in 0..scored {
            add_gram(&x[l1 + 1 + l], &mut gram.0[2 * ROOTS..]);
            for j in 0..256 {
                two.0[l][j] = x[l1 + 1 + l][j] as i16;
            }
        }
        Self { row: row.clone(), key: cut(key, 0), label: *label, gram, two }
    }
    /// E over 2^36, rounded up.
    fn level(&self, s: &Sample) -> u64 {
        let (m, gram, mut refined) = (self.row.m, &self.gram.0, 0i64);
        for r in 0..self.two.0.len() {
            let x = &self.two.0[r];
            for n in 0..m {
                let w = coefficient(s.c.row(s.sets[m * r + n]), x);
                refined = refined.wrapping_add(w.wrapping_mul(w));
            }
        }
        let (one, zero) = (norm_of(&s.auto, &gram[..ROOTS]), norm_of(&s.auto, &gram[ROOTS..]));
        let two = norm_of(&s.auto, &gram[2 * ROOTS..]);
        let energy =
            weigh(&self.row, i128::from(one), i128::from(zero), i128::from(two), i128::from(refined));
        (energy.wrapping_add((1 << 36) - 1) >> 36) as u64
    }
    /// Raises the hits at each level under x.
    #[inline(always)]
    fn raise(&self, x: u64, hits: &mut [u64]) {
        let mut level = self.row.lv;
        for z in 0..hits.len() {
            hits[z] = hits[z].wrapping_add(level.wrapping_sub(x) >> 63);
            level = level.wrapping_add(self.row.dl);
        }
    }
    /// Raises the hits for these samples, and all hits for each sample that ran out.
    fn take(&self, found: &[Sample], short: u64, hits: &mut [u64]) {
        for z in 0..hits.len() {
            hits[z] = hits[z].wrapping_add(short);
        }
        for a in 0..found.len() {
            self.raise(self.level(&found[a]), hits);
        }
    }
    fn batch(&self, tables: &Tables, first: u64, count: usize, hits: &mut [u64]) {
        let (found, short) = samples::batch(&self.row, tables, &self.key.0, &self.label, first, count);
        self.take(&found, short, hits);
    }
    /// The hits of the samples from from on and below to, which is at most nc.
    pub(crate) fn part(&self, tables: &Tables, from: u64, to: u64) -> Tally {
        ct::wiped!(STEP, {
            let (mut hits, mut at) = (Wiped::new(vec![0; self.row.counts.len()]), from);
            while at < to {
                let count = samples::batch_len(at, to);
                self.batch(tables, at, count as usize, &mut hits.0);
                at += count;
            }
            Tally { label: self.label, from, to, hits }
        })
    }
}

/// Line 7 of the check on the sum of the tallies, which the caller has found to tile the samples of one draw. The
/// result is still secret.
pub(crate) fn passes(row: &Row, tallies: &[Tally]) -> bool {
    let mut over = 0u64;
    for z in 0..row.counts.len() {
        let mut sum = 0u64;
        for a in 0..tallies.len() {
            sum = sum.wrapping_add(tallies[a].hits.0[z]);
        }
        over |= row.counts[z].wrapping_sub(sum) >> 63;
    }
    black_box(over) == 0
}

#[cfg(feature = "trial-rows")]
pub mod units;
