//! The sampled key check on all rests of a party. The pairs of places and challenge are independent of the pieces and
//! may show. Rests, energies and hits are secret. Eight rests lie side by side, so that one pair serves them at once.
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::frame::h;
use crate::params::MOST_M;
use crate::params::MOST_SCORED;
use crate::params::Row;
use crate::pieces::family;
use crate::pieces::shares::Shares;
use crate::pieces::shares::rounded;
use crate::samples;
use crate::samples::Sample;
use crate::spectrum::ROOTS;
use crate::spectrum::Sparse;
use crate::spectrum::Tables;
use crate::test::Long;
use crate::test::squares;
use crate::test::weigh;
use crate::wipe::Wiped;
use crate::wipe::cut;
use core::hint::black_box;
use mldsa::SignedPoly;
use zeroize::Zeroize;

/// The rests in a block.
const LANES: usize = 8;
type Lanes = [i32; LANES];
/// An entry of a table, which lies in one line of the cache.
#[derive(Clone, Copy)]
#[repr(align(32))]
struct Entry(Lanes);
impl Zeroize for Entry {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}
type Sums = [i64; LANES];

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
/// Zero if a rest passes line 2. The sums can wrap only where a coefficient lies outside its range.
fn refused(row: &Row, exact: &[Long], x: &[SignedPoly]) -> u32 {
    let (r1, r2, den, l1) = (row.x1 - 1, row.x2 - 1, row.den(), row.l1());
    let first = u128::from(row.a1 * r2).wrapping_mul(squares(&exact[..l1]) as u128);
    let second = u128::from(row.a2 * r1).wrapping_mul(squares(&exact[l1..]) as u128);
    let bound = u128::from(row.nr) * u128::from(r1 * r2) * u128::from(den * den);
    let over = (bound.wrapping_sub(first.wrapping_add(second)) >> 127) as u32;
    outside(&x[..l1], row.nb1) | outside(&x[l1..], row.nb2) | over
}
/// Coefficient j of p p*.
fn lag(p: &SignedPoly, j: usize) -> i64 {
    let mut sum = 0i64;
    for a in j..256 {
        sum = sum.wrapping_add(i64::from(p[a]).wrapping_mul(i64::from(p[a - j])));
    }
    for a in 0..j {
        sum = sum.wrapping_sub(i64::from(p[a]).wrapping_mul(i64::from(p[256 + a - j])));
    }
    sum
}
/// Adds coefficients 0 to 127 of p p* to a lane.
fn add_gram(p: &SignedPoly, gram: &mut [Sums], lane: usize) {
    for j in 0..ROOTS {
        gram[j][lane] = gram[j][lane].wrapping_add(lag(p, j));
    }
}
/// Writes -p, then p, into a lane.
fn put_twice(p: &SignedPoly, table: &mut [Entry], lane: usize) {
    for j in 0..256 {
        table[j].0[lane] = p[j].wrapping_neg();
        table[256 + j].0[lane] = p[j];
    }
}
/// |c x|^2 in each lane, from the autocorrelations of c and x.
#[inline(always)]
fn norms(auto: &[i32; ROOTS], gram: &[Sums]) -> Sums {
    let (gram, mut sum) = (&gram[..ROOTS], [0i64; LANES]);
    for j in 0..ROOTS {
        let k = i64::from(auto[j]) << usize::from(j > 0);
        for r in 0..LANES {
            sum[r] = sum[r].wrapping_add(k.wrapping_mul(gram[j][r]));
        }
    }
    sum
}
#[inline(always)]
fn add_lanes(sum: &mut Lanes, x: &Lanes) {
    for r in 0..LANES {
        sum[r] = sum[r].wrapping_add(x[r]);
    }
}
/// The sums of the listed entries of four windows, where the window of place p starts at entry p + 1 of the table.
#[inline(always)]
fn gather(table: &[Entry], p: &[usize; 4], back: &[u8]) -> [Lanes; 4] {
    let (w0, w1) = (&table[p[0] + 1..p[0] + 257], &table[p[1] + 1..p[1] + 257]);
    let (w2, w3) = (&table[p[2] + 1..p[2] + 257], &table[p[3] + 1..p[3] + 257]);
    let (mut s0, mut s1, mut s2, mut s3) = ([0; LANES], [0; LANES], [0; LANES], [0; LANES]);
    for a in 0..back.len() {
        let at = usize::from(back[a]);
        add_lanes(&mut s0, &w0[at].0);
        add_lanes(&mut s1, &w1[at].0);
        add_lanes(&mut s2, &w2[at].0);
        add_lanes(&mut s3, &w3[at].0);
    }
    [s0, s1, s2, s3]
}
#[inline(always)]
fn add_square(sum: &mut Sums, up: &Lanes, down: &Lanes) {
    for r in 0..LANES {
        let w = i64::from(up[r].wrapping_sub(down[r]));
        sum[r] = sum[r].wrapping_add(w.wrapping_mul(w));
    }
}

/// 255 - i for the places i of the coefficients that equal sign.
fn places_of(c: &Sparse, sign: i16) -> Vec<u8> {
    let mut out = Vec::with_capacity(c.len);
    for a in 0..c.len {
        if c.sign(a) == sign {
            out.push(255 - c.at[a]);
        }
    }
    out
}

/// A sample in the form that the tables read.
struct Pair {
    plus: Vec<u8>,
    minus: Vec<u8>,
    auto: [i32; ROOTS],
    sets: [u8; MOST_SCORED * MOST_M],
}
fn pairs_of(found: &[Sample]) -> Vec<Pair> {
    let mut out = Vec::with_capacity(found.len());
    for a in 0..found.len() {
        let x = &found[a];
        out.push(Pair { plus: places_of(&x.c, 1), minus: places_of(&x.c, -1), auto: x.auto, sets: x.sets });
    }
    out
}
/// Adds the squares of c x on the places of one row, four at a time. Coefficient p sums the entries 256 + p - i of the
/// table. A last group of fewer places reads its last place again, and does not count it.
#[inline(never)]
fn add_refined(table: &[Entry], x: &Pair, set: &[u8], sum: &mut Sums) {
    let last = set.len() - 1;
    for group in 0..set.len().div_ceil(4) {
        let n = 4 * group;
        let (p0, p1) = (usize::from(set[n]), usize::from(set[last.min(n + 1)]));
        let p = [p0, p1, usize::from(set[last.min(n + 2)]), usize::from(set[last.min(n + 3)])];
        let (up, down) = (gather(table, &p, &x.plus), gather(table, &p, &x.minus));
        for k in 0..(last + 1 - n).min(4) {
            add_square(sum, &up[k], &down[k]);
        }
    }
}
fn add_row(table: &[Entry], pairs: &[Pair], m: usize, s: usize, sums: &mut [Sums]) {
    for a in 0..pairs.len() {
        add_refined(table, &pairs[a], &pairs[a].sets[m * s..m * (s + 1)], &mut sums[a]);
    }
}
/// Raises each entry by a public count.
fn raise_all(hits: &mut [u64], count: u64) {
    for z in 0..hits.len() {
        hits[z] = hits[z].wrapping_add(count);
    }
}

/// The rests of a party, in the form that the samples read. Unused lanes hold zero.
pub(crate) struct Sampled {
    row: Row,
    key: Wiped<Key>,
    label: Digest,
    /// The number of rests, and zero if all of them pass line 2.
    rests: usize,
    bad: Wiped<u32>,
    /// For each block, the autocorrelations of the first part, of row 0 and of the scored rows, and for each scored
    /// row -p, then p.
    gram: Wiped<Vec<Sums>>,
    two: Wiped<Vec<Entry>>,
}

/// The secret hits of a range of samples, for one check of one run.
pub struct Tally {
    label: Digest,
    from: u64,
    to: u64,
    hits: Wiped<Vec<u64>>,
}

impl Sampled {
    fn empty(row: &Row, key: &Key, label: &Digest, rests: usize) -> Self {
        assert!(row.nb2 <= 15 && row.m <= MOST_M);
        let blocks = rests.div_ceil(LANES);
        Self {
            row: row.clone(),
            key: cut(key, 0),
            label: *label,
            rests,
            bad: Wiped::new(0),
            gram: Wiped::new(vec![[0; LANES]; 3 * ROOTS * blocks]),
            two: Wiped::new(vec![Entry([0; LANES]); 512 * row.scored() * blocks]),
        }
    }
    /// Lays rest number a into its lane.
    fn put(&mut self, a: usize, exact: &[Long]) {
        let (x, block, lane) = (rounded(&self.row, exact), a / LANES, a % LANES);
        *self.bad.0 |= refused(&self.row, exact, &x.0);
        let (at, l1, scored) = (3 * ROOTS * block, self.row.l1(), self.row.scored());
        for l in 0..l1 {
            add_gram(&x.0[l], &mut self.gram.0[at..at + ROOTS], lane);
        }
        add_gram(&x.0[l1], &mut self.gram.0[at + ROOTS..at + 2 * ROOTS], lane);
        for l in 0..scored {
            let from = 512 * (scored * block + l);
            add_gram(&x.0[l1 + 1 + l], &mut self.gram.0[at + 2 * ROOTS..at + 3 * ROOTS], lane);
            put_twice(&x.0[l1 + 1 + l], &mut self.two.0[from..from + 512], lane);
        }
    }
    /// Lines 1 to 3.
    pub(crate) fn new(row: &Row, gid: &Digest, i: Party, shares: &Shares) -> Self {
        let sets = family::quorums(row, i);
        let mut s = Self::empty(row, shares.own(), &h(b"check").part(gid).word(i).public(), sets.len());
        for a in 0..sets.len() {
            s.put(a, &shares.sums(row, sets[a]).0.rest.0);
        }
        s
    }
    /// Raises the hits at each level under E.
    #[inline(always)]
    fn raise(&self, energy: i128, hits: &mut [u64]) {
        let (x, mut level) = ((energy.wrapping_add((1 << 36) - 1) >> 36) as u64, self.row.lv);
        for z in 0..hits.len() {
            hits[z] = hits[z].wrapping_add(level.wrapping_sub(x) >> 63);
            level = level.wrapping_add(self.row.dl);
        }
    }
    /// Line 6 for one pair and the rests of a block.
    fn count(&self, block: usize, x: &Pair, refined: &Sums, hits: &mut [u64]) {
        let (at, levels) = (3 * ROOTS * block, self.row.counts.len());
        let one = norms(&x.auto, &self.gram.0[at..at + ROOTS]);
        let zero = norms(&x.auto, &self.gram.0[at + ROOTS..at + 2 * ROOTS]);
        let two = norms(&x.auto, &self.gram.0[at + 2 * ROOTS..at + 3 * ROOTS]);
        for r in 0..LANES {
            let from = levels * (LANES * block + r);
            let (a, b) = (i128::from(one[r]), i128::from(zero[r]));
            let energy = weigh(&self.row, a, b, i128::from(two[r]), i128::from(refined[r]));
            self.raise(energy, &mut hits[from..from + levels]);
        }
    }
    fn block(&self, block: usize, pairs: &[Pair], hits: &mut [u64]) {
        let mut sums = Wiped::new(vec![[0i64; LANES]; pairs.len()]);
        for s in 0..self.row.scored() {
            let from = 512 * (self.row.scored() * block + s);
            add_row(&self.two.0[from..from + 512], pairs, self.row.m, s, &mut sums.0);
        }
        for a in 0..pairs.len() {
            self.count(block, &pairs[a], &sums.0[a], hits);
        }
    }
    fn batch(&self, tables: &Tables, first: u64, count: usize, hits: &mut [u64]) {
        let (found, short) = samples::batch(&self.row, tables, &self.key.0, &self.label, first, count);
        self.take(&found, short, hits);
    }
    /// Counts the samples that were found, and those that ran out at each level.
    fn take(&self, found: &[Sample], short: u64, hits: &mut [u64]) {
        let pairs = pairs_of(found);
        raise_all(hits, short);
        for block in 0..self.rests.div_ceil(LANES) {
            self.block(block, &pairs, hits);
        }
    }
    /// The hits of the samples from from on and below to, which is at most nc.
    pub(crate) fn part(&self, tables: &Tables, from: u64, to: u64) -> Tally {
        let room = self.row.counts.len() * LANES * self.rests.div_ceil(LANES);
        let (mut hits, mut at) = (Wiped::new(vec![0; room]), from);
        while at < to {
            let count = samples::batch_len(at, to);
            self.batch(tables, at, count as usize, &mut hits.0);
            at += count;
        }
        Tally { label: self.label, from, to, hits }
    }
    /// Whether the tallies bear the label and, in their order, cover each sample once.
    pub(crate) fn tiled(&self, tallies: &[Tally]) -> bool {
        let (mut at, mut fine) = (0, true);
        for a in 0..tallies.len() {
            fine &= follows(&tallies[a], &self.label, at);
            at = tallies[a].to;
        }
        fine && at == self.row.nc
    }
    /// Line 7, on tallies that are tiled. The result is still secret.
    pub(crate) fn passes(&self, tallies: &[Tally]) -> bool {
        let (levels, mut over) = (self.row.counts.len(), u64::from(*self.bad.0));
        for p in 0..levels * self.rests {
            over |= self.row.counts[p % levels].wrapping_sub(total(tallies, p)) >> 63;
        }
        black_box(over) == 0
    }
}
/// Whether a tally bears the label and covers samples from at on.
fn follows(x: &Tally, label: &Digest, at: u64) -> bool {
    x.label == *label && x.from == at && x.to >= at
}
/// The sum of entry p over all tallies.
fn total(tallies: &[Tally], p: usize) -> u64 {
    let mut sum = 0u64;
    for a in 0..tallies.len() {
        sum = sum.wrapping_add(tallies[a].hits.0[p]);
    }
    sum
}

#[cfg(feature = "trial-rows")]
pub mod probe;
