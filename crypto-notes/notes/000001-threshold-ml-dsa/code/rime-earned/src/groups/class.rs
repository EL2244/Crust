//! The class of a key: its groups, the variances of its copies and the weights of a rest, all from the code.
use crate::Digest;
use crate::groups::draw::hx;
use crate::groups::sets::choose;
use crate::groups::sets::gcd;
use crate::params::Kind;
use crate::params::Row;
use crate::prime::PRIME;

/// Bits after the point of a copy, and of a weight for several signers.
pub(crate) const GRID: u32 = 5;
pub(crate) const BITS: u32 = 24;
/// The most parties that T - 1 leave out.
const MOST: usize = 9;

/// T, N and h; alpha_1 to alpha_m in thousandths; and 2^24 times gamma_(2,2), gamma_(3,2) and gamma_(3,3), for T
/// signers and for all N.
type Line = ([usize; 3], [u64; MOST], [[i64; 3]; 2]);

#[rustfmt::skip]
const TABLE: [Line; 7] = [
    ([7, 10, 2], [18_520, 18_520, 52_380, 8728, 0, 0, 0, 0, 0], [[466_034, 0, 0], [699_051, 0, 0]]),
    ([7, 10, 3], [19_780, 16_220, 18_130, 19_470, 0, 0, 0, 0, 0], [[484_635, 90_956, 118_835], [684_180, 0, 153_005]]),
    ([13, 19, 2], [54_660, 109_400, 772_900, 515_300, 772_900, 154_600, 51_530, 0, 0], [[133_055, 0, 0], [199_656, 0, 0]]),
    ([13, 19, 3], [56_690, 93_060, 247_700, 1_101_000, 825_200, 110_100, 55_010, 0, 0], [[136_320, 13_826, 15_738], [190_488, 0, 21_049]]),
    ([17, 25, 3], [91_680, 201_200, 738_800, 4_969_000, 6_211_000, 1_657_000, 2_485_000, 709_800, 29_580], [[79_107, 6154, 6771], [110_274, 0, 9140]]),
    ([17, 25, 4], [84_200, 184_800, 678_500, 1_318_000, 6_587_000, 2_635_000, 2_635_000, 188_200, 94_090], [[79_102, 6155, 6771], [110_269, 0, 9141]]),
    ([17, 25, 5], [79_950, 175_500, 644_200, 1_251_000, 1_399_000, 5_594_000, 2_797_000, 799_100, 99_890], [[79_095, 6158, 6771], [110_259, 0, 9142]]),
];

/// The weights for signer sets of one size, in units of 1 / (2^24 D kappa-bar): entry [z - 1][j - 1] is for a set of z
/// parties, j of whom sign.
pub(crate) type Weights = [[i64; 3]; MOST];

/// The numbers of a key.
#[derive(Clone)]
pub(crate) struct Class {
    pub row: Row,
    alpha: [u64; MOST],
    /// The weights for T signers and for all N.
    weights: [Weights; 2],
}

/// The line of the table for T, N and h.
fn line(row: &Row) -> Option<Line> {
    let mut found = None;
    for x in 0..TABLE.len() {
        let name = TABLE[x].0;
        if name[0] == row.t && name[1] == row.n && name[2] == row.h {
            found = Some(TABLE[x]);
        }
    }
    found
}
fn put(out: &mut Vec<u8>, x: u64) {
    out.extend_from_slice(&x.to_le_bytes());
}

impl Class {
    /// The class of a row on small groups.
    pub(crate) fn of(row: &Row) -> Option<Class> {
        if row.kind != Kind::Groups {
            return None;
        }
        let found = line(row)?;
        let mut class = Class { row: row.clone(), alpha: found.1, weights: [[[0; 3]; MOST]; 2] };
        class.weights = [class.solve(row.t, found.2[0])?, class.solve(row.n, found.2[1])?];
        Some(class)
    }
    /// The part of left[t] that the sets with several signers cover.
    fn covered(&self, w: &Weights, t: usize) -> i64 {
        let mut sum = 0;
        for z in 2..self.small() + 1 {
            for j in 2..z + 1 {
                sum += w[z - 1][j - 1] * (choose(t - 1, j - 1) * choose(self.m() - t, z - j)) as i64;
            }
        }
        sum
    }
    fn lower(&self, left: &mut [i64], from: usize, z: usize, weight: i64) {
        for t in from..left.len() {
            left[t] -= weight * self.kappa(z) * choose(self.m() - t, z - 1) as i64;
        }
    }
    /// The weights for one signer follow from t = m down. None unless each equation holds in integers and the weights
    /// of large sets are whole multiples of 2^24.
    fn solve(&self, size: usize, many: [i64; 3]) -> Option<Weights> {
        let (m, unit, mut w) = (self.m(), self.row.den() as i64 * self.kappa_bar(), [[0i64; 3]; MOST]);
        w[1][1] = many[0] * unit;
        w[2][1] = many[1] * unit;
        w[2][2] = many[2] * unit;
        let (from, mut left, mut off) = (size - self.t() + 1, vec![0i64; m + 1], 0);
        for t in from..m + 1 {
            let whole = (unit << BITS) / t as i64 - self.covered(&w, t);
            left[t] = whole;
        }
        for z in 1..self.n() - size + 2 {
            w[z - 1][0] = left[m - z + 1] / self.kappa(z);
            self.lower(&mut left, from, z, w[z - 1][0]);
            if z > self.small() {
                off |= w[z - 1][0] & ((1 << BITS) - 1);
            }
        }
        for t in from..m + 1 {
            off |= left[t];
        }
        if off == 0 { Some(w) } else { None }
    }
    pub(crate) fn t(&self) -> usize {
        self.row.t
    }
    pub(crate) fn n(&self) -> usize {
        self.row.n
    }
    /// The size of a group with a seed.
    pub(crate) fn h(&self) -> usize {
        self.row.h
    }
    /// m = N - T + 1.
    pub(crate) fn m(&self) -> usize {
        self.row.holders()
    }
    /// g_0 = min(h, 3), the largest set whose copy serves several signers.
    pub(crate) fn small(&self) -> usize {
        if self.h() < 3 { self.h() } else { 3 }
    }
    /// The windows of a set of z parties that hold one member.
    pub(crate) fn kappa(&self, z: usize) -> i64 {
        if z <= self.h() { 1 } else { (self.h() / gcd(z, self.h())) as i64 }
    }
    /// The least common multiple of these counts.
    pub(crate) fn kappa_bar(&self) -> i64 {
        let mut out = 1;
        for z in 1..self.m() + 1 {
            out = out * self.kappa(z) / gcd(out as usize, self.kappa(z) as usize) as i64;
        }
        out
    }
    /// The polynomials of the first part, and of a vector.
    pub(crate) fn l(&self) -> usize {
        self.row.l1()
    }
    pub(crate) fn polys(&self) -> usize {
        self.row.both()
    }
    /// The shared seeds of a party.
    pub(crate) fn seeds(&self) -> usize {
        choose(self.n() - 1, self.h() - 1)
    }
    /// The weights for signer sets of this size, T or N.
    pub(crate) fn weights(&self, size: usize) -> &Weights {
        &self.weights[usize::from(size != self.t())]
    }
    /// The variances of a copy of a set of z parties on both parts, in squared steps of the grid and rounded up.
    pub(crate) fn steps(&self, z: usize) -> [u64; 2] {
        let (widths, mut out) = ([self.row.p1, self.row.p2], [0; 2]);
        for p in 0..2 {
            let whole = u128::from(self.alpha[z - 1] * widths[p] * widths[p]) << (2 * GRID);
            out[p] = whole.div_ceil(1_000_000_000) as u64;
        }
        out
    }
    /// The sampler of these variances.
    pub(crate) fn shape(&self, steps: [u64; 2]) -> gauss::Shape {
        gauss::Shape::new((steps[0], 1), (steps[1], 1), self.l(), self.polys() - self.l())
    }
    fn put_size(&self, z: usize, out: &mut Vec<u8>) {
        put(out, self.steps(z)[0]);
        put(out, self.steps(z)[1]);
        for x in 0..6 {
            put(out, self.weights[x / 3][z - 1][x % 3] as u64);
        }
    }
    /// The record of the row, all alpha and all weights, as they lie in memory.
    pub(crate) fn numbers(&self) -> Vec<u8> {
        let mut out = self.row.record();
        for z in 0..MOST {
            put(&mut out, self.alpha[z]);
        }
        for x in 0..6 * MOST {
            put(&mut out, self.weights[x / (3 * MOST)][x / 3 % MOST][x % 3] as u64);
        }
        out
    }
    /// Flips a bit of the first alpha (0), of the first, the last or an inner weight (1, 2, 3) or of the row (4), or the
    /// low bit of any alpha (5 to 13) or weight (from 14).
    #[cfg(feature = "trial-rows")]
    pub(crate) fn bend(&mut self, which: usize) {
        match which {
            0 => self.alpha[0] ^= 1,
            1 => self.weights[0][0][0] ^= 1,
            2 => self.weights[1][MOST - 1][2] ^= 1 << 62,
            3 => self.weights[1][1][0] ^= 1,
            4 => self.row.lm ^= 1,
            5..14 => self.alpha[which - 5] ^= 1,
            _ => self.weights[(which - 14) / (3 * MOST)][(which - 14) / 3 % MOST][(which - 14) % 3] ^= 1,
        }
    }
    /// The digest cd of the record of the row, the empty list of sets and all these numbers.
    pub(crate) fn digest(&self) -> Digest {
        let mut numbers = Vec::new();
        put(&mut numbers, self.h() as u64);
        put(&mut numbers, u64::from(PRIME));
        for z in 1..self.m() + 1 {
            self.put_size(z, &mut numbers);
        }
        hx(b"class").part(&self.row.record()).part(&[]).part(&numbers).public()
    }
}
