//! The class of a key: its groups, the variances of its copies and the weights of a rest, all from the code.
use crate::sets::choose;
use crate::sets::gcd;
use glaze::draw::Draw;
use glaze_joined::form::Form;
use glaze_joined::keys::List;
use glaze_joined::rows;
use glaze_joined::rows::Row;

/// Bits after the point of a copy.
pub const GRID: u32 = 5;
/// Bits after the point of a weight for several signers.
pub const BITS: u32 = 24;
/// The most parties that T - 1 leave out.
const MOST: usize = 9;

/// T, N and h; alpha_1 to alpha_m in thousandths; and 2^24 times gamma_(2,2), gamma_(3,2) and gamma_(3,3), for T
/// signers and for all N.
#[derive(Clone, Copy)]
struct Line {
    sizes: [usize; 3],
    alpha: [u64; MOST],
    many: [[i64; 3]; 2],
}

#[rustfmt::skip]
const TABLE: [Line; 7] = [
    Line { sizes: [7, 10, 2], alpha: [18_520, 18_520, 52_380, 8728, 0, 0, 0, 0, 0], many: [[466_034, 0, 0], [699_051, 0, 0]] },
    Line { sizes: [7, 10, 3], alpha: [19_780, 16_220, 18_130, 19_470, 0, 0, 0, 0, 0], many: [[484_635, 90_956, 118_835], [684_180, 0, 153_005]] },
    Line { sizes: [13, 19, 2], alpha: [54_660, 109_400, 772_900, 515_300, 772_900, 154_600, 51_530, 0, 0], many: [[133_055, 0, 0], [199_656, 0, 0]] },
    Line { sizes: [13, 19, 3], alpha: [56_690, 93_060, 247_700, 1_101_000, 825_200, 110_100, 55_010, 0, 0], many: [[136_320, 13_826, 15_738], [190_488, 0, 21_049]] },
    Line { sizes: [17, 25, 3], alpha: [91_680, 201_200, 738_800, 4_969_000, 6_211_000, 1_657_000, 2_485_000, 709_800, 29_580], many: [[79_107, 6154, 6771], [110_274, 0, 9140]] },
    Line { sizes: [17, 25, 4], alpha: [84_200, 184_800, 678_500, 1_318_000, 6_587_000, 2_635_000, 2_635_000, 188_200, 94_090], many: [[79_102, 6155, 6771], [110_269, 0, 9141]] },
    Line { sizes: [17, 25, 5], alpha: [79_950, 175_500, 644_200, 1_251_000, 1_399_000, 5_594_000, 2_797_000, 799_100, 99_890], many: [[79_095, 6158, 6771], [110_259, 0, 9142]] },
];

/// The weights for signer sets of one size, in units of 1 / (2^24 D kappa-bar): entry [z - 1][j - 1] is for a set of z
/// parties, j of whom sign.
pub type Weights = [[i64; 3]; MOST];

/// The numbers of a key. Only [Class::of] makes it, from a list and the tables.
#[derive(Clone)]
pub struct Class {
    list: List,
    rows: Vec<Row>,
    line: Line,
    weights: [Weights; 2],
}

/// The rows of a list in its form.
fn rows_of(list: &List) -> Option<Vec<Row>> {
    let (mut out, mut all) = (Vec::with_capacity(list.rows().len()), true);
    for x in 0..list.rows().len() {
        match list.row(list.rows()[x]) {
            Some(row) => out.push(row),
            None => all = false,
        }
    }
    if all { Some(out) } else { None }
}

/// The line of the table for the sizes of a row.
fn line_of(first: &Row) -> Option<Line> {
    let mut found = None;
    for x in 0..TABLE.len() {
        if TABLE[x].sizes == [first.core.t, first.core.n, first.groups[0] as usize] {
            found = Some(TABLE[x]);
        }
    }
    found
}

impl Class {
    /// The class of a list of rows for keys on groups.
    pub fn of(list: &List) -> Option<Class> {
        let listed = rows_of(list)?;
        let line = line_of(listed.first()?)?;
        let mut class = Class { list: list.clone(), rows: listed, line, weights: [[[0; 3]; MOST]; 2] };
        class.weights =
            [class.solve(class.t(), class.line.many[0])?, class.solve(class.n(), class.line.many[1])?];
        let mut sized = true;
        for x in 0..class.rows.len() {
            sized &= class.weights(class.rows[x].core.signers).is_some();
        }
        if sized { Some(class) } else { None }
    }

    /// What the weights for several signers give at t.
    fn several(&self, w: &Weights, t: usize) -> i64 {
        let (m, mut sum) = (self.m(), 0);
        for z in 2..self.small() + 1 {
            for j in 2..z + 1 {
                sum += w[z - 1][j - 1] * (choose(t - 1, j - 1) * choose(m - t, z - j)) as i64;
            }
        }
        sum
    }

    /// The weights for one signer follow from t p(t) = 1, from t = m down. None unless each equation holds in
    /// integers and the weights of large sets are whole multiples of 2^24.
    fn solve(&self, size: usize, many: [i64; 3]) -> Option<Weights> {
        let (m, unit, mut w) = (self.m(), self.scale() * self.kappa_bar(), [[0i64; 3]; MOST]);
        (w[1][1], w[2][1], w[2][2]) = (many[0] * unit, many[1] * unit, many[2] * unit);
        let (from, mut left, mut off) = (size - self.t() + 1, vec![0i64; m + 1], 0);
        for t in from..m + 1 {
            let rest = (unit << BITS) / t as i64 - self.several(&w, t);
            left[t] = rest;
        }
        for z in 1..self.n() - size + 2 {
            let one = left[m - z + 1] / self.kappa(z);
            w[z - 1][0] = one;
            for t in from..m + 1 {
                let rest = left[t] - one * self.kappa(z) * choose(m - t, z - 1) as i64;
                left[t] = rest;
            }
            if z > self.small() {
                off |= one & ((1 << BITS) - 1);
            }
        }
        for t in from..m + 1 {
            off |= left[t];
        }
        if off == 0 { Some(w) } else { None }
    }

    /// The class of these rows and sets whose digest is cd, in the plain or the tossed form. The records in cd name
    /// the form.
    pub fn named(rows: &[u8], sets: &[u32], cd: &[u8]) -> Option<Class> {
        let plain = Class::of(&List::formed(Form::PLAIN, rows, sets)?)?;
        let tossed = Class::of(&List::formed(Form::TOSSED, rows, sets)?)?;
        if tossed.digest()[..] == *cd {
            Some(tossed)
        } else if plain.digest()[..] == *cd {
            Some(plain)
        } else {
            None
        }
    }

    /// For tests: the same class with all variances times a factor in thousandths.
    #[cfg(feature = "lab")]
    pub fn widened(&self, factor: u64) -> Class {
        let mut out = self.clone();
        out.line.alpha = out.line.alpha.map(|a| a * factor / 1000);
        out
    }

    /// The list.
    pub fn list(&self) -> &List {
        &self.list
    }

    /// The listed rows.
    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// T.
    pub fn t(&self) -> usize {
        self.line.sizes[0]
    }

    /// N.
    pub fn n(&self) -> usize {
        self.line.sizes[1]
    }

    /// h, the size of a group with a seed.
    pub fn h(&self) -> usize {
        self.line.sizes[2]
    }

    /// m = N - T + 1.
    pub fn m(&self) -> usize {
        self.n() - self.t() + 1
    }

    /// g_0 = min(h, 3), the largest set whose copy serves several signers.
    pub fn small(&self) -> usize {
        self.h().min(3)
    }

    /// The windows of a set of z parties that hold one member.
    pub fn kappa(&self, z: usize) -> i64 {
        if z <= self.h() { 1 } else { (self.h() / gcd(z, self.h())) as i64 }
    }

    /// The least common multiple of these counts.
    pub fn kappa_bar(&self) -> i64 {
        let mut out = 1;
        for z in 1..self.m() + 1 {
            out = out * self.kappa(z) / gcd(out as usize, self.kappa(z) as usize) as i64;
        }
        out
    }

    /// The polynomials of the first part.
    pub fn l(&self) -> usize {
        self.rows[0].core.format.l()
    }

    /// The polynomials of a vector.
    pub fn polys(&self) -> usize {
        self.l() + self.rows[0].core.format.k()
    }

    /// The scale D.
    pub fn scale(&self) -> i64 {
        glaze::list::scale(&self.rows[0].core)
    }

    /// The shared seeds of a party.
    pub fn seeds(&self) -> usize {
        choose(self.n() - 1, self.h() - 1)
    }

    /// The weights for signer sets of this size, T or N.
    pub fn weights(&self, size: usize) -> Option<&Weights> {
        if size == self.t() {
            Some(&self.weights[0])
        } else if size == self.n() {
            Some(&self.weights[1])
        } else {
            None
        }
    }

    /// Whether a row of this size is listed.
    pub fn signs(&self, size: usize) -> bool {
        let mut found = false;
        for x in 0..self.rows.len() {
            found |= self.rows[x].core.signers == size;
        }
        found
    }

    /// The variances of a copy of a set of z parties on both parts, in squared steps of the grid and rounded up.
    pub fn steps(&self, z: usize) -> [u64; 2] {
        let mut out = [0; 2];
        for p in 0..2 {
            let w = self.rows[0].core.widths[p] as u128;
            out[p] = ((self.line.alpha[z - 1] as u128 * w * w) << (2 * GRID)).div_ceil(1_000_000_000) as u64;
        }
        out
    }

    /// The sampler of these variances.
    pub fn shape(&self, steps: [u64; 2]) -> gauss::Shape {
        gauss::Shape::new((steps[0], 1), (steps[1], 1), self.l(), self.polys() - self.l())
    }

    /// The digest cd of the records of the rows, the listed sets and all these numbers.
    pub fn digest(&self) -> [u8; 64] {
        let (mut records, mut numbers, mut sets) = (Vec::new(), Vec::new(), Vec::new());
        for x in 0..self.list.sets().len() {
            sets.extend_from_slice(&self.list.sets()[x].to_le_bytes());
        }
        for x in 0..self.rows.len() {
            records.extend_from_slice(&rows::record(&self.rows[x]));
        }
        numbers.extend_from_slice(&(self.h() as u64).to_le_bytes());
        numbers.extend_from_slice(&(rows::RESPONSE_PRIME as u64).to_le_bytes());
        for z in 1..self.m() + 1 {
            numbers.extend_from_slice(&self.steps(z)[0].to_le_bytes());
            numbers.extend_from_slice(&self.steps(z)[1].to_le_bytes());
            for x in 0..6 {
                let line = self.weights[x / 3][z - 1];
                numbers.extend_from_slice(&(line[x % 3] as u64).to_le_bytes());
            }
        }
        let mut out = [0u8; 64];
        Draw::new("glaze-groups/class", &[&records, &sets, &numbers]).fill(&mut out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn class(number: u8) -> Class {
        Class::of(&List::new(&[number], &[]).unwrap()).unwrap()
    }

    /// The budget holds on both parts, the floor of a row is the variance of its rests, and sums fit their words.
    #[test]
    fn each_row_has_a_class_within_its_budget() {
        for row in rows::GROUPED {
            let (c, size) = (class(row.core.number), row.core.signers);
            let (m, unit, w) =
                (c.m(), (c.scale() * c.kappa_bar()) as f64 * 2f64.powi(24), c.weights(size).unwrap());
            for p in 0..2 {
                let rho = row.core.widths[p] as f64 * 0.032;
                let all =
                    |z: usize| (choose(m, z) as i64 * z as i64 * c.kappa(z) / z.min(c.h()) as i64) as f64;
                let budget: f64 = (1..m + 1).map(|z| all(z) * rho * rho / (c.steps(z)[p] - 4) as f64).sum();
                assert!(budget < 1.0 && budget > 0.998, "{} {budget}", row.core.number);
            }
            let (mut variance, mut small, mut large) = (0.0, 0.0, 0.0);
            for (z, j) in (1..m + 1).flat_map(|z| (1..z.min(3) + 1).map(move |j| (z, j))) {
                let count =
                    (choose(size - 1, j - 1) * choose(c.n() - size, z - j)) as f64 * c.kappa(z) as f64;
                let x = w[z - 1][j - 1] as f64;
                variance += count * (x / unit).powi(2) * c.line.alpha[z - 1] as f64;
                // The sampler returns no value past 24 deviations.
                let most = count * x.abs() * 24.0 * (c.steps(z)[0] as f64).sqrt();
                if z > c.small() { large += most / 2f64.powi(24) } else { small += most }
            }
            assert_eq!(variance.floor() as i64, row.groups[1], "{}", row.core.number);
            assert!(small < 2f64.powi(54) && large < 2f64.powi(30) / 4.0, "{small} {large}");
        }
    }

    #[test]
    fn other_sizes_and_other_rows_have_no_class() {
        let c = class(141);
        assert!(c.solve(17, [79_107, 6154, 6771]).is_some() && c.weights(18).is_none());
        assert!(
            Class { line: Line { sizes: [6, 10, 3], ..c.line }, ..class(148) }.solve(6, [0; 3]).is_none()
        );
        assert_eq!(c.weights[0][8][0], (2520 * 3 / 9) << BITS);
        assert!(Class::of(&List::new(&[203], &[]).unwrap()).is_none());
        assert!(List::new(&[141, 142], &[]).is_none() && List::new(&[141, 221], &[]).is_none());
        assert!(Class::of(&List::new(&[141, 144], &[]).unwrap()).unwrap().digest() != c.digest());
    }
}
