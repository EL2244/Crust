//! What the list of a key fixes: the variances of its draws and the weights in its rests, all as integers.
use crate::Digest;
use crate::hash;
use crate::list;
use crate::list::List;
use crate::sets;
use crate::sets::choose;
use crate::tables;
use glaze::params::Row;
use mldsa::keccak::Xof;

/// Weights count in units of 2^-WEIGHT.
pub const WEIGHT: u32 = 30;
/// Variances are fractions over 2^16, or over 2^4 in draws on the grid, which count steps of 2^-6.
const UNIT: u64 = 1 << 16;
/// The variance of the noise in u_0, in thousandths of rho^2. Each of any m parties brings one part in m of it.
const CENTRE: u64 = 100_000;

/// The numbers of a key.
#[derive(Clone)]
pub struct Class {
    /// The rows and sets that the key may sign at.
    pub list: List,
    /// The listed rows.
    pub rows: Vec<Row>,
    /// The sizes of signer sets, rising.
    pub sizes: Vec<usize>,
    /// The numerators of the variances on both parts, by level: level a < m - 1 is the noise of a group of a + 1
    /// parties, and level m - 1 is a piece.
    pub levels: Vec<[u64; 2]>,
    /// The same for the noise that a party adds to u_0, on a recentred key.
    pub centre: Option<[u64; 2]>,
    /// Makes the first draw of this level fail, which a stream does with chance under 2^-119.
    #[cfg(test)]
    pub spoil: Option<usize>,
    /// Stretches each rest before its check, in thousandths, unless it is zero.
    #[cfg(test)]
    pub stretch: i64,
    /// Stands for each drawn value, unless it is zero.
    #[cfg(test)]
    pub fill: i32,
    /// Changes the draw of this level and set once, where it is the first of a batch, as a fault would.
    #[cfg(test)]
    pub bend: std::sync::Arc<std::sync::Mutex<Option<(usize, u32)>>>,
    /// Changes one value once at the place of this number in the first program, as a fault would.
    #[cfg(test)]
    pub slip: std::sync::Arc<std::sync::Mutex<Option<u8>>>,
}

/// The numerators of thousandths rho^2 / parts, rounded to the nearest.
fn numerators(row: &Row, thousandths: u64, parts: u64) -> [u64; 2] {
    let mut out = [0; 2];
    for p in 0..2 {
        let (w, den) = (row.widths[p] as u128, 1_000_000_000 * parts as u128);
        out[p] = ((2 * thousandths as u128 * w * w * UNIT as u128 + den) / (2 * den)) as u64;
    }
    out
}

/// The rows of a list.
fn rows_of(list: &List) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    for x in 0..list.rows().len() {
        rows.push(row_of!(list, list.rows()[x])?);
    }
    Some(rows)
}

/// Whether a row has this many signers.
fn sized(rows: &[Row], size: usize) -> bool {
    let mut found = false;
    for x in 0..rows.len() {
        found |= rows[x].signers == size;
    }
    found
}

/// Whether each size has a line of weights.
fn tabled(first: &Row, sizes: &[usize]) -> bool {
    let mut all = true;
    for x in 0..sizes.len() {
        all &= tables::weights(first.t, first.n, sizes[x]).is_some();
    }
    all
}

/// omega_j, from the weights by s and a.
fn omega(beta: &[Vec<i64>], j: usize) -> i64 {
    let (m, mut out) = (beta.len(), 0);
    for s in 1..m {
        for a in 0..s {
            out += beta[s][a] * (choose(m - j - 1, a) * choose(j, s - 1 - a)) as i64;
        }
    }
    out
}

impl Class {
    /// For a list whose rows have N > T.
    pub fn new(list: &List) -> Option<Class> {
        let rows = rows_of(list)?;
        if rows.is_empty() {
            return None;
        }
        let (first, mut sizes) = (rows[0], Vec::new());
        for size in first.t..first.n + 1 {
            if sized(&rows, size) {
                sizes.push(size);
            }
        }
        let given = tables::variances(first.t, first.n)?;
        let mut levels = Vec::with_capacity(given.len());
        for a in 0..given.len() {
            levels.push(numerators(&first, given[a], 1));
        }
        let centre =
            if first.recentred() { Some(numerators(&first, CENTRE, given.len() as u64)) } else { None };
        if !tabled(&first, &sizes) {
            return None;
        }
        let list = list.clone();
        Some(Class {
            list,
            rows,
            sizes,
            levels,
            centre,
            #[cfg(test)]
            spoil: None,
            #[cfg(test)]
            stretch: 0,
            #[cfg(test)]
            fill: 0,
            #[cfg(test)]
            bend: Default::default(),
            #[cfg(test)]
            slip: Default::default(),
        })
    }

    /// One at the first call for the place that slips, and else zero.
    #[cfg(test)]
    pub fn slips(&self, at: u8) -> i32 {
        self.slip.lock().unwrap().take_if(|s| *s == at).is_some() as i32
    }

    /// N, the parties.
    pub fn n(&self) -> usize {
        self.rows[0].n
    }

    /// m = N - T + 1, the holders of a piece.
    pub fn m(&self) -> usize {
        self.levels.len()
    }

    /// The polynomials of the first and of the second part of a vector.
    pub fn parts(&self) -> (usize, usize) {
        (self.rows[0].format.l(), self.rows[0].format.k())
    }

    /// The polynomials of a vector.
    pub fn polys(&self) -> usize {
        self.parts().0 + self.parts().1
    }

    /// D, the scale of shares and rests off the grid. On the grid their scale is 64 D.
    pub fn scale(&self) -> i64 {
        list::scale(&self.rows[0])
    }

    /// The sampler of a pair of variances.
    pub fn shape(&self, v: [u64; 2]) -> gauss::Shape {
        gauss::Shape::new((v[0], unit!(self.list)), (v[1], unit!(self.list)), self.parts().0, self.parts().1)
    }

    fn weights(&self, size: usize) -> Vec<i32> {
        match tables::weights(self.rows[0].t, self.n(), size) {
            Some(line) => line,
            None => Vec::new(),
        }
    }

    /// The weights beta[s][a] of the estimates, for a signer set of this size.
    fn beta(&self, size: usize) -> Vec<Vec<i64>> {
        let (m, idle, line) = (self.m(), self.n() - size, self.weights(size));
        let (mut beta, mut next) = (vec![vec![0i64; m]; m], 0);
        for s in 1..m {
            for a in (s - 1).saturating_sub(idle)..s {
                beta[s][a] = line[next] as i64;
                next += 1;
            }
        }
        beta
    }

    /// W[a][j] for a signer set of this size: the weight in Y of a draw of level a, j of whose other holders are idle.
    /// Y is 2^30 D times the share, less D times the weighted estimates.
    pub fn table(&self, size: usize) -> Vec<Vec<i64>> {
        let (m, idle, d, beta) = (self.m(), self.n() - size, self.scale(), self.beta(size));
        let mut out = Vec::with_capacity(m);
        for a in 0..m - 1 {
            let mut level = Vec::with_capacity(m);
            for j in 0..a.min(idle) + 1 {
                level.push(-d * beta[a + 1][a - j]);
            }
            out.push(level);
        }
        let mut last = Vec::with_capacity(m);
        for j in 0..(m - 1).min(idle) + 1 {
            last.push(((d / (m - j) as i64) << WEIGHT) - d * omega(&beta, j));
        }
        out.push(last);
        out
    }

    /// The digest of all these numbers, which the description carries.
    pub fn digest(&self) -> Digest {
        let mut x = hash("glaze/key-class", &[]);
        for r in 0..self.rows.len() {
            x.absorb(&record_of!(self.list, &self.rows[r]));
        }
        for a in 0..self.levels.len() {
            absorb_pair(&mut x, self.levels[a]);
        }
        absorb_pair(&mut x, self.centre.unwrap_or([0; 2]));
        for s in 0..self.sizes.len() {
            absorb_line(&mut x, &self.weights(self.sizes[s]));
        }
        #[cfg(feature = "joined")]
        if self.list.grid() > 0 {
            x.absorb(&(self.list.grid() as u64).to_le_bytes());
        }
        x.digest64()
    }

    /// The listed sets that hold party i, or none where all sets serve.
    pub fn own_sets(&self, i: usize) -> Vec<u32> {
        let (sets, mut out) = (self.list.sets(), Vec::new());
        for x in 0..sets.len() {
            if sets[x] >> i & 1 == 1 {
                out.push(sets[x]);
            }
        }
        out
    }

    /// The number of sets of the listed sizes that hold a party.
    pub fn own_count(&self) -> usize {
        let mut count = 0;
        for x in 0..self.sizes.len() {
            count += choose(self.n() - 1, self.sizes[x] - 1);
        }
        count
    }

    /// All sets of the listed sizes that hold party i.
    pub fn all_sets(&self, i: usize) -> Vec<u32> {
        let mut out = Vec::new();
        for x in 0..self.sizes.len() {
            let others = sets::subsets(self.n() - 1, self.sizes[x] - 1);
            for y in 0..others.len() {
                out.push(sets::with(i, others[y]));
            }
        }
        out
    }
}

fn absorb_pair(x: &mut Xof, v: [u64; 2]) {
    x.absorb(&v[0].to_le_bytes());
    x.absorb(&v[1].to_le_bytes());
}

fn absorb_line(x: &mut Xof, line: &[i32]) {
    for w in 0..line.len() {
        x.absorb(&(line[w] as u32).to_le_bytes());
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// For each class with N > T, the list of all its rows.
    fn all() -> Vec<Class> {
        let same = |a: &Row, b: &Row| (a.format, a.widths, a.t, a.n) == (b.format, b.widths, b.t, b.n);
        let rows = |a: &Row| list::ROWS.iter().filter(|b| same(a, b)).map(|b| b.number).collect::<Vec<_>>();
        let first = list::ROWS.iter().filter(|a| a.n > a.t && rows(a)[0] == a.number);
        first.map(|a| Class::new(&List::new(a, &rows(a), &[]).unwrap()).unwrap()).collect()
    }

    /// The same for the rows of the joined form.
    #[cfg(feature = "joined")]
    fn all_joined() -> Vec<Class> {
        let same = |a: &Row, b: &Row| (a.format, a.widths, a.t, a.n) == (b.format, b.widths, b.t, b.n);
        let core = || glaze_joined::rows::ROWS.iter().filter_map(|r| list::row(r.core.number));
        let of = |a: &Row| core().filter(|b| same(a, b)).map(|b| b.number).collect::<Vec<_>>();
        let first = core().filter(|a| a.n > a.t && of(a)[0] == a.number);
        let out: Vec<_> = first.map(|a| Class::new(&List::new(&a, &of(&a), &[]).unwrap()).unwrap()).collect();
        assert_eq!(out.len(), 9);
        out
    }

    #[cfg(not(feature = "joined"))]
    fn all_joined() -> Vec<Class> {
        Vec::new()
    }

    #[test]
    #[cfg(feature = "joined")]
    fn a_row_serves_listed_sets_of_its_own_size() {
        let (sets, first) = ([0x1fff, 0x7ffff], |size: usize| (0..size).collect::<Vec<_>>());
        assert!((0..=255).all(|x| glaze::list::row(x).is_none() || glaze_joined::rows::row(x).is_none()));
        assert!(list::row(203).is_some() && list::row(149).is_none());
        // A list that mixes the versions is refused, whichever row names the class.
        for first in [25, 202] {
            assert!(
                [[25, 202], [202, 25]]
                    .iter()
                    .all(|l| List::new(&list::row(first).unwrap(), l, &[]).is_none())
            );
        }
        for (a, b) in [(7, 10), (202, 204)] {
            let l = List::new(&list::row(a).unwrap(), &[a, b], &sets).unwrap();
            let serves = |row, set: &[usize]| l.serves(&list::row(row).unwrap(), set);
            assert!(serves(a, &first(13)) && serves(b, &first(19)));
            assert!(!serves(a, &first(19)) && !serves(b, &first(13)) && !serves(a, &first(14)[1..]));
            assert!(!serves(209 - a, &first(13)) && !serves(a + 10, &first(13)));
        }
    }

    /// The largest size that the sampler returns: 255 2^J, and half of at most 14 fair bits on each lower level.
    pub fn most(v: u64) -> u128 {
        262 << (0..).find(|&j| v <= (496 * UNIT) << (2 * j)).unwrap()
    }

    #[test]
    fn each_row_has_its_numbers_and_keeps_the_budget() {
        assert_eq!(all().len(), 13);
        let both: Vec<Class> = all().into_iter().chain(all_joined()).collect();
        for (c, size) in both.iter().flat_map(|c| c.sizes.iter().map(move |&s| (c, s))) {
            let (m, idle) = (c.m(), c.n() - size);
            assert_eq!(m, c.n() - c.rows[0].t + 1);
            assert_eq!(c.weights(size).len(), (1..m).map(|s| s.min(idle + 1)).sum::<usize>());
            for p in 0..2 {
                let budget = |by: f64| {
                    let groups = (0..m - 1).map(|a| choose(m, a + 1) as f64 / c.levels[a][p] as f64);
                    let centre = c.centre.map_or(0.0, |v| 1.0 / (m as u64 * v[p]) as f64);
                    let sum = groups.sum::<f64>() + centre + 1.0 / c.levels[m - 1][p] as f64;
                    sum * (c.rows[0].widths[p] as f64 / 1000.0).powi(2) * UNIT as f64 / by
                };
                assert!(budget(1.0) < 0.9996 && budget(0.999) > 1.0);
            }
            // A value fits 16 bits, the sum of a level 32, and Y 64.
            let (mut y, w) = (0u128, c.table(size));
            for a in 0..m {
                let top = most(c.levels[a][0].max(c.levels[a][1]));
                assert!(top < 1 << 13 && top * (choose(c.n() - 1, a) as u128) < 1 << 29);
                for j in 0..w[a].len() {
                    y += (choose(idle, j) * choose(size - 1, a - j)) as u128
                        * w[a][j].unsigned_abs() as u128
                        * top;
                }
            }
            let pieces = most(c.levels[m - 1][0].max(c.levels[m - 1][1])) * choose(c.n() - 1, m - 1) as u128;
            assert!(y < 1 << 54 && pieces * (c.scale() as u128) < 1 << 41);
        }
    }

    /// The weights are those of the deal of big keys with no recentring, up to its floating point.
    #[test]
    fn weights_are_the_least_squares_ones() {
        let keys = (1..26).flat_map(|t| (t..26).flat_map(move |n| (t..n + 1).map(move |size| (t, n, size))));
        let lines: Vec<_> = keys.filter_map(|k| Some((k, tables::weights(k.0, k.1, k.2)?))).collect();
        assert_eq!(lines.len(), 16);
        for ((t, n, size), given) in lines {
            let v = tables::variances(t, n).unwrap();
            let v: Vec<f64> = v.iter().map(|&x| x as f64 / 1000.0).collect();
            let (last, noise) = v.split_last().unwrap();
            let fit = |size| rime_wider::big::weights(n as u16, t as u16, size, *last, noise, None).0;
            let near = |w: Vec<(i64, i64, f64)>| {
                let close =
                    |(w, &g): (&(i64, i64, f64), &i32)| (w.2 * (1 << WEIGHT) as f64 - g as f64).abs() < 2.0;
                w.len() == given.len() && w.iter().zip(&given).all(close)
            };
            assert!(near(fit(size as u16)), "{t} of {n}, {size}");
            assert!(size == n || !near(fit(size as u16 + 1)));
        }
    }

    #[test]
    fn rows_at_n_equal_to_t_have_no_class() {
        let row = list::row(17).unwrap();
        assert!(Class::new(&List::new(&row, &[17], &[]).unwrap()).is_none());
    }

    #[test]
    fn the_digest_reads_rows_variances_and_weights() {
        let class = |rows: &[u8]| Class::new(&List::new(&list::row(7).unwrap(), rows, &[]).unwrap()).unwrap();
        let base = class(&[7, 8]).digest();
        let mut seen = vec![base, class(&[7]).digest(), class(&[7, 9]).digest()];
        for change in 0..4 {
            let mut c = class(&[7, 8]);
            match change {
                0 => c.rows[1].level += 1,
                1 => c.levels[6][1] += 1,
                2 => c.centre = None,
                _ => c.sizes[1] = 16,
            }
            seen.push(c.digest());
        }
        seen.sort();
        seen.dedup();
        assert_eq!((seen.len(), class(&[7, 8]).digest()), (7, base));
    }
}
