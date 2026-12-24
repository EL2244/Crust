//! The code of rows: 12 values at the points 1 to 12, read at the columns 13 to 43.
use crate::params::{COLUMNS, FREE, GAPS, OPENED, WIDTH};
use crate::zq::four::{self, Four, LANES, Sums};
use crate::zq::{Sum, Zq};
use moulin_core::secret::Secret;

/// One value for each column.
pub type Columns = [Zq; COLUMNS];

/// Values of rows at all columns: column c holds its rows from c rows on.
pub struct Table {
    /// The count of rows.
    pub rows: usize,
    /// The values.
    pub data: Secret<Vec<Zq>>,
}

const fn choose(n: u64, k: u64) -> u64 {
    let (mut out, mut i) = (1, 0);
    while i < k {
        out = out * (n - i) / (i + 1);
        i += 1;
    }
    out
}

/// The size of the weight of point j among the points 1 to m at a point x above them. Its sign is (-1)^(m - j).
const fn weight(m: usize, j: usize, x: usize) -> u64 {
    choose(x as u64 - 1, j as u64 - 1) * choose((x - j - 1) as u64, (m - j) as u64)
}

/// These sizes at the points m + 1 to m + C.
const fn weights<const M: usize, const C: usize>() -> [[u64; M]; C] {
    let (mut out, mut i) = ([[0; M]; C], 0);
    while i < M * C {
        out[i / M][i % M] = weight(M, i % M + 1, M + 1 + i / M);
        i += 1;
    }
    out
}

const FROM_ROW: [[u64; WIDTH]; COLUMNS] = weights();
const FROM_OPENED: [[u64; OPENED]; COLUMNS - OPENED] = weights();

/// The sizes of the weights of the first 23 columns in the sum over the points 1 to 12, which mirror 24 to 35. All lie
/// below 2^49, and the sign of entry j is (-1)^j.
const TOTAL: [u64; OPENED] = {
    let (mut out, mut i) = ([0; OPENED], 0);
    while i < OPENED * WIDTH {
        out[i / WIDTH] += weight(OPENED, OPENED - i / WIDTH, OPENED + 1 + i % WIDTH);
        i += 1;
    }
    out
};

/// The values with the signs of their weights: the last one keeps its sign, and the others alternate.
fn signed<const M: usize>(values: &[Zq]) -> Secret<[Zq; M]> {
    let mut out = Secret::new([Zq::ZERO; M]);
    for j in 0..values.len() {
        out[j] = if (M - 1 - j) & 1 == 0 { values[j] } else { -values[j] };
    }
    out
}

fn weighed<const M: usize>(signed: &[Zq; M], sizes: &[u64; M]) -> Zq {
    let mut s = Sum::ZERO;
    for j in 0..M {
        s.add_small(&signed[j], sizes[j]);
    }
    s.reduce()
}

impl Table {
    /// A table of zeros.
    pub fn zero(rows: usize) -> Table {
        Table { rows, data: Secret::new(vec![Zq::ZERO; COLUMNS * rows]) }
    }

    /// Erases one row or place.
    pub fn erase(&mut self, r: usize) {
        for c in 0..COLUMNS {
            self.data[c * self.rows + r] = Zq::ZERO;
        }
    }

    /// The values of one row or place at all columns.
    pub fn row(&self, r: usize) -> Columns {
        let mut out = [Zq::ZERO; COLUMNS];
        for c in 0..COLUMNS {
            out[c] = self.data[c * self.rows + r];
        }
        out
    }
}

/// The rows that hold these values, twelve each, with zero at spare places.
pub fn encode(values: &[Zq]) -> Table {
    let mut out = Table::zero(values.len().div_ceil(WIDTH));
    for r in 0..out.rows {
        let end = if r + 1 == out.rows { values.len() } else { WIDTH * (r + 1) };
        let row = signed::<WIDTH>(&values[WIDTH * r..end]);
        for c in 0..COLUMNS {
            out.data[c * out.rows + r] = weighed(&row, &FROM_ROW[c]);
        }
    }
    out
}

/// For each column, the sum over the rows of weights of the weight times the value, which starts at row first of
/// values.
pub fn dot(weights: &Table, values: &Table, first: usize) -> Columns {
    let (mut out, rows) = ([Zq::ZERO; COLUMNS], weights.rows);
    for c in 0..COLUMNS {
        let at = c * values.rows + first;
        out[c] = crate::zq::dot(&weights.data[c * rows..(c + 1) * rows], &values.data[at..at + rows]);
    }
    out
}

/// Public weights at all columns, in groups of four rows: column c holds its groups from c groups on.
pub struct Grouped {
    rows: usize,
    groups: usize,
    data: Vec<Four>,
}

/// The rows of encode for public values, in groups.
pub fn encode_grouped(values: &[Zq]) -> Grouped {
    let rows = values.len().div_ceil(WIDTH);
    let (groups, mut four) = (rows.div_ceil(LANES), [Four::ZERO; WIDTH]);
    let (mut turned, mut data) = (values.to_vec(), vec![Four::ZERO; COLUMNS * groups]);
    for i in 0..turned.len().div_ceil(2) {
        turned[2 * i] = -turned[2 * i];
    }
    for g in 0..groups {
        for j in 0..WIDTH {
            four[j] = Four::gather(&turned, LANES * WIDTH * g + j, WIDTH);
        }
        for c in 0..COLUMNS {
            let mut sums = Sums::ZERO;
            for j in 0..WIDTH {
                sums.add_small(&four[j], FROM_ROW[c][j]);
            }
            data[c * groups + g] = sums.reduce();
        }
    }
    Grouped { rows, groups, data }
}

/// The sums of dot from row 0 on, for lists of weights on one count of rows.
pub fn dots(weights: &[Grouped], values: &Table) -> Vec<Columns> {
    let (rows, groups) = (weights[0].rows, weights[0].groups);
    let (mut out, mut column) =
        (vec![[Zq::ZERO; COLUMNS]; weights.len()], Secret::new(vec![Four::ZERO; groups]));
    for c in 0..COLUMNS {
        four::group(&values.data[c * values.rows..c * values.rows + rows], &mut column);
        for l in 0..weights.len() {
            out[l][c] = four::dot(&weights[l].data[c * groups..(c + 1) * groups], &column);
        }
    }
    out
}

/// The polynomial of degree 22 at most with these 23 values at the first columns.
pub fn extend(first: &[Zq]) -> Columns {
    let (mut out, turned) = ([Zq::ZERO; COLUMNS], signed::<OPENED>(&first[..OPENED]));
    out[..OPENED].copy_from_slice(&first[..OPENED]);
    for c in OPENED..COLUMNS {
        out[c] = weighed(&turned, &FROM_OPENED[c - OPENED]);
    }
    out
}

/// The same of degree 11 at most, from 12 values at the first columns.
pub fn extend_row(first: &[Zq]) -> Columns {
    let (mut out, turned) = ([Zq::ZERO; COLUMNS], signed::<WIDTH>(&first[..WIDTH]));
    out[..WIDTH].copy_from_slice(&first[..WIDTH]);
    for c in WIDTH..COLUMNS {
        out[c] = weighed(&turned, &FROM_ROW[c - WIDTH]);
    }
    out
}

/// The sum of such a polynomial over the points 1 to 12, from its first 23 values.
pub fn total(first: &[Zq]) -> Zq {
    weighed(&signed::<OPENED>(&first[..OPENED]), &TOTAL)
}

/// The polynomial of degree 22 at most with these 22 values at the first columns and this sum.
pub fn complete(first: &[Zq], total: Zq) -> Columns {
    let mut values = Secret::new([Zq::ZERO; OPENED]);
    values[..FREE].copy_from_slice(&first[..FREE]);
    values[FREE] = (total - self::total(&values[..])) * Zq::from_u64(TOTAL[FREE]).inverse();
    extend(&values[..])
}

const _: () = assert!(FREE + GAPS == COLUMNS && TOTAL[OPENED / 2] >> 49 == 0);
