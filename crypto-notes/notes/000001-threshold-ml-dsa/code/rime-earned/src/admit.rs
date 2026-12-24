//! Admission: the public test that the far tail of the shift, on average over keys, lies under the row's bound. Each
//! rounding lowers the product that is compared.
use crate::cholesky::factor;
use crate::params::Places;
use crate::params::Row;
use crate::spectrum::ROOTS;
use crate::spectrum::Tables;

/// The constants of a row.
pub(crate) struct Admit {
    al1: i64,
    al2: i64,
    be1: i64,
    be_w: i64,
    be_a: i64,
    be_d: i64,
    fm: u64,
    fe: i64,
    /// The polynomials of the first part, and the scored rows.
    l1: usize,
    scored: usize,
}

/// A product v 2^x, with 2^62 <= v < 2^63.
#[derive(Clone, Copy)]
pub(crate) struct Product {
    pub v: u64,
    pub x: i64,
}
const UNIT: Product = Product { v: 1 << 62, x: -62 };
/// Times, for y above 0.
fn times(p: Product, y: u64) -> Product {
    let whole = u128::from(p.v) * u128::from(y);
    let shift = 65 - whole.leading_zeros();
    Product { v: (whole >> shift) as u64, x: p.x + i64::from(shift) }
}
fn times_all(mut p: Product, y: &[u64]) -> Product {
    for t in 0..y.len() {
        p = times(p, y[t]);
    }
    p
}
/// Whether v 2^x >= fm 2^y, for fm from 1 on and below 2^63.
fn reaches(v: u64, x: i64, fm: u64, y: i64) -> bool {
    let lift = fm.leading_zeros() - 1;
    let other = y - i64::from(lift);
    x > other || (x == other && v >= fm << lift)
}

/// ceil(chi b R / 2^19).
fn slope(chi: u64, b: u64, x: u64) -> i64 {
    let be = (u128::from(chi) * u128::from(b * x)).div_ceil(1 << 19);
    assert!(be < 1 << 40);
    be as i64
}
/// al - be S[t] at each root, or zero where it is not positive.
fn factors(al: i64, be: i64, spec: &[u32; ROOTS]) -> [u64; ROOTS] {
    let mut out = [0; ROOTS];
    for t in 0..ROOTS {
        out[t] = (al - be * i64::from(spec[t])).max(0) as u64;
    }
    out
}
fn positive(y: &[u64; ROOTS]) -> bool {
    let mut all = true;
    for t in 0..ROOTS {
        all &= y[t] > 0;
    }
    all
}
/// The values g[t], if they sum to less than 2^31.
fn gains(be: i64, spec: &[u32; ROOTS], y0: &[u64; ROOTS]) -> Option<[i32; ROOTS]> {
    let (mut g, mut sum) = ([0; ROOTS], 0u128);
    for t in 0..ROOTS {
        let x = ((be as u128 * u128::from(spec[t])) << 24).div_ceil(u128::from(y0[t]));
        sum += x;
        g[t] = x as i32;
    }
    if sum < 1 << 31 { Some(g) } else { None }
}
/// kr[j] for j below 256, where kr[256 - j] = -kr[j] by the symmetry of the table.
fn kernel(tables: &Tables, g: &[i32; ROOTS]) -> [i64; 256] {
    let mut kr = [0; 256];
    for j in 0..ROOTS {
        let (row, mut sum) = (&tables.kernel[j], 0i64);
        for t in 0..ROOTS {
            sum = sum.wrapping_add(i64::from(g[t]).wrapping_mul(i64::from(row[t])));
        }
        kr[j] = 32 * sum;
    }
    for j in 1..ROOTS {
        kr[256 - j] = -kr[j];
    }
    kr
}
/// The matrix of one row on its increasing places, on and below the diagonal.
fn matrix(kr: &[i64; 256], at: &[u8]) -> Vec<i64> {
    let m = at.len();
    let mut a = vec![0; m * m];
    for i in 0..m {
        for j in 0..i + 1 {
            a[m * i + j] -= kr[usize::from(at[i] - at[j])];
        }
        a[m * i + i] += (1 << 60) - ((m as i64) << 36);
    }
    a
}
/// The product times the diagonals of the scored rows, if each factor returns.
fn rows(mut p: Product, kr: &[i64; 256], places: &Places) -> Option<Product> {
    let (m, mut fine) = (places.m, true);
    for r in 0..places.at.len() / m {
        if fine {
            match factor(&matrix(kr, &places.at[m * r..m * (r + 1)]), m) {
                Some(diagonal) => p = times_all(p, &diagonal),
                None => fine = false,
            }
        }
    }
    if fine { Some(p) } else { None }
}

impl Admit {
    pub(crate) fn new(row: &Row) -> Self {
        Self {
            al1: (1 << 48) + ((row.a1 as i64) << 33),
            al2: (1 << 48) + ((row.a2 as i64) << 33),
            be1: slope(row.chi, row.b1, row.x1),
            be_w: slope(row.chi, row.bw, row.x2),
            be_a: slope(row.chi, row.ba, row.x2),
            be_d: slope(row.chi, row.bb - row.ba, row.x2),
            fm: row.fm,
            fe: i64::from(row.fe),
            l1: row.l1(),
            scored: row.scored(),
        }
    }
    /// The product of line 4 with all its exponents, unless a line refuses.
    pub(crate) fn product(&self, tables: &Tables, spec: &[u32; ROOTS], places: &Places) -> Option<Product> {
        let (y1, y0) = (factors(self.al1, self.be1, spec), factors(self.al2, self.be_a, spec));
        let yw = factors(self.al2, self.be_w, spec);
        if !positive(&y1) || !positive(&y0) || !positive(&yw) {
            return None;
        }
        let kr = kernel(tables, &gains(self.be_d, spec, &y0)?);
        let (p1, p0, pw) = (times_all(UNIT, &y1), times_all(UNIT, &y0), times_all(UNIT, &yw));
        let both = times_all(times_all(UNIT, &vec![p1.v; self.l1]), &vec![p0.v; self.scored]);
        let r = rows(times(both, pw.v), &kr, places)?;
        Some(Product { v: r.v, x: r.x + self.l1 as i64 * p1.x + self.scored as i64 * p0.x + pw.x })
    }
    /// Admit, for the spectrum of a fit challenge less its fixed coefficient.
    pub(crate) fn admits(&self, tables: &Tables, spec: &[u32; ROOTS], places: &Places) -> bool {
        let unit = 48 * 128 * (self.l1 + self.scored + 1) + 30 * places.at.len();
        match self.product(tables, spec, places) {
            Some(r) => reaches(r.v, r.x, self.fm, unit as i64 - self.fe),
            None => false,
        }
    }
}

#[cfg(feature = "trial-rows")]
pub mod units;
