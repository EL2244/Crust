//! Lattices with entries of 132 bits, reduced in stages: LLL in double precision on a triangular factor, and exact rows.
use moulin_mpc::ring::I192;

pub fn real(x: I192) -> f64 {
    let y = if x.sign() == 0 { x } else { x.negate() };
    let size = y.0[0] as f64 + y.0[1] as f64 * 2f64.powi(64) + y.0[2] as f64 * 2f64.powi(128);
    if x.sign() == 0 { size } else { -size }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn take(a: &mut [f64], times: f64, b: &[f64]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x -= times * y);
}

/// Orthonormal rows q and the triangular l with rows = l q.
fn factor(rows: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let (mut q, mut l): (Vec<Vec<f64>>, _) = (Vec::new(), vec![vec![0.0; rows.len()]; rows.len()]);
    for (k, row) in rows.iter().enumerate() {
        let mut x = row.clone();
        for _ in 0..2 {
            for j in 0..k {
                let part = dot(&x, &q[j]);
                take(&mut x, part, &q[j]);
                l[k][j] += part;
            }
        }
        l[k][k] = dot(&x, &x).sqrt();
        q.push(x.iter().map(|v| v / l[k][k]).collect());
    }
    (q, l)
}

/// Exchanges rows k - 1 and k, and turns two columns so that l stays triangular.
fn exchange(l: &mut [Vec<f64>], u: &mut [Vec<f64>], k: usize) {
    l.swap(k - 1, k);
    u.swap(k - 1, k);
    let (a, b) = (l[k - 1][k - 1], l[k - 1][k]);
    let (c, s) = (a / (a * a + b * b).sqrt(), b / (a * a + b * b).sqrt());
    for row in l[k - 1..].iter_mut() {
        (row[k - 1], row[k]) = (c * row[k - 1] + s * row[k], c * row[k] - s * row[k - 1]);
    }
}

/// LLL with the factor 0.99, where a row may go back by up to depth places at once. It gives the row operations.
fn lll(mut l: Vec<Vec<f64>>, depth: usize) -> Vec<Vec<f64>> {
    let n = l.len();
    let mut u = Vec::from_iter((0..n).map(|i| Vec::from_iter((0..n).map(|j| (i == j) as u8 as f64))));
    let (mut k, mut steps) = (1, 0u64);
    while k < n {
        steps += 1;
        assert!(steps < 1 << 28, "the reduction ends");
        let ((above, rest), (first, later)) = (l.split_at_mut(k), u.split_at_mut(k));
        for j in (0..k).rev() {
            let times = (rest[0][j] / above[j][j]).round();
            if times != 0.0 {
                take(&mut rest[0][..=j], times, &above[j][..=j]);
                take(&mut later[0], times, &first[j]);
            }
        }
        let (mut left, mut to) = (l[k][k] * l[k][k], k);
        for i in (k.saturating_sub(depth)..k).rev() {
            left += l[k][i] * l[k][i];
            to = if left < 0.99 * l[i][i] * l[i][i] { i } else { to };
        }
        (to + 1..=k).rev().for_each(|i| exchange(&mut l, &mut u, i));
        k = if to < k { to.max(1) } else { k + 1 };
    }
    u
}

/// A reduced basis.
pub struct Lattice {
    pub rows: Vec<Vec<I192>>,
    q: Vec<Vec<f64>>,
    l: Vec<Vec<f64>>,
}

impl Lattice {
    /// weight(bits, column) scales a column while so many bits are still to go. The last stage has the given depth.
    pub fn reduced(mut rows: Vec<Vec<I192>>, weight: impl Fn(i32, usize) -> f64, depth: usize) -> Lattice {
        let scaled = |rows: &[Vec<I192>], bits| {
            let row =
                |r: &Vec<I192>| Vec::from_iter(r.iter().enumerate().map(|(c, &x)| real(x) * weight(bits, c)));
            factor(&Vec::from_iter(rows.iter().map(row)))
        };
        for (bits, depth) in (0..=16).rev().map(|s| (8 * s, 1)).chain([(0, depth), (0, 1)]) {
            let u = lll(scaled(&rows, bits).1, depth);
            let mixed = |by: &Vec<f64>| {
                let mut out = vec![I192::ZERO; rows[0].len()];
                for (row, &times) in rows.iter().zip(by).filter(|x| *x.1 != 0.0) {
                    out.iter_mut().zip(row).for_each(|(x, y)| *x = x.add(y.mul_i64(times as i64)));
                }
                out
            };
            rows = u.iter().map(mixed).collect();
        }
        let (q, l) = scaled(&rows, 0);
        Lattice { rows, q, l }
    }

    /// The multiples of the rows that nearest planes take off a point.
    pub fn nearest(&self, point: &[f64]) -> Vec<f64> {
        let mut y = Vec::from_iter(self.q.iter().map(|row| dot(row, point)));
        let mut times = vec![0.0; y.len()];
        for i in (0..y.len()).rev() {
            times[i] = (y[i] / self.l[i][i]).round();
            take(&mut y[..=i], times[i], &self.l[i][..=i]);
        }
        times
    }

    /// An exact point less its nearest lattice point. The first passes take multiples at a coarse scale.
    pub fn rest(&self, mut point: Vec<I192>) -> Vec<I192> {
        for _ in 0..64 {
            let times = self.nearest(&Vec::from_iter(point.iter().map(|&x| real(x))));
            let top = times.iter().fold(0.0, |m: f64, x| m.max(x.abs()));
            if top == 0.0 {
                break;
            }
            let shift = (top.log2().ceil() as i32 - 40).max(0);
            for (row, x) in self.rows.iter().zip(times) {
                let by = (x / 2f64.powi(shift)).round() as i64;
                point.iter_mut().zip(row).for_each(|(p, r)| *p = p.sub(r.mul_i64(by).shl(shift as u32)));
            }
        }
        point
    }
}
