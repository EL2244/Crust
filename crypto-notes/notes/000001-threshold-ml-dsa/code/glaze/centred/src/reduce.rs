//! Lattice reduction in floating point: Seysen's reduction of the whole basis, and LLL with one tour of BKZ on segments.
use crate::{Alone, DIM, Job, N, Workers};

/// Rows that BKZ reduces directly.
const LEAF: usize = 40;

/// A lower-triangular factor: row i is vector i in the orthonormal basis of Gram and Schmidt.
pub(crate) type Real = Vec<Vec<f64>>;

/// The factor of a basis, which only floating-point code reads.
pub(crate) struct Factor(pub(crate) Real);

/// Integer rows. Sums wrap; the results are small, so they are exact.
pub(crate) type Int = Vec<Vec<i64>>;

fn dot(a: &[f64], b: &[f64]) -> f64 {
    let ((a8, a), (b8, b), mut s) = (a.as_chunks::<8>(), b.as_chunks::<8>(), [0.0; 8]);
    for (x, y) in a8.iter().zip(b8) {
        (0..8).for_each(|k| s[k] += x[k] * y[k]);
    }
    s.iter().sum::<f64>() + a.iter().zip(b).map(|(x, y)| x * y).sum::<f64>()
}

pub(crate) fn add(y: &mut [f64], a: f64, x: &[f64]) {
    y.iter_mut().zip(x).for_each(|(y, x)| *y += a * x);
}

pub(crate) fn add_int(y: &mut [i64], a: i64, x: &[i64]) {
    y.iter_mut().zip(x).for_each(|(y, x)| *y = y.wrapping_add(a.wrapping_mul(*x)));
}

/// Runs f on each item, in one job for each worker.
pub(crate) fn each<T: Send>(items: &mut [T], workers: &dyn Workers, f: impl Fn(&mut T) + Sync) {
    let (size, f) = (items.len().div_ceil(workers.count().max(1)).max(1), &f);
    workers.run(
        items.chunks_mut(size).map(|part| Box::new(move || part.iter_mut().for_each(f)) as Job).collect(),
    );
}

/// Makes rows from..to triangular on columns from..to by reflections, which also act on the rows below.
fn triangle(l: &mut [Vec<f64>], from: usize, to: usize, workers: &dyn Workers) {
    let reflect = |row: &mut Vec<f64>, k: usize, v: &[f64]| {
        let f = dot(&row[k..to], v);
        add(&mut row[k..to], -f, v);
    };
    for start in (from..to).step_by(32) {
        let (panel, below) = l.split_at_mut(to.min(start + 32));
        let mut vs = vec![];
        for k in start..panel.len() {
            let mut v = panel[k][k..to].to_vec();
            v[0] += dot(&v, &v).sqrt().copysign(v[0]);
            let scale = (2.0 / dot(&v, &v)).sqrt();
            v.iter_mut().for_each(|x| *x *= scale);
            panel[k..].iter_mut().for_each(|row| reflect(row, k, &v));
            vs.push(v);
        }
        each(below, workers, |row| (start..).zip(&vs).for_each(|(k, v)| reflect(row, k, v)));
    }
}

/// Seysen's reduction of the rows of l, which start at column at; u follows.
fn seysen(l: &mut [Vec<f64>], u: &mut [Vec<i64>], at: usize, workers: &dyn Workers) {
    let h = l.len() / 2;
    if h == 0 {
        return;
    }
    let ((l1, l2), (u1, u2)) = (l.split_at_mut(h), u.split_at_mut(h));
    seysen(l1, u1, at, workers);
    seysen(l2, u2, at + h, workers);
    let mut rows: Vec<_> = l2.iter_mut().zip(u2).collect();
    each(&mut rows, if h < 64 { &Alone } else { workers }, |(l, u)| {
        let mut x = l[at..at + h].to_vec();
        for j in (0..h).rev() {
            let c = x[j] / l1[j][at + j];
            add(&mut x[..j], -c, &l1[j][at..]);
            if c.round() != 0.0 {
                add(&mut l[..=at + j], -c.round(), &l1[j]);
                add_int(u, -c.round() as i64, &u1[j]);
            }
        }
    });
}

/// LLL on rows from..to, from row k on.
fn lll(l: &mut Real, u: &mut Int, from: usize, mut k: usize, to: usize) {
    while k < to {
        for j in (from..k).rev() {
            let c = (l[k][j] / l[j][j]).round();
            if c != 0.0 {
                let ((l1, l2), (u1, u2)) = (l.split_at_mut(k), u.split_at_mut(k));
                add(&mut l2[0][..=j], -c, &l1[j]);
                add_int(&mut u2[0], -c as i64, &u1[j]);
            }
        }
        let swap = k > from && 0.99 * l[k - 1][k - 1].powi(2) > l[k][k].powi(2) + l[k][k - 1].powi(2);
        if swap {
            l.swap(k - 1, k);
            u.swap(k - 1, k);
            let r = l[k - 1][k - 1].hypot(l[k - 1][k]);
            let (c, s) = (l[k - 1][k - 1] / r, l[k - 1][k] / r);
            for row in &mut l[k - 1..] {
                (row[k - 1], row[k]) = (c * row[k - 1] + s * row[k], c * row[k] - s * row[k - 1]);
            }
        }
        k = if swap { k - 1 } else { k + 1 };
    }
}

/// The coefficients of the shortest vector of rows from..to on columns from.., if it is shorter than row from.
fn shortest(l: &Real, from: usize, to: usize) -> Option<Vec<i64>> {
    let (n, mut bound, mut best) = (to - from, 0.99 * l[from][from].powi(2), None);
    let (mut x, mut centre, mut step, mut part) =
        (vec![0i64; n], vec![0.0; n], vec![0i64; n], vec![0.0; n + 1]);
    let (mut k, mut top) = (0, 0);
    x[0] = 1;
    loop {
        let d = part[k + 1] + ((x[k] as f64 - centre[k]) * l[from + k][from + k]).powi(2);
        if d < bound && k > 0 {
            (part[k], k) = (d, k - 1);
            let s: f64 = (k + 1..=top).map(|j| x[j] as f64 * l[from + j][from + k]).sum();
            centre[k] = -s / l[from + k][from + k];
            (x[k], step[k]) = (centre[k].round() as i64, 0);
            continue;
        } else if d < bound {
            (bound, best) = (d, Some(x.clone()));
        }
        k += 1;
        if k == n {
            return best;
        }
        top = top.max(k);
        // The next value at level k: upwards at the top, and outwards from the centre below it.
        step[k] = -step[k] + (step[k] <= 0) as i64;
        let first = centre[k].round();
        x[k] = if k == top {
            x[k] + 1
        } else {
            first as i64 + if centre[k] >= first { step[k] } else { -step[k] }
        };
    }
}

/// One pass of BKZ with blocks of beta rows.
fn tour(l: &mut Real, u: &mut Int, beta: usize) {
    let n = l.len();
    lll(l, u, 0, 1, n);
    for k in 0..if beta > 2 { n - 1 } else { 0 } {
        let to = n.min(k + beta);
        lll(l, u, k, to - 1, to);
        let Some(x) = shortest(l, k, to) else {
            continue;
        };
        let Some(j) = x.iter().rposition(|c| c.abs() == 1) else {
            continue;
        };
        let (mut v, mut w) = (vec![0.0; n], vec![0; n]);
        for (i, &c) in x.iter().enumerate().filter(|c| *c.1 != 0) {
            add(&mut v, c as f64, &l[k + i]);
            add_int(&mut w, c, &u[k + i]);
        }
        (l[k + j], u[k + j]) = (v, w);
        l[k..=k + j].rotate_right(1);
        u[k..=k + j].rotate_right(1);
        triangle(l, k, to, &Alone);
        lll(l, u, k, k + 1, to);
    }
}

/// One pass: cuts l into segments (128 rows of the whole basis, 40 rows of a segment), shifted by half a segment in odd
/// passes, and reduces each on its own; u follows.
fn pass(l: &mut Real, u: &mut Int, beta: usize, odd: bool, workers: &dyn Workers) {
    let (n, size) = (l.len(), l.len().div_ceil(4).max(LEAF));
    seysen(l, u, 0, workers);
    let ends = (0..n).map(|k| k * size + odd as usize * size / 2).filter(|e| (1..n).contains(e));
    let cuts: Vec<usize> = [0].into_iter().chain(ends).chain([n]).collect();
    let mut parts: Vec<(usize, Real, Int)> = cuts
        .windows(2)
        .map(|w| (w[0], l[w[0]..w[1]].iter().map(|r| r[w[0]..w[1]].to_vec()).collect(), vec![]))
        .collect();
    each(&mut parts, workers, |(at, p, t)| {
        let m = p.len();
        *t = (0..m).map(|i| (0..m).map(|j| (i == j) as i64).collect()).collect();
        if m <= LEAF {
            tour(p, t, beta);
        } else {
            (0..INNER).for_each(|r| pass(p, t, beta, r % 2 == 1, &Alone));
            seysen(p, t, 0, &Alone);
        }
        // The new rows, from the old ones.
        let (mut nl, mut nu) = (vec![vec![0.0; n]; m], vec![vec![0; u[0].len()]; m]);
        for (i, j, &c) in (0..m).flat_map(|i| (0..m).map(move |j| (i, j))).map(|(i, j)| (i, j, &t[i][j])) {
            if c != 0 {
                add(&mut nl[i][..=*at + j], c as f64, &l[*at + j]);
                add_int(&mut nu[i], c, &u[*at + j]);
            }
        }
        (*p, *t) = (nl, nu);
    });
    (*l, *u) = parts.into_iter().flat_map(|p| p.1.into_iter().zip(p.2)).unzip();
    cuts.windows(2).for_each(|w| triangle(l, w[0], w[1], workers));
}

/// Passes that a segment runs before its result is carried up.
const INNER: usize = 8;

/// The triangular factor of a basis.
pub(crate) fn factor(b: &Int, workers: &dyn Workers) -> Real {
    let mut l: Real = b.iter().map(|r| r.iter().map(|&x| x as f64).collect()).collect();
    triangle(&mut l, 0, DIM, workers);
    l
}

/// The sum of (512 - i) log2 of the Gram-Schmidt lengths.
pub(crate) fn potential(l: &Real) -> f64 {
    (0..DIM).map(|i| l[i][i].abs().log2() * (DIM - i) as f64).sum()
}

/// Sweeps until the potential falls by slow or less in a sweep, and ends with Seysen's reduction.
pub(crate) fn reduce(b: &mut Int, beta: usize, slow: f64, workers: &dyn Workers) {
    let mut last = f64::MAX;
    loop {
        let mut l = factor(b, workers);
        let now = potential(&l);
        if last - now <= slow || now.is_nan() {
            return seysen(&mut l, b, 0, workers);
        }
        last = now;
        pass(&mut l, b, beta, false, workers);
        pass(&mut l, b, beta, true, workers);
        seysen(&mut l, b, 0, workers);
    }
}

/// Row i of (U | Y | I) mod 256.
fn widened(r: &[i64], i: usize, lam: i64) -> Vec<u8> {
    let mut out = vec![0; 2 * DIM];
    for c in 0..DIM {
        out[c] = (if c < N { r[c] } else { r[c] / lam }) as u8;
    }
    out[DIM + i] = 1;
    out
}

/// The first row from c on with an odd entry in column c, or the count of rows.
fn odd_row(m: &[Vec<u8>], c: usize) -> usize {
    let mut at = c;
    while at < m.len() && m[at][c] & 1 == 0 {
        at += 1;
    }
    at
}

/// The row over its odd entry in column c. An odd x is its own inverse mod 8, and each step doubles the bits.
fn scaled(row: &[u8], c: usize) -> Vec<u8> {
    let (x, mut out) = (row[c], row.to_vec());
    let half = x.wrapping_mul(2u8.wrapping_sub(x.wrapping_mul(x)));
    let inverse = half.wrapping_mul(2u8.wrapping_sub(x.wrapping_mul(half)));
    for i in 0..out.len() {
        out[i] = out[i].wrapping_mul(inverse);
    }
    out
}

/// Takes f times the pivot off the row.
fn clear(row: &mut [u8], f: u8, pivot: &[u8]) {
    for i in 0..row.len() {
        row[i] = row[i].wrapping_sub(f.wrapping_mul(pivot[i]));
    }
}

/// The table (I | (U | Y)^-1) mod 256, of 512 rows and 1,024 columns. The first 256 rows of its right half are D',
/// transposed, mod 16.
pub(crate) fn dual(b: &Int, lam: i64) -> Option<Vec<Vec<u8>>> {
    let mut m = Vec::with_capacity(DIM);
    for i in 0..DIM {
        m.push(widened(&b[i], i, lam));
    }
    let (mut c, mut at) = (0, odd_row(&m, 0));
    while at < DIM {
        m.swap(c, at);
        let pivot = scaled(&m[c], c);
        for r in 0..DIM {
            let f = m[r][c];
            clear(&mut m[r], f, &pivot);
        }
        m[c] = pivot;
        c += 1;
        at = odd_row(&m, c);
    }
    if c == DIM { Some(m) } else { None }
}
