//! One constraint of the linear program, and the two dense routines that the solvers share.
use crate::open::Challenge;
use crate::{N, TAU};

/// The constraint |u - <a, x>| <= bound, where <a, x> is one coefficient of c x.
#[derive(Clone, Copy)]
pub struct Row {
    /// The places of the nonzero entries of a.
    pub at: [u8; TAU],
    /// Their signs.
    pub sign: [i8; TAU],
    /// The coefficient of u.
    pub u: i32,
}

impl Row {
    /// Row j of the negacyclic matrix of c.
    pub fn new(c: &Challenge, j: usize, u: i32) -> Self {
        let mut row = Self { at: [0; TAU], sign: [0; TAU], u };
        for k in 0..TAU {
            let a = c.at[k] as usize;
            row.at[k] = ((N + j - a) % N) as u8;
            row.sign[k] = if j >= a { c.sign[k] } else { -c.sign[k] };
        }
        row
    }

    /// u - <a, x> at an integer point.
    pub fn residue(&self, x: &[i32; N]) -> i32 {
        let mut r = self.u;
        for k in 0..TAU {
            r -= self.sign[k] as i32 * x[self.at[k] as usize];
        }
        r
    }

    /// <a, x> at a real point.
    pub fn dot(&self, x: &[f64; N]) -> f64 {
        let mut r = 0.0;
        for k in 0..TAU {
            r += self.sign[k] as f64 * x[self.at[k] as usize];
        }
        r
    }

    /// The same row with a and u negated.
    pub fn negated(&self) -> Self {
        let mut row = *self;
        row.u = -row.u;
        for k in 0..TAU {
            row.sign[k] = -row.sign[k];
        }
        row
    }

    /// Adds weight a to v.
    pub(crate) fn add_to(&self, weight: f64, v: &mut [f64; N]) {
        for k in 0..TAU {
            v[self.at[k] as usize] += weight * self.sign[k] as f64;
        }
    }

    /// Adds weight a a^T to m.
    pub(crate) fn add_square_to(&self, weight: f64, m: &mut [[f64; N]]) {
        for k in 0..TAU {
            let w = weight * self.sign[k] as f64;
            let line = &mut m[self.at[k] as usize];
            for n in 0..TAU {
                line[self.at[n] as usize] += w * self.sign[n] as f64;
            }
        }
    }
}

/// Replaces the lower triangle of m by its Cholesky factor. It fails if m is not found positive definite.
pub(crate) fn cholesky(m: &mut [[f64; N]]) -> bool {
    for i in 0..N {
        for j in 0..=i {
            let mut s = m[i][j];
            for k in 0..j {
                s -= m[i][k] * m[j][k];
            }
            if j < i {
                m[i][j] = s / m[j][j];
            } else if s > 0.0 && s.is_finite() {
                m[i][i] = s.sqrt();
            } else {
                return false;
            }
        }
    }
    true
}

/// Solves l l^T x = v in place.
pub(crate) fn solve(l: &[[f64; N]], v: &mut [f64; N]) {
    for i in 0..N {
        for k in 0..i {
            v[i] -= l[i][k] * v[k];
        }
        v[i] /= l[i][i];
    }
    for i in (0..N).rev() {
        for k in i + 1..N {
            v[i] -= l[k][i] * v[k];
        }
        v[i] /= l[i][i];
    }
}

/// Minimizes the sum over rows of exp((r - bound)/s) + exp((-r - bound)/s), r = u - <a, x>, by damped Newton steps
/// from x. With one_sided the second term is left out. It says whether the steps came to rest.
pub(crate) fn newton(
    rows: &[Row],
    bound: f64,
    s: f64,
    one_sided: bool,
    tolerance: f64,
    x: &mut [f64; N],
) -> bool {
    let other = if one_sided { 0.0 } else { 1.0 };
    // The logarithm of the sum, taken about the largest exponent.
    let value = |x: &[f64; N]| {
        let r: Vec<f64> = rows.iter().map(|row| (row.u as f64 - row.dot(x)) / s).collect();
        let top = r.iter().fold(f64::MIN, |m, &r| m.max(if one_sided { r } else { r.abs() }));
        let sum: f64 = r.iter().map(|&r| (r - top).exp() + other * (-r - top).exp()).sum();
        (top - bound / s + sum.ln(), top, r)
    };
    let (mut now, mut top, mut r) = value(x);
    for _ in 0..80 {
        let mut step = [0.0; N];
        let mut hessian = vec![[0.0; N]; N];
        for (row, &r) in rows.iter().zip(&r) {
            let (up, down) = ((r - top).exp(), other * (-r - top).exp());
            if one_sided || up + down > 1e-9 {
                row.add_to(s * (up - down), &mut step);
                row.add_square_to(up + down, &mut hessian);
            }
        }
        for i in 0..N {
            hessian[i][i] *= 1.0 + 1e-12;
        }
        if !cholesky(&mut hessian) {
            return false;
        }
        solve(&hessian, &mut step);
        let size = step.iter().fold(0.0f64, |m, v| m.max(v.abs()));
        let mut length = 1.0;
        loop {
            let mut y = *x;
            for i in 0..N {
                y[i] += length * step[i];
            }
            let next = value(&y);
            if next.0 <= now + 1e-13 {
                (*x, (now, top, r)) = (y, next);
                break;
            }
            length /= 2.0;
            if length < 1e-6 {
                return false;
            }
        }
        if size < tolerance * s {
            return true;
        }
    }
    false
}
