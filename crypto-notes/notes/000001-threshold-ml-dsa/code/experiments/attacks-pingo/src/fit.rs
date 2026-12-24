//! Least squares, in floating point: at each root of X^256 + 1, and on a dense matrix.
use std::f64::consts::PI;
use std::ops::{Add, AddAssign, Div, Mul, Sub};
use std::sync::OnceLock;

/// A complex number.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct C(pub f64, pub f64);

impl C {
    /// The conjugate.
    pub fn conj(self) -> C {
        C(self.0, -self.1)
    }

    /// The squared size.
    pub fn norm2(self) -> f64 {
        self.0 * self.0 + self.1 * self.1
    }

    /// The product with a real number.
    pub fn times(self, x: f64) -> C {
        C(self.0 * x, self.1 * x)
    }
}

impl Add for C {
    type Output = C;
    fn add(self, y: C) -> C {
        C(self.0 + y.0, self.1 + y.1)
    }
}

impl AddAssign for C {
    fn add_assign(&mut self, y: C) {
        *self = *self + y;
    }
}

impl Sub for C {
    type Output = C;
    fn sub(self, y: C) -> C {
        C(self.0 - y.0, self.1 - y.1)
    }
}

impl Mul for C {
    type Output = C;
    fn mul(self, y: C) -> C {
        C(self.0 * y.0 - self.1 * y.1, self.0 * y.1 + self.1 * y.0)
    }
}

impl Div for C {
    type Output = C;
    fn div(self, y: C) -> C {
        (self * y.conj()).times(1.0 / y.norm2())
    }
}

/// The values of a real polynomial at 128 of the roots. Those at the other roots are their conjugates.
pub type Roots = [C; 128];

/// exp(i pi j / 256) for j below 512.
fn turn(j: usize) -> C {
    static TABLE: OnceLock<Vec<C>> = OnceLock::new();
    let at = |j| C((PI * j as f64 / 256.0).cos(), (PI * j as f64 / 256.0).sin());
    TABLE.get_or_init(|| (0..512).map(at).collect())[j % 512]
}

/// Puts the sum over t of x_t exp(2 pi i k t / 128) at place k, or with the other sign.
fn transform(x: &mut Roots, back: bool) {
    for i in 0..128usize {
        let j = i.reverse_bits() >> (usize::BITS - 7);
        if i < j {
            x.swap(i, j);
        }
    }
    for level in 0..7 {
        let half = 1 << level;
        for start in (0..128).step_by(2 * half) {
            for j in 0..half {
                let w = turn(j * (256 >> level));
                let y = x[start + j + half] * if back { w.conj() } else { w };
                (x[start + j], x[start + j + half]) = (x[start + j] + y, x[start + j] - y);
            }
        }
    }
}

/// The values at the roots exp(i pi (4k + 1) / 256), where X^128 = i.
pub fn roots(p: &[f64; 256]) -> Roots {
    let mut x = std::array::from_fn(|t| C(p[t], p[t + 128]) * turn(t));
    transform(&mut x, false);
    x
}

/// The same for integer coefficients.
pub fn roots_of<T: Copy + Into<i64>>(p: &[T; 256]) -> Roots {
    roots(&p.map(|x| x.into() as f64))
}

/// The polynomial with these values.
pub fn back(v: &Roots) -> [f64; 256] {
    let mut x = *v;
    transform(&mut x, true);
    let y: Roots = std::array::from_fn(|t| (x[t] * turn(t).conj()).times(1.0 / 128.0));
    std::array::from_fn(|t| if t < 128 { y[t].0 } else { y[t - 128].1 })
}

/// Least squares for x in y = h x + noise, at each root alone.
#[derive(Clone)]
pub struct Slope {
    cross: Roots,
    size: [f64; 128],
}

impl Default for Slope {
    fn default() -> Slope {
        Slope { cross: [C::default(); 128], size: [0.0; 128] }
    }
}

impl Slope {
    /// Takes one pair.
    pub fn add(&mut self, h: &Roots, y: &Roots) {
        for k in 0..128 {
            self.cross[k] += h[k].conj() * y[k];
            self.size[k] += h[k].norm2();
        }
    }

    /// Takes all pairs of another one.
    pub fn join(&mut self, other: &Slope) {
        for k in 0..128 {
            self.cross[k] += other.cross[k];
            self.size[k] += other.size[k];
        }
    }

    /// The estimate at each root.
    pub fn value(&self) -> Roots {
        std::array::from_fn(|k| self.cross[k].times(1.0 / self.size[k]))
    }
}

/// The x that makes the rows times x closest to y, by the normal equations, or None if the rows do not fix it.
pub fn least_squares(rows: &[Vec<f64>], y: &[f64]) -> Option<Vec<f64>> {
    let n = rows.first()?.len();
    let (mut m, mut x) = (vec![vec![0.0; n]; n], vec![0.0; n]);
    for (row, value) in rows.iter().zip(y) {
        for i in 0..n {
            x[i] += row[i] * value;
            for j in 0..=i {
                m[i][j] += row[i] * row[j];
            }
        }
    }
    for i in 0..n {
        let whole = m[i][i];
        for j in 0..=i {
            let left = m[i][j] - (0..j).map(|k| m[i][k] * m[j][k]).sum::<f64>();
            if i == j && left <= 1e-10 * whole {
                return None;
            }
            m[i][j] = if i == j { left.sqrt() } else { left / m[j][j] };
        }
    }
    for i in 0..n {
        x[i] = (x[i] - (0..i).map(|k| m[i][k] * x[k]).sum::<f64>()) / m[i][i];
    }
    for i in (0..n).rev() {
        x[i] = (x[i] - (i + 1..n).map(|k| m[k][i] * x[k]).sum::<f64>()) / m[i][i];
    }
    Some(x)
}

/// The root of the mean square.
pub fn rms(x: impl IntoIterator<Item = f64>) -> f64 {
    let (sum, count) = x.into_iter().fold((0.0, 0.0), |(s, n), v| (s + v * v, n + 1.0));
    (sum / count).sqrt()
}

/// The cosine of the angle between two vectors.
pub fn cosine(x: &[f64], y: &[f64]) -> f64 {
    let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(u, v)| u * v).sum::<f64>();
    dot(x, y) / (dot(x, x) * dot(y, y)).sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(seed: u64) -> [f64; 256] {
        harness::seed::fixed::<256>("fit", seed).map(|b| f64::from(b) - 128.0)
    }

    #[test]
    fn values_at_roots_multiply_as_the_ring_does() {
        let (a, b) = (sample(0), sample(1));
        let mut product = [0.0; 256];
        for i in 0..256 {
            for j in 0..256 {
                product[(i + j) % 256] += a[i] * b[j] * if i + j < 256 { 1.0 } else { -1.0 };
            }
        }
        let (x, y) = (roots(&a), roots(&b));
        let found = back(&std::array::from_fn(|k| x[k] * y[k]));
        assert!(rms((0..256).map(|i| found[i] - product[i])) < 1e-6);
        let mut slope = Slope::default();
        slope.add(&x, &roots(&product));
        assert!(rms((0..256).map(|i| back(&slope.value())[i] - b[i])) < 1e-6);
    }

    #[test]
    fn least_squares_solves_and_refuses() {
        let rows: Vec<Vec<f64>> = (0..40).map(|i| sample(i)[..20].to_vec()).collect();
        let x = &sample(99)[..20];
        let y: Vec<f64> = rows.iter().map(|r| r.iter().zip(x).map(|(a, b)| a * b).sum()).collect();
        let found = least_squares(&rows, &y).unwrap();
        assert!(rms((0..20).map(|i| found[i] - x[i])) < 1e-8);
        assert!(least_squares(&rows[..19], &y[..19]).is_none());
    }
}
