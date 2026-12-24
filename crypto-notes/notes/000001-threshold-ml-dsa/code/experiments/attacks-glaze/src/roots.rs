//! Values at the complex roots of X^256 + 1, in floating point, for the adversary's own sums.
use std::f64::consts::PI;
use std::ops::{Add, Div, Mul, Sub};

/// A complex number.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct C(pub f64, pub f64);

impl C {
    /// The conjugate.
    pub fn conj(self) -> C {
        C(self.0, -self.1)
    }

    /// The squared modulus.
    pub fn norm2(self) -> f64 {
        self.0 * self.0 + self.1 * self.1
    }

    /// The product with a real number.
    pub fn scale(self, x: f64) -> C {
        C(self.0 * x, self.1 * x)
    }
}

impl Add for C {
    type Output = C;
    fn add(self, o: C) -> C {
        C(self.0 + o.0, self.1 + o.1)
    }
}

impl Sub for C {
    type Output = C;
    fn sub(self, o: C) -> C {
        C(self.0 - o.0, self.1 - o.1)
    }
}

impl Mul for C {
    type Output = C;
    fn mul(self, o: C) -> C {
        C(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0)
    }
}

impl Div for C {
    type Output = C;
    fn div(self, o: C) -> C {
        (self * o.conj()).scale(1.0 / o.norm2())
    }
}

fn transform(a: &mut [C; 256], sign: f64) {
    for i in 0..256usize {
        let j = (i as u8).reverse_bits() as usize;
        if i < j {
            a.swap(i, j);
        }
    }
    let mut len = 2;
    while len <= 256 {
        for j in 0..len / 2 {
            let angle = sign * 2.0 * PI * j as f64 / len as f64;
            let w = C(angle.cos(), angle.sin());
            for start in (0..256).step_by(len) {
                let (u, v) = (a[start + j], a[start + j + len / 2] * w);
                (a[start + j], a[start + j + len / 2]) = (u + v, u - v);
            }
        }
        len *= 2;
    }
}

fn twist(t: usize, sign: f64) -> C {
    let angle = sign * PI * t as f64 / 256.0;
    C(angle.cos(), angle.sin())
}

/// The values at the roots exp(i pi (2k + 1) / 256) for k below 128, one of each conjugate pair.
pub fn at_roots(x: &[f64; 256]) -> [C; 128] {
    let mut a: [C; 256] = std::array::from_fn(|t| twist(t, 1.0).scale(x[t]));
    transform(&mut a, 1.0);
    std::array::from_fn(|k| a[k])
}

/// The same for integers.
pub fn ints_at_roots(x: &[i64; 256]) -> [C; 128] {
    at_roots(&x.map(|v| v as f64))
}

/// The real polynomial with these values at the roots.
pub fn from_roots(v: &[C; 128]) -> [f64; 256] {
    let mut a: [C; 256] = std::array::from_fn(|k| if k < 128 { v[k] } else { v[255 - k].conj() });
    transform(&mut a, -1.0);
    std::array::from_fn(|t| (a[t] * twist(t, -1.0)).0 / 256.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn products_at_roots_are_products_in_the_ring() {
        let a: [i64; 256] = std::array::from_fn(|i| (i as i64 * 37 % 19) - 9);
        let b: [i64; 256] = std::array::from_fn(|i| (i as i64 * 11 % 7) - 3);
        let (x, y) = (ints_at_roots(&a), ints_at_roots(&b));
        let z = from_roots(&std::array::from_fn(|k| x[k] * y[k]));
        let exact = glaze::ring::mul_ints(&a, &b);
        assert!((0..256).all(|i| (z[i] - exact[i] as f64).abs() < 1e-6));
    }
}
