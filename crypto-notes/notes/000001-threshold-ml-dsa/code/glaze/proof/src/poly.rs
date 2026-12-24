//! Polynomials over F_P in coefficient form, lowest degree first: evaluation, number-theoretic transforms on
//! cosets of the subgroups of order 2^k, interpolation on small sets of points, and division by a monic polynomial.

use crate::field::{Fp, batch_inverse};

/// The value of a polynomial at x, by Horner's rule.
pub fn eval(c: &[Fp], x: Fp) -> Fp {
    let mut acc = Fp::ZERO;
    for j in 0..c.len() {
        acc = acc * x + c[c.len() - 1 - j];
    }
    acc
}

/// Replaces a by its transform: a[i] becomes the sum over j of a[j] w^(i j). The length is a power of two and w has
/// that order.
pub fn ntt(a: &mut [Fp], w: Fp) {
    let n = a.len();
    assert!(n & n.wrapping_sub(1) == 0);
    let mut j = 0usize;
    for i in 1..n {
        j = next_reversed(j, n);
        if i < j {
            a.swap(i, j);
        }
    }
    let mut len = 2;
    let mut twiddles = Vec::with_capacity(n / 2);
    while len <= n {
        set_powers(&mut twiddles, w.pow((n / len) as u64), len / 2);
        butterflies(a, &twiddles);
        len <<= 1;
    }
}

/// The number after j, where numbers below n count with their bits reversed.
fn next_reversed(mut j: usize, n: usize) -> usize {
    let mut bit = n >> 1;
    while j & bit != 0 {
        j ^= bit;
        bit >>= 1;
    }
    j | bit
}

/// Sets out to the first count powers of step.
fn set_powers(out: &mut Vec<Fp>, step: Fp, count: usize) {
    out.clear();
    let mut t = Fp::ONE;
    for _ in 0..count {
        out.push(t);
        t *= step;
    }
}

/// One stage of the transform, on blocks of twice the count of twiddles.
fn butterflies(a: &mut [Fp], twiddles: &[Fp]) {
    let half = twiddles.len();
    for block in 0..a.len() / (2 * half) {
        let start = 2 * half * block;
        for k in 0..half {
            let u = a[start + k];
            let v = a[start + k + half] * twiddles[k];
            a[start + k] = u + v;
            a[start + k + half] = u - v;
        }
    }
}

/// The inverse of ntt.
pub fn intt(a: &mut [Fp], w: Fp) {
    ntt(a, w.inverse());
    let scale = Fp::new(a.len() as u64).inverse();
    for i in 0..a.len() {
        a[i] *= scale;
    }
}

/// The values of c at shift w^i for i below n, where w has order n and c has at most n coefficients.
pub fn coset_evals(c: &[Fp], n: usize, shift: Fp) -> Vec<Fp> {
    let mut a = vec![Fp::ZERO; n];
    let mut s = Fp::ONE;
    for i in 0..c.len() {
        a[i] = c[i] * s;
        s *= shift;
    }
    ntt(&mut a, Fp::root_of_unity(n));
    a
}

/// The product of (X - p) over the points.
pub fn from_roots(points: &[Fp]) -> Vec<Fp> {
    let mut c = vec![Fp::ONE; 1];
    for k in 0..points.len() {
        c = times_root(&c, points[k]);
    }
    c
}

/// c times (X - p).
fn times_root(c: &[Fp], p: Fp) -> Vec<Fp> {
    let mut next = Vec::with_capacity(c.len() + 1);
    let mut below = Fp::ZERO;
    for i in 0..c.len() {
        next.push(below - c[i] * p);
        below = c[i];
    }
    next.push(below);
    next
}

/// The quotient of c, of n + 1 coefficients, by (X - p), by synthetic division.
fn over_root(c: &[Fp], p: Fp, n: usize) -> Vec<Fp> {
    let mut q = vec![Fp::ZERO; n];
    let mut carry = Fp::ZERO;
    for j in 0..n {
        let k = n - 1 - j;
        carry = c[k + 1] + carry * p;
        q[k] = carry;
    }
    q
}

/// Each entry of a times d.
pub fn scaled(a: &[Fp], d: Fp) -> Vec<Fp> {
    let mut out = Vec::with_capacity(a.len());
    for i in 0..a.len() {
        out.push(a[i] * d);
    }
    out
}

/// The sum of a[i] b[i] over the first n places.
pub fn dot(a: &[Fp], b: &[Fp], n: usize) -> Fp {
    let mut acc = Fp::ZERO;
    for i in 0..n {
        acc += a[i] * b[i];
    }
    acc
}

/// The quotient and remainder of a by a monic polynomial m.
pub fn div_rem(a: &[Fp], m: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
    let dm = m.len() - 1;
    if a.len() <= dm {
        return (Vec::new(), a.to_vec());
    }
    let mut r = a.to_vec();
    let mut q = vec![Fp::ZERO; a.len() - dm];
    for k in 0..q.len() {
        let i = q.len() - 1 - k;
        let lead = r[i + dm];
        q[i] = lead;
        for j in 0..dm + 1 {
            r[i + j] -= lead * m[j];
        }
    }
    r.truncate(dm);
    (q, r)
}

/// Lagrange interpolation on a fixed set of distinct points.
pub struct Interp {
    /// The points.
    pub points: Vec<Fp>,
    /// The basis polynomial of each point in coefficient form: 1 at its point, 0 at the others.
    basis: Vec<Vec<Fp>>,
    /// The product of (X - p) over the points.
    master: Vec<Fp>,
    /// For each point x_i, the inverse of the product of (x_i - x_j) over j other than i.
    denominator: Vec<Fp>,
}

impl Interp {
    /// Prepares interpolation on distinct points.
    pub fn new(points: Vec<Fp>) -> Interp {
        let n = points.len();
        let master = from_roots(&points);
        let mut basis = Vec::with_capacity(n);
        let mut denominator = Vec::with_capacity(n);
        for i in 0..n {
            let q = over_root(&master, points[i], n);
            denominator.push(eval(&q, points[i]));
            basis.push(q);
        }
        batch_inverse(&mut denominator);
        for i in 0..n {
            basis[i] = scaled(&basis[i], denominator[i]);
        }
        Interp { points, basis, master, denominator }
    }

    /// The polynomial of degree below the number of points with the given values.
    pub fn coeffs(&self, values: &[Fp]) -> Vec<Fp> {
        let n = self.points.len();
        let mut c = vec![Fp::ZERO; n];
        for i in 0..values.len() {
            let v = values[i];
            let b = &self.basis[i];
            for k in 0..n {
                c[k] += v * b[k];
            }
        }
        c
    }

    /// The values at x of the basis polynomials, for x outside the points.
    pub fn weights(&self, x: Fp) -> Vec<Fp> {
        let n = self.points.len();
        let mut diff = Vec::with_capacity(n);
        for i in 0..n {
            diff.push(x - self.points[i]);
        }
        batch_inverse(&mut diff);
        let m = eval(&self.master, x);
        let mut w = Vec::with_capacity(n);
        for i in 0..n {
            w.push(m * diff[i] * self.denominator[i]);
        }
        w
    }
}

/// The numbers 1, 2, ..., n as points, offset by start.
pub fn small_points(start: u64, n: usize) -> Vec<Fp> {
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        v.push(Fp::new(start + 1 + i as u64));
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::GENERATOR;

    #[test]
    fn transforms_agree_with_horner() {
        let c: Vec<Fp> = (0..11).map(|i| Fp::new(3 * i + 1)).collect();
        let g = Fp::new(GENERATOR);
        let e = coset_evals(&c, 16, g);
        let w = Fp::root_of_unity(16);
        for i in 0..16 {
            assert_eq!(e[i], eval(&c, g * w.pow(i as u64)));
        }
        let mut a = e.clone();
        intt(&mut a, w);
        let mut s = Fp::ONE;
        for i in 0..16 {
            let want = if i < c.len() { c[i] } else { Fp::ZERO };
            assert_eq!(a[i], want * s);
            s *= g;
        }
    }

    #[test]
    fn interpolation_and_division() {
        let ip = Interp::new(small_points(0, 7));
        let values: Vec<Fp> = (0..7).map(|i| Fp::new(i * i + 5)).collect();
        let c = ip.coeffs(&values);
        for i in 0..7 {
            assert_eq!(eval(&c, ip.points[i]), values[i]);
        }
        let x = Fp::new(1000);
        let w = ip.weights(x);
        let mut acc = Fp::ZERO;
        for i in 0..7 {
            acc += w[i] * values[i];
        }
        assert_eq!(acc, eval(&c, x));
        let v = from_roots(&ip.points);
        let mut prod = vec![Fp::ZERO; c.len() + v.len() - 1];
        for i in 0..c.len() {
            for j in 0..v.len() {
                prod[i + j] += c[i] * v[j];
            }
        }
        let (q, r) = div_rem(&prod, &v);
        assert_eq!(q, c);
        assert!(r.iter().all(|x| *x == Fp::ZERO));
    }
}
