//! The code of the shared tools, section 4: an additive Reed-Solomon code on the Cantor basis.
use crate::field::{Cm, E2, Field, K};

/// Enc(a)(x) = sum_j a_j prod_(bit i of j set) cm(x >> i): row x of the encoding of a table of 2^n elements.
pub fn enc<F: Field>(a: &[F], x: u64, cm: &Cm) -> F {
    let n = a.len().trailing_zeros() as usize;
    let mut basis = Vec::with_capacity(n);
    for i in 0..n {
        basis.push(F::of(cm.at(x >> i)));
    }
    let mut s = F::ZERO;
    for j in 0..a.len() {
        let mut w = F::ONE;
        for i in 0..n {
            if (j >> i) & 1 == 1 {
                w *= basis[i];
            }
        }
        s += a[j] * w;
    }
    s
}

/// s_0(z), ..., s_n(z), where s_0(Z) = Z and s_(i+1) = s_i^2 + s_i.
pub fn subspace(z: E2, n: usize) -> Vec<E2> {
    let mut s = vec![z];
    for i in 0..n {
        s.push(s[i] * s[i] + s[i]);
    }
    s
}

/// Over(f_0, ..., f_n) = f_n sum_(j < |o|) o_j prod_(bit b of j set) f_b: the coefficients above the table.
pub fn over(o: &[E2], f: &[E2]) -> E2 {
    let n = f.len() - 1;
    let mut s = E2::ZERO;
    for j in 0..o.len() {
        let mut w = E2::ONE;
        for b in 0..n {
            if (j >> b) & 1 == 1 {
                w *= f[b];
            }
        }
        s += o[j] * w;
    }
    f[n] * s
}

/// cm(x), cm(x >> 1), ..., cm(x >> n), as elements of E2.
pub fn row_basis(x: u64, n: usize, cm: &Cm) -> Vec<E2> {
    let mut v = Vec::with_capacity(n + 1);
    for i in 0..=n {
        v.push(E2::of(cm.at(x >> i)));
    }
    v
}

/// The weight of row x on a table at a point p: prod_(i < |p|) (1 + p_i + p_i cm(x >> i)).
pub fn row_weight<F: Field>(p: &[F], x: u64, cm: &Cm) -> F {
    let mut w = F::ONE;
    for i in 0..p.len() {
        w *= F::ONE + p[i] + p[i] * F::of(cm.at(x >> i));
    }
    w
}

/// K as an element of any field, for rows whose words lie in K.
pub fn lift<F: Field>(w: u64) -> F {
    F::of(K(w))
}
