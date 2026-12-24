//! Negacyclic transforms.
//! With n = 2^logn and psi^n = -1, output i is the value at psi^(2 brv(i) + 1), brv reversing logn bits.
use crate::zq::{csub, Tw, Zq};
use alloc::vec::Vec;

/// r[k] = psi^brv(k) for k < 2^logn.
pub fn roots(z: &Zq, logn: usize, psi: u64) -> Vec<u64> {
    let n = 1usize << logn;
    let mut r = alloc::vec![1u64; n];
    let mut m = 1;
    while m < n {
        let w = z.tw(z.pow(psi, (n / (2 * m)) as u64));
        roots_fill(z, &mut r, m, w);
        m *= 2;
    }
    r
}

fn roots_fill(z: &Zq, r: &mut Vec<u64>, m: usize, w: Tw) {
    let mut k = 0;
    while k < m {
        r[m + k] = z.mul_tw(w, r[k]);
        k += 1;
    }
}

fn prepare(z: &Zq, r: &[u64]) -> Vec<Tw> {
    let n = r.len();
    let mut t = alloc::vec![Tw { a: 0, b: 0 }; n];
    let mut i = 0;
    while i < n {
        t[i] = z.tw(r[i]);
        i += 1;
    }
    t
}

/// Tables for one transform size.
pub struct Ntt {
    pub logn: usize,
    pub f: Vec<Tw>,
    pub i: Vec<Tw>,
    pub ninv: Tw,
}

/// (x, y) <- (x + w y, x - w y); each output is at most its x input plus 2q.
#[inline(always)]
fn ct_block(z: &Zq, w: Tw, x: &mut [u64], y: &mut [u64]) {
    let n = x.len();
    let y = &mut y[..n];
    let mut j = 0;
    while j < n {
        let t = z.mul_lazy(w, y[j]);
        let u = x[j];
        x[j] = u + t;
        y[j] = u + 2 * z.q - t;
        j += 1;
    }
}

/// (x, y) <- (x + y, w (x - y)); off is a multiple of q that bounds the inputs.
#[inline(always)]
fn gs_block(z: &Zq, w: Tw, off: u64, x: &mut [u64], y: &mut [u64]) {
    let n = x.len();
    let y = &mut y[..n];
    let mut j = 0;
    while j < n {
        let u = x[j];
        let v = y[j];
        x[j] = u + v;
        y[j] = z.mul_lazy(w, u + off - v);
        j += 1;
    }
}

/// Butterflies on nb blocks of 2h entries; block b uses t[nb + b].
#[inline(always)]
fn ct_layer(z: &Zq, t: &[Tw], a: &mut [u64], nb: usize, h: usize) {
    let mut b = 0;
    while b < nb {
        let s = 2 * h * b;
        let (x, y) = a[s..s + 2 * h].split_at_mut(h);
        ct_block(z, t[nb + b], x, y);
        b += 1;
    }
}

#[inline(always)]
fn gs_layer(z: &Zq, t: &[Tw], off: u64, a: &mut [u64], nb: usize, h: usize) {
    let mut b = 0;
    while b < nb {
        let s = 2 * h * b;
        let (x, y) = a[s..s + 2 * h].split_at_mut(h);
        gs_block(z, t[nb + b], off, x, y);
        b += 1;
    }
}

/// Entries below 32q to entries below 2q.
#[inline(always)]
fn trim_all(z: &Zq, a: &mut [u64]) {
    let mut i = 0;
    while i < a.len() {
        a[i] = z.trim(a[i]);
        i += 1;
    }
}

/// Entries below 32q to entries below q.
#[inline(always)]
fn canon_all(z: &Zq, a: &mut [u64]) {
    let mut i = 0;
    while i < a.len() {
        a[i] = csub(z.q, z.trim(a[i]));
        i += 1;
    }
}

#[inline(always)]
fn scale_all(z: &Zq, w: Tw, a: &mut [u64]) {
    let mut i = 0;
    while i < a.len() {
        a[i] = z.mul_tw(w, a[i]);
        i += 1;
    }
}

impl Ntt {
    /// logn <= 15, psi^(2^logn) = -1, q prime.
    pub fn new(z: &Zq, logn: usize, psi: u64) -> Ntt {
        let f = prepare(z, &roots(z, logn, psi));
        let i = prepare(z, &roots(z, logn, z.inv(psi)));
        let ninv = z.tw(z.inv(1u64 << logn));
        Ntt { logn, f, i, ninv }
    }

    /// Coefficients to values. a holds w interleaved polynomials: entry j of lane l is a[j * w + l].
    pub fn fwd(&self, z: &Zq, a: &mut [u64]) {
        sylvanite_ct::avx2! { a =>
            let n = 1usize << self.logn;
            let mut h = a.len() / 2;
            let mut nb = 1;
            while nb < n {
                ct_layer(z, &self.f, a, nb, h);
                h /= 2;
                nb *= 2;
            }
            canon_all(z, a);
        }
    }

    /// Values to coefficients; the inverse of fwd.
    pub fn inv(&self, z: &Zq, a: &mut [u64]) {
        sylvanite_ct::avx2! { a =>
            let mut h = a.len() >> self.logn;
            let mut nb = (1usize << self.logn) / 2;
            let mut off = z.q;
            while nb > 0 {
                if off > 16 * z.q {
                    trim_all(z, a);
                    off = 2 * z.q;
                }
                gs_layer(z, &self.i, off, a, nb, h);
                off *= 2;
                h *= 2;
                nb /= 2;
            }
            scale_all(z, self.ninv, a);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval(z: &Zq, a: &[u64], x: u64) -> u64 {
        a.iter().rev().fold(0, |r, &c| z.add(z.mul(r, x), c))
    }

    fn psi(z: &Zq, logn: usize) -> u64 {
        (2..).map(|g| z.pow(g, (z.q - 1) >> (logn + 1))).find(|&p| z.pow(p, 1 << logn) == z.q - 1).unwrap()
    }

    #[test]
    fn transforms_evaluate() {
        for q in [1073479681u64, 35154307317761, 32712 << 32 | 1, 65485 << 32 | 1] {
            let z = Zq::new(q);
            assert_eq!(z.pow(3, q - 1), 1, "a prime");
            let val = |i: usize| if i % 7 == 0 { q - 1 } else { z.reduce((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)) };
            for (logn, w) in [(1, 1), (5, 3), (9, 1), (10, 4)] {
                let (n, p) = (1 << logn, psi(&z, logn));
                let (t, r) = (Ntt::new(&z, logn, p), roots(&z, logn, p));
                let a: Vec<u64> = (0..n * w).map(val).collect();
                let mut b = a.clone();
                t.fwd(&z, &mut b);
                for l in 0..w {
                    let c: Vec<u64> = (0..n).map(|j| a[j * w + l]).collect();
                    assert!((0..n).all(|i| b[i * w + l] == eval(&z, &c, if i % 2 == 0 { r[(n + i) / 2] } else { z.neg(r[(n + i) / 2]) })));
                }
                t.inv(&z, &mut b);
                assert_eq!(a, b);
            }
        }
    }

    #[test]
    fn lazy_bounds() {
        let z = Zq::new(65485 << 32 | 1);
        let (mut x, mut y) = ([7; 50], core::array::from_fn::<u64, 50, _>(|i| z.q / 50 * i as u64));
        ct_block(&z, z.tw(z.q / 3), &mut x, &mut y);
        assert!(x.iter().chain(&y).all(|&v| v <= 7 + 2 * z.q));
        let mut a = [32 * z.q - 1; 3];
        trim_all(&z, &mut a);
        assert!(a.iter().all(|&v| v < 2 * z.q && v % z.q == z.q - 1));
    }
}
