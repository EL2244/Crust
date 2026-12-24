//! Vectors and matrices over Z_q[X]/(X^n + 1). Polynomial i of a flat vector is v[i * n .. (i + 1) * n].
use crate::ntt::Ntt;
use crate::zq::{AccVec, Zq};
use alloc::vec::Vec;

pub struct Ring {
    pub zq: Zq,
    pub ntt: Ntt,
    pub n: usize,
}

impl Ring {
    /// q prime, psi^(2^logn) = -1, logn <= 15.
    pub fn new(q: u64, psi: u64, logn: usize) -> Ring {
        let z = Zq::new(q);
        let t = Ntt::new(&z, logn, psi);
        Ring { zq: z, ntt: t, n: 1usize << logn }
    }

    /// Coefficients to values, for every polynomial of v.
    pub fn ntt_vec(&self, v: &mut [u64]) {
        let k = v.len() / self.n;
        let mut i = 0;
        while i < k {
            let s = i * self.n;
            self.ntt.fwd(&self.zq, &mut v[s..s + self.n]);
            i += 1;
        }
    }

    /// Values to coefficients, for every polynomial of v.
    pub fn intt_vec(&self, v: &mut [u64]) {
        let k = v.len() / self.n;
        let mut i = 0;
        while i < k {
            let s = i * self.n;
            self.ntt.inv(&self.zq, &mut v[s..s + self.n]);
            i += 1;
        }
    }

    /// sum over j < k of m_(first + j * step) * v_j, on values; k <= 2^15.
    pub fn inner(&self, m: &[u64], first: usize, step: usize, v: &[u64], k: usize) -> Vec<u64> {
        let n = self.n;
        let mut acc = AccVec::new(n);
        let mut j = 0;
        while j < k {
            let s = (first + j * step) * n;
            let t = j * n;
            acc.mac(&self.zq, &m[s..s + n], &v[t..t + n]);
            j += 1;
        }
        acc.finish(&self.zq)
    }

    /// out_i = sum_j m[i][j] v_j, on values; m is row-major.
    pub fn matvec(&self, m: &[u64], rows: usize, cols: usize, v: &[u64]) -> Vec<u64> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < rows {
            let r = self.inner(m, i * cols, 1, v, cols);
            out.extend_from_slice(&r);
            i += 1;
        }
        out
    }

    /// out_j = sum_i m[i][j] v_i, on values; m is row-major.
    pub fn matvec_t(&self, m: &[u64], rows: usize, cols: usize, v: &[u64]) -> Vec<u64> {
        let mut out = Vec::new();
        let mut j = 0;
        while j < cols {
            let r = self.inner(m, j, cols, v, rows);
            out.extend_from_slice(&r);
            j += 1;
        }
        out
    }

    /// out_i = c * v_i, on values; c is one polynomial.
    pub fn scale(&self, c: &[u64], v: &[u64]) -> Vec<u64> {
        let k = v.len() / self.n;
        let mut out = Vec::new();
        let mut i = 0;
        while i < k {
            let r = self.inner(v, i, 0, c, 1);
            out.extend_from_slice(&r);
            i += 1;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn school(q: u64, a: &[u64], b: &[u64]) -> Vec<u64> {
        let n = a.len();
        let mut r = alloc::vec![0u128; n];
        for i in 0..n {
            for j in 0..n {
                let p = a[i] as u128 * b[j] as u128 % q as u128;
                let k = (i + j) % n;
                r[k] = (r[k] + if i + j < n { p } else { q as u128 - p }) % q as u128;
            }
        }
        r.iter().map(|&x| x as u64).collect()
    }
    #[test]
    fn products_match_schoolbook() {
        for (q, g) in [(1073479681u64, 11u64), (35154307317761, 3)] {
            let z = Zq::new(q);
            let r = Ring::new(q, z.pow(g, (q - 1) / 64), 5);
            let mut s = 3u64;
            let mut f = |k: usize| -> Vec<u64> {
                (0..32 * k).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); (s >> 8) % q }).collect()
            };
            let (m, v, u) = (f(6), f(3), f(2));
            let p = |x: &[u64], i: usize| x[32 * i..32 * i + 32].to_vec();
            let (mut mh, mut vh, mut uh) = (m.clone(), v.clone(), u.clone());
            r.ntt_vec(&mut mh);
            r.ntt_vec(&mut vh);
            r.ntt_vec(&mut uh);
            let mut a = r.matvec(&mh, 2, 3, &vh);
            let mut b = r.matvec_t(&mh, 2, 3, &uh);
            let mut c = r.scale(&uh[..32], &vh);
            r.intt_vec(&mut a);
            r.intt_vec(&mut b);
            r.intt_vec(&mut c);
            for i in 0..2 {
                let mut e = alloc::vec![0u64; 32];
                for j in 0..3 { z.vadd(&mut e, &school(q, &p(&m, 3 * i + j), &p(&v, j))); }
                assert_eq!(p(&a, i), e);
            }
            for j in 0..3 {
                let mut e = alloc::vec![0u64; 32];
                for i in 0..2 { z.vadd(&mut e, &school(q, &p(&m, 3 * i + j), &p(&u, i))); }
                assert_eq!(p(&b, j), e);
                assert_eq!(p(&c, j), school(q, &p(&u, 0), &p(&v, j)));
            }
        }
    }
}
