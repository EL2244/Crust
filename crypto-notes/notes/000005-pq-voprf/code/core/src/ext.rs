//! The extension K = F_q[Y]/(Y^e - beta), 1 <= e <= 8.
//! An element is its e coefficients, each below q, followed by zeros.
use crate::zq::{Tw, Zq, ACC0};

pub type K = [u64; 8];

pub const K0: K = [0u64; 8];
pub const K1: K = [1, 0, 0, 0, 0, 0, 0, 0];

#[derive(Clone, Copy)]
pub struct Ext {
    pub e: usize,
    /// Multiplier for beta.
    pub tb: Tw,
}

impl Ext {
    pub fn new(z: &Zq, e: usize, beta: u64) -> Ext {
        Ext { e, tb: z.tw(beta) }
    }

    /// t[j] = beta * b[j] and t[e + j] = b[j] for j < e, so that t[e + k - i] is coefficient k of b * Y^i.
    fn spread(&self, z: &Zq, b: &K) -> [u64; 16] {
        let mut t = [0u64; 16];
        let mut j = 0;
        while j < self.e {
            t[j] = z.mul_tw(self.tb, b[j]);
            t[self.e + j] = b[j];
            j += 1;
        }
        t
    }

    /// sum a[i] * t[e + k - i] over i < e.
    fn column(&self, z: &Zq, a: &K, t: &[u64; 16], k: usize) -> u64 {
        let mut s = ACC0;
        let mut i = 0;
        while i < self.e {
            s = z.mac(s, a[i], t[self.e + k - i]);
            i += 1;
        }
        z.fin(s)
    }

    pub fn kmul(&self, z: &Zq, a: &K, b: &K) -> K {
        let t = self.spread(z, b);
        let mut r = K0;
        let mut k = 0;
        while k < self.e {
            r[k] = self.column(z, a, &t, k);
            k += 1;
        }
        r
    }

    fn matrow(&self, t: &[u64; 16], k: usize) -> K {
        let mut r = K0;
        let mut i = 0;
        while i < self.e {
            r[i] = t[self.e + k - i];
            i += 1;
        }
        r
    }

    /// The matrix m of multiplication by r: coefficient k of r * a is sum m[k][i] * a[i].
    pub fn mulmat(&self, z: &Zq, r: &K) -> [K; 8] {
        let t = self.spread(z, r);
        let mut m = [K0; 8];
        let mut k = 0;
        while k < self.e {
            m[k] = self.matrow(&t, k);
            k += 1;
        }
        m
    }

    /// a^n; n is public.
    pub fn kpow(&self, z: &Zq, a: &K, n: u64) -> K {
        let mut r = K1;
        let mut x = *a;
        let mut k = n;
        while k > 0 {
            if k & 1 == 1 {
                r = self.kmul(z, &r, &x);
            }
            x = self.kmul(z, &x, &x);
            k >>= 1;
        }
        r
    }

    /// a^(q^e - 2): the inverse of a nonzero a when K is a field.
    pub fn kinv(&self, z: &Zq, a: &K) -> K {
        let u = self.kpow(z, a, z.q - 1);
        let mut s = K1;
        let mut i = 1;
        while i < self.e {
            s = self.kpow(z, &self.kmul(z, &s, &u), z.q);
            i += 1;
        }
        self.kmul(z, &s, &self.kpow(z, a, z.q - 2))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn against_schoolbook() {
        for (q, e) in [(35154307317761u64, 5usize), (70158290780161, 5), (1073479681, 7)] {
            let z = Zq::new(q);
            let x = Ext::new(&z, e, 2);
            let mut s = 88172645463325252u64;
            let mut r = || {
                let mut k = K0;
                for v in k.iter_mut().take(e) {
                    s ^= s << 13;
                    s ^= s >> 7;
                    s ^= s << 17;
                    *v = s % q;
                }
                k
            };
            for _ in 0..50 {
                let (a, b) = (r(), r());
                let c = x.kmul(&z, &a, &b);
                let mut t = [0u128; 16];
                for i in 0..e {
                    for j in 0..e {
                        t[i + j] = (t[i + j] + a[i] as u128 * b[j] as u128) % q as u128;
                    }
                }
                let m = x.mulmat(&z, &b);
                for k in 0..e {
                    assert_eq!(c[k] as u128, (t[k] + 2 * t[k + e]) % q as u128);
                    assert_eq!(z.dot(&m[k], &a), c[k]);
                }
                assert_eq!(x.kmul(&z, &a, &x.kinv(&z, &a)), K1);
            }
        }
    }
}
