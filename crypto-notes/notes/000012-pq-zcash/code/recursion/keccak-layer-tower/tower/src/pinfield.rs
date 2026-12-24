//! K_0, the extension of F of degree t for the pin. With t coprime to L, an irreducible polynomial over F_2 serves as its modulus.
use crate::{field::clmul, small::Small};

pub struct PinField {
    pub t: usize,
    /** exponents of the modulus below t */
    pub tail: Vec<usize>,
}

fn reduce2(a: &mut Vec<u64>, t: usize, tail: &[usize]) {
    // the exponents are at most t - 64, so a word's image lies below it
    let n = t / 64;
    for i in (n..a.len()).rev() {
        let w = if i == n { a[i] >> (t % 64) << (t % 64) } else { a[i] };
        a[i] ^= w;
        for e in tail {
            let p = (64 * i + e) as isize - t as isize;
            if p < 0 {
                a[0] ^= w >> -p;
            } else {
                let (j, o) = (p as usize / 64, p % 64);
                a[j] ^= w << o;
                if o > 0 {
                    a[j + 1] ^= w >> (64 - o);
                }
            }
        }
    }
    a.truncate(n + 1);
}
fn degree2(a: &[u64]) -> Option<usize> {
    a.iter().rposition(|x| *x != 0).map(|i| 64 * i + 63 - a[i].leading_zeros() as usize)
}
fn coprime2(mut a: Vec<u64>, mut b: Vec<u64>) -> bool {
    loop {
        let (Some(da), Some(db)) = (degree2(&a), degree2(&b)) else { return degree2(&a).or(degree2(&b)) == Some(0) };
        if da < db {
            std::mem::swap(&mut a, &mut b);
            continue;
        }
        let (j, o) = ((da - db) / 64, (da - db) % 64);
        for i in 0..=db / 64 {
            a[i + j] ^= b[i] << o;
            if o > 0 && i + j + 1 < a.len() {
                a[i + j + 1] ^= b[i] >> (64 - o);
            }
        }
    }
}
/// Rabin's test
fn irreducible(t: usize, tail: &[usize]) -> bool {
    let n = t / 64 + 1;
    let mut x = vec![0; n];
    x[0] = 2;
    let (mut p, mut at) = (x.clone(), vec![]);
    for i in 1..=t {
        p = p
            .iter()
            .flat_map(|w| {
                let s = clmul(*w, *w);
                [s as u64, (s >> 64) as u64]
            })
            .collect();
        reduce2(&mut p, t, tail);
        if t % i == 0 && i < t {
            at.push(p.clone());
        }
    }
    let mut m = vec![0; n];
    for e in tail.iter().chain([&t]) {
        m[e / 64] ^= 1 << (e % 64);
    }
    p == x
        && at.into_iter().all(|mut q| {
            q[0] ^= 2;
            coprime2(q, m.clone())
        })
}
impl PinField {
    /// the given middle exponents, or those of the first irreducible trinomial or else pentanomial
    pub fn new(f: &Small, t: usize, middle: Option<Vec<usize>>) -> PinField {
        let gcd = |mut a: usize, mut b: usize| {
            while b > 0 {
                (a, b) = (b, a % b);
            }
            a
        };
        assert!(gcd(t, f.l as usize) == 1 && t >= 80, "t must be coprime to L");
        if let Some(mut tail) = middle {
            tail.push(0);
            assert!(tail.iter().all(|e| e + 64 <= t) && irreducible(t, &tail));
            return PinField { t, tail };
        }
        let five = (3..t - 64).flat_map(|a| (2..a).flat_map(move |b| (1..b).map(move |c| vec![0, c, b, a])));
        let tail = (1..(t / 2).min(t - 64)).map(|a| vec![0, a]).chain(five).find(|e| irreducible(t, e)).unwrap();
        PinField { t, tail }
    }
    pub fn mul(&self, f: &Small, a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut p = f.poly_mul(a, b);
        for i in (self.t..p.len()).rev() {
            let c = p[i];
            for e in &self.tail {
                p[i - self.t + e] ^= c;
            }
        }
        p.resize(self.t, 0);
        p
    }
    /// by Euclid's algorithm; a is nonzero
    pub fn inv(&self, f: &Small, a: &[u32]) -> Vec<u32> {
        let mut m = vec![0; self.t + 1];
        for e in self.tail.iter().chain([&self.t]) {
            m[*e] = 1;
        }
        let (mut r0, mut r1, mut s0, mut s1) = (m, a.to_vec(), vec![], vec![1]);
        loop {
            while r1.last() == Some(&0) {
                r1.pop();
            }
            let c = f.inv(*r1.last().unwrap());
            if r1.len() == 1 {
                let mut o = vec![0; self.t];
                f.mul_add(&mut o, &s1, c);
                return o;
            }
            while r0.len() >= r1.len() {
                let (q, o) = (f.mul(*r0.last().unwrap(), c), r0.len() - r1.len());
                f.mul_add(&mut r0[o..], &r1, q);
                if s0.len() < s1.len() + o {
                    s0.resize(s1.len() + o, 0);
                }
                f.mul_add(&mut s0[o..], &s1, q);
                r0.pop();
            }
            std::mem::swap(&mut r0, &mut r1);
            std::mem::swap(&mut s0, &mut s1);
        }
    }
    /// 1 / (x + xi) for each x
    pub fn inverses(&self, f: &Small, xi: &[u32], xs: &[u32]) -> Vec<Vec<u32>> {
        let a: Vec<Vec<u32>> = xs
            .iter()
            .map(|x| {
                let mut y = xi.to_vec();
                y[0] ^= x;
                y
            })
            .collect();
        let mut pre = vec![a[0].clone()];
        for i in 1..a.len() {
            pre.push(self.mul(f, &pre[i - 1], &a[i]));
        }
        let mut p = self.inv(f, pre.last().unwrap());
        let mut o = vec![vec![]; a.len()];
        for i in (1..a.len()).rev() {
            o[i] = self.mul(f, &p, &pre[i - 1]);
            p = self.mul(f, &p, &a[i]);
        }
        o[0] = p;
        o
    }
    /// the vector of the linear form y -> <gamma, w y>
    pub fn compose(&self, f: &Small, gamma: &[u32], w: &[u32]) -> Vec<u32> {
        let t = self.t;
        let mut g = gamma.to_vec();
        for n in t..2 * t - 1 {
            g.push(self.tail.iter().fold(0, |s, e| s ^ g[n - t + e]));
        }
        let rev: Vec<u32> = w.iter().rev().copied().collect();
        // entry j is sum_a w_a g_{a+j}, the middle of the product; two products of length t give it
        let (lo, hi) = (f.poly_mul(&rev, &g[..t]), f.poly_mul(&rev[..t - 1], &g[t..]));
        (0..t).map(|j| lo[t - 1 + j] ^ if j > 0 { hi[j - 1] } else { 0 }).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn laws() {
        let f = Small::new(24);
        for t in [101, 523] {
            let k = PinField::new(&f, t, None);
            let v = |s: u32| (0..t as u32).map(|i| (i + s).wrapping_mul(2654435761) >> 8).collect::<Vec<_>>();
            let inv = k.inverses(&f, &v(1), &[5, 6, 7]);
            let mut a = v(1);
            a[0] ^= 6;
            let p = k.mul(&f, &a, &inv[1]);
            assert!(p[0] == 1 && p[1..].iter().all(|x| *x == 0));
            assert_eq!(f.dot(&k.compose(&f, &v(2), &v(3)), &v(4)), f.dot(&v(2), &k.mul(&f, &v(3), &v(4))));
        }
    }
}
