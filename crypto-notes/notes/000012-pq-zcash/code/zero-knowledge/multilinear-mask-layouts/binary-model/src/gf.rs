//! F = GF(2^128), E' = GF(2^256), and linear algebra over F and over GF(2).
use std::arch::x86_64::*;
pub type F = u128;
/// Multiplication modulo X^128 + X^7 + X^2 + X + 1. Bit j of a cell is the coefficient of X^j.
#[inline(always)]
pub fn mul(a: F, b: F) -> F {
    unsafe {
        let t = |x: __m128i| std::mem::transmute::<__m128i, u128>(x);
        let (a, b): (__m128i, __m128i) = (std::mem::transmute(a), std::mem::transmute(b));
        let mid = t(_mm_clmulepi64_si128(a, b, 0x01)) ^ t(_mm_clmulepi64_si128(a, b, 0x10));
        let (lo, hi) =
            (t(_mm_clmulepi64_si128(a, b, 0x00)) ^ mid << 64, t(_mm_clmulepi64_si128(a, b, 0x11)) ^ mid >> 64);
        let h = hi ^ hi >> 121 ^ hi >> 126 ^ hi >> 127;
        lo ^ h ^ h << 1 ^ h << 2 ^ h << 7
    }
}
pub fn square(a: F, times: usize) -> F {
    (0..times).fold(a, |x, _| mul(x, x))
}
pub fn inv(a: F) -> F {
    assert!(a != 0);
    let mut r = a;
    for _ in 0..126 {
        r = mul(mul(r, r), a)
    }
    mul(r, r)
}
pub fn dot(a: &[F], b: &[F]) -> F {
    a.iter().zip(b).fold(0, |s, (&x, &y)| s ^ mul(x, y))
}
pub fn eq(p: &[F]) -> Vec<F> {
    p.iter().fold(vec![1], |v, &a| {
        v.iter()
            .flat_map(|&x| {
                let y = mul(x, a);
                [x ^ y, y]
            })
            .collect()
    })
}
pub fn tensor(a: &[F], b: &[F]) -> Vec<F> {
    a.iter().flat_map(|&x| b.iter().map(move |&y| mul(x, y))).collect()
}
/// F[Y] modulo Y^2 + Y + X^121, where X^121 has trace 1.
#[derive(Clone, Copy, PartialEq, Default)]
pub struct W(pub F, pub F);
impl W {
    pub fn add(self, o: W) -> W {
        W(self.0 ^ o.0, self.1 ^ o.1)
    }
    pub fn mul(self, o: W) -> W {
        let (a, b) = (mul(self.0, o.0), mul(self.1, o.1));
        W(a ^ mul(b, 1 << 121), mul(self.0 ^ self.1, o.0 ^ o.1) ^ a)
    }
    pub fn scale(self, x: F) -> W {
        W(mul(self.0, x), mul(self.1, x))
    }
}
pub fn eq_wide(p: &[W]) -> Vec<W> {
    p.iter().fold(vec![W(1, 0)], |v, &a| {
        v.iter()
            .flat_map(|&x| {
                let y = x.mul(a);
                [x.add(y), y]
            })
            .collect()
    })
}
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }
    pub fn f(&mut self) -> F {
        (self.next() as F) << 64 | self.next() as F
    }
    pub fn fs(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.f()).collect()
    }
}
/// A system of rows over F. It records its elimination, so that it can be solved for many right-hand sides.
pub struct System {
    pivots: Vec<usize>,
    ops: Vec<Vec<F>>,
    n: usize,
}
impl System {
    pub fn new(rows: &[Vec<F>]) -> System {
        let (k, n) = (rows.len(), rows[0].len());
        let mut m: Vec<Vec<F>> = rows
            .iter()
            .enumerate()
            .map(|(i, r)| r.iter().copied().chain((0..k).map(|j| (i == j) as F)).collect())
            .collect();
        let mut pivots = vec![];
        for c in 0..n {
            let r = pivots.len();
            let Some(p) = (r..k).find(|&i| m[i][c] != 0) else { continue };
            m.swap(r, p);
            let i = inv(m[r][c]);
            let row: Vec<F> = m[r][c..].iter().map(|&x| mul(x, i)).collect();
            for (j, o) in m.iter_mut().enumerate() {
                let a = o[c];
                if j == r {
                    o[c..].copy_from_slice(&row)
                } else if a != 0 {
                    for (x, &y) in o[c..].iter_mut().zip(&row) {
                        if y != 0 {
                            *x ^= if a == 1 { y } else { mul(a, y) }
                        }
                    }
                }
            }
            pivots.push(c);
            if pivots.len() == k {
                break;
            }
        }
        System { pivots, ops: m.into_iter().map(|r| r[n..].to_vec()).collect(), n }
    }
    pub fn onto(&self) -> bool {
        self.pivots.len() == self.ops.len()
    }
    pub fn solve(&self, b: &[F]) -> Option<Vec<F>> {
        let mut x = vec![0; self.n];
        for (i, o) in self.ops.iter().enumerate() {
            let v = dot(o, b);
            if i < self.pivots.len() {
                x[self.pivots[i]] = v
            } else if v != 0 {
                return None;
            }
        }
        Some(x)
    }
}
/// The map from bit vectors to F^k that sends unit vector i to (w[0][i], ..., w[k-1][i]).
pub struct Bits {
    basis: Vec<Option<(Vec<F>, Vec<bool>)>>,
    pub kernel: Vec<Vec<bool>>,
    n: usize,
}
impl Bits {
    pub fn new(w: &[Vec<F>]) -> Bits {
        let n = w[0].len();
        let mut b = Bits { basis: vec![None; 128 * w.len()], kernel: vec![], n };
        for i in 0..n {
            let mut c = vec![false; n];
            c[i] = true;
            let (v, c) = b.reduce(w.iter().map(|r| r[i]).collect(), c);
            match lead(&v) {
                Some(p) => b.basis[p] = Some((v, c)),
                None => b.kernel.push(c),
            }
        }
        b
    }
    fn reduce(&self, mut v: Vec<F>, mut c: Vec<bool>) -> (Vec<F>, Vec<bool>) {
        while let Some((x, y)) = lead(&v).and_then(|p| self.basis[p].as_ref()) {
            for (a, b) in v.iter_mut().zip(x) {
                *a ^= b
            }
            for (a, b) in c.iter_mut().zip(y) {
                *a ^= b
            }
        }
        (v, c)
    }
    pub fn onto(&self) -> bool {
        self.basis.iter().all(|b| b.is_some())
    }
    pub fn solve(&self, t: &[F]) -> Option<Vec<bool>> {
        let (v, c) = self.reduce(t.to_vec(), vec![false; self.n]);
        lead(&v).is_none().then_some(c)
    }
}
fn lead(v: &[F]) -> Option<usize> {
    v.iter().position(|&x| x != 0).map(|i| 128 * i + v[i].trailing_zeros() as usize)
}
pub fn weigh(w: &[F], bits: &[bool]) -> F {
    w.iter().zip(bits).fold(0, |s, (&x, &b)| if b { s ^ x } else { s })
}
/// The 128 rows of 0 and 1 that list the bits of the weights. On cells they give a tensor by rows.
pub fn bit_rows(w: &[F]) -> Vec<Vec<F>> {
    (0..128).map(|k| w.iter().map(|&x| x >> k & 1).collect()).collect()
}
pub fn tensor_rows(w: &[F], cells: &[F]) -> Vec<F> {
    let mut t = vec![0; 128];
    for (&x, &g) in w.iter().zip(cells) {
        if g != 0 {
            let mut x = x;
            while x != 0 {
                t[x.trailing_zeros() as usize] ^= g;
                x &= x - 1
            }
        }
    }
    t
}
pub fn transpose(m: &[F]) -> Vec<F> {
    tensor_rows(m, &(0..128).map(|i| 1 << i).collect::<Vec<F>>())
}
