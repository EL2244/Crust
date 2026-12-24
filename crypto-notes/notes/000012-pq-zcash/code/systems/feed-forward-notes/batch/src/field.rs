//! The fields F_p, with p = 2^64 - 2^32 + 1, and L = F_p[y]/(y^2 - 7), with the
//! polynomial arithmetic that the protocol needs.

use std::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};

pub const P: u64 = 0xffff_ffff_0000_0001;

#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    let (c, over) = a.overflowing_add(b);
    let (d, under) = c.overflowing_sub(P);
    if over || !under { d } else { c }
}

#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    let (c, under) = a.overflowing_sub(b);
    if under { c.wrapping_add(P) } else { c }
}

/// Reduces 128 bits, using 2^64 = 2^32 - 1 and 2^96 = -1.
#[inline(always)]
pub fn reduce(x: u128) -> u64 {
    let (lo, hi) = (x as u64, (x >> 64) as u64);
    let (mut t, borrow) = lo.overflowing_sub(hi >> 32);
    if borrow {
        t = t.wrapping_sub(0xffff_ffff);
    }
    let (mut r, carry) = t.overflowing_add((hi & 0xffff_ffff) * 0xffff_ffff);
    if carry {
        r = r.wrapping_add(0xffff_ffff);
    }
    if r >= P { r - P } else { r }
}

/// Reduces 192 bits, using 2^128 = -2^32. This is how oracle answers become field elements.
#[inline(always)]
pub fn reduce192(w: &[u64]) -> u64 {
    sub(reduce(w[0] as u128 | (w[1] as u128) << 64), reduce((w[2] as u128) << 32))
}

#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    reduce(a as u128 * b as u128)
}

pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    r
}

pub fn inv(a: u64) -> u64 {
    pow(a, P - 2)
}

/// A sum of products in F_p, reduced once at the end.
#[derive(Clone, Copy, Default)]
pub struct Sum(u128, u64);

impl Sum {
    #[inline(always)]
    pub fn mac(&mut self, a: u64, b: u64) {
        let (s, carry) = self.0.overflowing_add(a as u128 * b as u128);
        self.0 = s;
        self.1 += carry as u64;
    }
    #[inline(always)]
    pub fn value(&self) -> u64 {
        sub(reduce(self.0), self.1 << 32)
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug, Hash)]
#[repr(C)]
pub struct L(pub u64, pub u64);

pub const ZERO: L = L(0, 0);
pub const ONE: L = L(1, 0);
pub const Y: L = L(0, 1);

/// The element a of F_p, as an element of L.
#[inline(always)]
pub fn fp(a: u64) -> L {
    L(a, 0)
}

impl Add for L {
    type Output = L;
    #[inline(always)]
    fn add(self, o: L) -> L {
        L(add(self.0, o.0), add(self.1, o.1))
    }
}
impl Sub for L {
    type Output = L;
    #[inline(always)]
    fn sub(self, o: L) -> L {
        L(sub(self.0, o.0), sub(self.1, o.1))
    }
}
impl Neg for L {
    type Output = L;
    #[inline(always)]
    fn neg(self) -> L {
        ZERO - self
    }
}
impl Mul for L {
    type Output = L;
    #[inline(always)]
    fn mul(self, o: L) -> L {
        let (mut a, mut b) = (Sum::default(), Sum::default());
        a.mac(self.0, o.0);
        a.mac(mul(self.1, o.1), 7);
        b.mac(self.0, o.1);
        b.mac(self.1, o.0);
        L(a.value(), b.value())
    }
}
impl Mul<u64> for L {
    type Output = L;
    #[inline(always)]
    fn mul(self, o: u64) -> L {
        L(mul(self.0, o), mul(self.1, o))
    }
}
impl AddAssign for L {
    #[inline(always)]
    fn add_assign(&mut self, o: L) {
        *self = *self + o
    }
}
impl SubAssign for L {
    #[inline(always)]
    fn sub_assign(&mut self, o: L) {
        *self = *self - o
    }
}
impl L {
    pub fn inv(self) -> L {
        let n = inv(sub(mul(self.0, self.0), mul(7, mul(self.1, self.1))));
        L(mul(self.0, n), mul(sub(0, self.1), n))
    }
}

/// A sum of products in L, reduced once at the end.
#[derive(Clone, Copy, Default)]
pub struct SumL(Sum, Sum, Sum);

impl SumL {
    #[inline(always)]
    pub fn mac(&mut self, x: L, y: L) {
        self.0.mac(x.0, y.0);
        self.1.mac(x.1, y.1);
        self.2.mac(x.0, y.1);
        self.2.mac(x.1, y.0);
    }
    #[inline(always)]
    pub fn mac_fp(&mut self, x: L, y: u64) {
        self.0.mac(x.0, y);
        self.2.mac(x.1, y);
    }
    #[inline(always)]
    pub fn value(&self) -> L {
        L(add(self.0.value(), mul(7, self.1.value())), self.2.value())
    }
}

/// The inner product over the common length.
pub fn dot(a: &[L], b: &[L]) -> L {
    let mut s = SumL::default();
    for (x, y) in a.iter().zip(b) {
        s.mac(*x, *y);
    }
    s.value()
}

pub fn horner(c: &[L], x: L) -> L {
    c.iter().rev().fold(ZERO, |r, a| r * x + *a)
}

pub fn horner_fp(c: &[u64], x: u64) -> u64 {
    c.iter().rev().fold(0, |r, a| add(mul(r, x), *a))
}

/// first, first * x, first * x^2, ...
pub fn powers(first: L, x: L, n: usize) -> Vec<L> {
    std::iter::successors(Some(first), |c| Some(*c * x)).take(n).collect()
}

/// The Lagrange basis of the points 0, ..., n - 1, at x.
pub fn lagrange(n: usize, x: L) -> Vec<L> {
    (0..n as u64)
        .map(|i| {
            let (mut num, mut den) = (ONE, 1);
            for j in (0..n as u64).filter(|&j| j != i) {
                num = num * (x - fp(j));
                den = mul(den, sub(i, j));
            }
            num * inv(den)
        })
        .collect()
}

/// Turns values at first, first + 1, ... into coefficients.
#[derive(Clone)]
pub struct Interpolator(Vec<Vec<u64>>);

impl Interpolator {
    pub fn new(first: u64, n: usize) -> Interpolator {
        let mut m = vec![vec![0; n]; n];
        for i in 0..n as u64 {
            let (mut c, mut den) = (vec![1u64], 1);
            for j in (0..n as u64).filter(|&j| j != i) {
                c.insert(0, 0);
                for d in 0..c.len() - 1 {
                    c[d] = sub(c[d], mul(c[d + 1], first + j));
                }
                den = mul(den, sub(i, j));
            }
            let den = inv(den);
            for d in 0..n {
                m[d][i as usize] = mul(c[d], den);
            }
        }
        Interpolator(m)
    }
    pub fn coefficients(&self, values: &[L]) -> Vec<L> {
        let row = |m: &Vec<u64>| {
            let mut s = SumL::default();
            values.iter().zip(m).for_each(|(v, c)| s.mac_fp(*v, *c));
            s.value()
        };
        self.0.iter().map(row).collect()
    }
}

/// The table of scale * eq(r, x) over all x, with r[0] at the lowest bit of x.
pub fn eq_table(r: &[L], scale: L) -> Vec<L> {
    let mut t = vec![ZERO; 1 << r.len()];
    t[0] = scale;
    for (b, x) in r.iter().enumerate() {
        for i in 0..1 << b {
            let h = t[i] * *x;
            t[i + (1 << b)] = h;
            t[i] -= h;
        }
    }
    t
}

pub fn eq(a: &[L], b: &[L]) -> L {
    a.iter().zip(b).fold(ONE, |r, (x, y)| {
        let m = *x * *y;
        r * (ONE - *x - *y + m + m)
    })
}

/// Fixes the lowest variable of a multilinear extension.
pub fn fix_low(v: &[L], r: L) -> Vec<L> {
    v.chunks(2).map(|c| c[0] + r * (c[1] - c[0])).collect()
}

/// Fixes the lowest r.len() variables of a multilinear extension.
pub fn contract(v: &[L], r: &[L]) -> Vec<L> {
    let w = eq_table(r, ONE);
    v.chunks(w.len()).map(|c| dot(c, &w)).collect()
}

/// The multilinear extension of v at e.
pub fn mle(v: &[L], e: &[L]) -> L {
    let (lo, hi) = e.split_at(e.len() / 2);
    dot(&contract(v, lo), &eq_table(hi, ONE))
}

/// Point number x of the subgroup of order 2^log_n, in bit-reversed order.
pub fn point(x: usize, log_n: usize) -> u64 {
    let reversed = if log_n == 0 { 0 } else { x.reverse_bits() >> (64 - log_n) };
    pow(pow(7, (P - 1) >> log_n), reversed as u64)
}

/// Evaluates polynomials of at most 2^log_k coefficients at all points of a subgroup.
#[derive(Clone)]
pub struct Encoder {
    log_k: usize,
    log_n: usize,
    twiddles: Vec<u64>,
}

impl Encoder {
    pub fn new(log_k: usize, log_n: usize) -> Encoder {
        let mut twiddles = vec![1; 1 << log_k];
        for s in 0..log_k {
            let w = pow(7, (P - 1) >> (s + 1));
            for j in 1..1 << s {
                twiddles[(1 << s) + j] = mul(twiddles[(1 << s) + j - 1], w);
            }
        }
        Encoder { log_k, log_n, twiddles }
    }

    /// One transform of length 2^log_k for each coset; value x is at point(x, log_n).
    pub fn encode(&self, polys: &[&[u64]]) -> Vec<Vec<u64>> {
        let k = 1 << self.log_k;
        let mut out = vec![vec![0u64; 1 << self.log_n]; polys.len()];
        let mut shift = vec![1; k];
        for coset in 0..1 << (self.log_n - self.log_k) {
            let g = point(coset * k, self.log_n);
            for i in 1..k {
                shift[i] = mul(shift[i - 1], g);
            }
            for (m, o) in polys.iter().zip(out.iter_mut()) {
                let a = &mut o[coset * k..(coset + 1) * k];
                for i in 0..m.len() {
                    a[i] = mul(m[i], shift[i]);
                }
                let mut h = k / 2;
                while h > 0 {
                    let t = &self.twiddles[h..2 * h];
                    for b in a.chunks_exact_mut(2 * h) {
                        let (x, y) = b.split_at_mut(h);
                        for j in 0..h {
                            let (u, v) = (x[j], y[j]);
                            x[j] = add(u, v);
                            y[j] = mul(sub(u, v), t[j]);
                        }
                    }
                    h /= 2;
                }
            }
        }
        out
    }
}
