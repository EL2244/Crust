//! The field F of order p = 2^31 - 2^24 + 1, sixteen lanes of it (V), and the extension of degree 5 over either.
use std::ops::*;

pub const P: u32 = 0x7f00_0001;
const MU: u32 = 0x8100_0001; // p^-1 modulo 2^32
pub const D: usize = 5;

/// What constraints, hashes and transforms need of their values.
pub trait Ring: Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self> {
    fn lift(x: F) -> Self;
    fn scale(self, x: F) -> Self;
    /// Division by 2^k, for k at most 24.
    fn halve(self, k: u32) -> Self {
        self.scale(-F::new(127 << (24 - k)))
    }
    fn zero() -> Self {
        Self::lift(F::ZERO)
    }
    fn one() -> Self {
        Self::lift(F::ONE)
    }
}
/// A ring X that holds both T and the challenges.
pub trait Over<T>: Ring {
    fn base(x: T) -> Self;
    fn ext(x: E) -> Self;
    fn times(self, x: T) -> Self;
}
pub trait Field: Ring + PartialEq {
    fn inv(self) -> Self;
}

/// An element of F in Montgomery form.
#[derive(Clone, Copy, PartialEq, Eq, Default, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct F(pub u32);
const fn reduce(t: u64) -> u32 {
    let q = (t as u32).wrapping_mul(MU) as u64 * P as u64;
    let (r, borrow) = ((t >> 32) as u32).overflowing_sub((q >> 32) as u32);
    if borrow { r.wrapping_add(P) } else { r }
}
impl F {
    pub const ZERO: F = F(0);
    pub const ONE: F = F::new(1);
    pub const fn new(x: u32) -> F {
        F((((x as u64) << 32) % P as u64) as u32)
    }
    pub fn int(x: i64) -> F {
        F::new(x.rem_euclid(P as i64) as u32)
    }
    pub fn value(self) -> u32 {
        reduce(self.0 as u64)
    }
    /// A generator of the subgroup of order 2^k; 3 generates the multiplicative group.
    pub fn root(k: usize) -> F {
        pow(F::new(3), (P as u64 - 1) >> k)
    }
}
pub fn pow<T: Ring>(a: T, e: u64) -> T {
    (0..64 - e.leading_zeros()).rev().fold(T::one(), |r, i| if e >> i & 1 == 1 { r * r * a } else { r * r })
}
pub fn powers<T: Ring>(a: T, n: usize) -> Vec<T> {
    let mut v = Vec::with_capacity(n);
    let mut x = T::one();
    for _ in 0..n {
        v.push(x);
        x = x * a
    }
    v
}
impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, o: F) -> F {
        let t = self.0 + o.0;
        F(t.min(t.wrapping_sub(P)))
    }
}
impl Sub for F {
    type Output = F;
    #[inline(always)]
    fn sub(self, o: F) -> F {
        let t = self.0.wrapping_sub(o.0);
        F(t.min(t.wrapping_add(P)))
    }
}
impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, o: F) -> F {
        F(reduce(self.0 as u64 * o.0 as u64))
    }
}
impl Neg for F {
    type Output = F;
    #[inline(always)]
    fn neg(self) -> F {
        F::ZERO - self
    }
}
impl Ring for F {
    #[inline(always)]
    fn lift(x: F) -> F {
        x
    }
    #[inline(always)]
    fn scale(self, x: F) -> F {
        self * x
    }
}
impl Field for F {
    fn inv(self) -> F {
        assert!(self.0 != 0);
        pow(self, P as u64 - 2)
    }
}
impl std::fmt::Debug for F {
    fn fmt(&self, o: &mut std::fmt::Formatter) -> std::fmt::Result {
        self.value().fmt(o)
    }
}

/// Sixteen elements of F, operated on lane by lane.
#[derive(Clone, Copy, PartialEq, Default)]
#[repr(C, align(64))]
pub struct V(pub [F; 16]);
impl V {
    #[inline(always)]
    pub fn from(f: impl FnMut(usize) -> F) -> V {
        V(std::array::from_fn(f))
    }
    pub fn sum(self) -> F {
        self.0.iter().fold(F::ZERO, |a, &b| a + b)
    }
}
#[cfg(target_feature = "avx512f")]
mod lanes {
    use super::*;
    use std::arch::x86_64::*;
    use std::mem::transmute as t;
    #[inline(always)]
    pub fn add(a: V, b: V) -> V {
        unsafe {
            let s = _mm512_add_epi32(t(a), t(b));
            t(_mm512_min_epu32(s, _mm512_sub_epi32(s, _mm512_set1_epi32(P as i32))))
        }
    }
    #[inline(always)]
    pub fn sub(a: V, b: V) -> V {
        unsafe {
            let s = _mm512_sub_epi32(t(a), t(b));
            t(_mm512_min_epu32(s, _mm512_add_epi32(s, _mm512_set1_epi32(P as i32))))
        }
    }
    /// vpmuludq, written out because the compiler would replace products by constants with a slower instruction.
    #[inline(always)]
    unsafe fn wide(a: __m512i, b: __m512i) -> __m512i {
        let r;
        std::arch::asm!("vpmuludq {r}, {a}, {b}", r = lateout(zmm_reg) r, a = in(zmm_reg) a, b = in(zmm_reg) b, options(pure, nomem, nostack, preserves_flags));
        r
    }
    #[inline(always)]
    pub fn halve(a: V, k: u32) -> V {
        unsafe {
            let low = _mm512_and_si512(t(a), _mm512_set1_epi32((1 << k) - 1));
            let by = |n: u32| _mm512_set1_epi32(n as i32);
            sub(
                t(_mm512_srlv_epi32(t(a), by(k))),
                t(_mm512_sub_epi32(_mm512_sllv_epi32(low, by(31 - k)), _mm512_sllv_epi32(low, by(24 - k)))),
            )
        }
    }
    #[inline(always)]
    pub fn mul(a: V, b: V) -> V {
        unsafe {
            let (a, b): (__m512i, __m512i) = (t(a), t(b));
            let (p, mu) = (_mm512_set1_epi32(P as i32), _mm512_set1_epi32(MU as i32));
            let odd = |x| _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(x)));
            let (e, o) = (wide(a, b), wide(odd(a), odd(b)));
            let (qe, qo) = (wide(wide(e, mu), p), wide(wide(o, mu), p));
            let s = _mm512_mask_blend_epi32(0xaaaa, odd(_mm512_sub_epi64(e, qe)), _mm512_sub_epi64(o, qo));
            t(_mm512_min_epu32(s, _mm512_add_epi32(s, p)))
        }
    }
}
#[cfg(not(target_feature = "avx512f"))]
mod lanes {
    use super::*;
    #[inline(always)]
    pub fn add(a: V, b: V) -> V {
        V::from(|i| a.0[i] + b.0[i])
    }
    #[inline(always)]
    pub fn sub(a: V, b: V) -> V {
        V::from(|i| a.0[i] - b.0[i])
    }
    #[inline(always)]
    pub fn mul(a: V, b: V) -> V {
        V::from(|i| a.0[i] * b.0[i])
    }
    #[inline(always)]
    pub fn halve(a: V, k: u32) -> V {
        V::from(|i| a.0[i].halve(k))
    }
}
impl Add for V {
    type Output = V;
    #[inline(always)]
    fn add(self, o: V) -> V {
        lanes::add(self, o)
    }
}
impl Sub for V {
    type Output = V;
    #[inline(always)]
    fn sub(self, o: V) -> V {
        lanes::sub(self, o)
    }
}
impl Mul for V {
    type Output = V;
    #[inline(always)]
    fn mul(self, o: V) -> V {
        lanes::mul(self, o)
    }
}
impl Neg for V {
    type Output = V;
    #[inline(always)]
    fn neg(self) -> V {
        V::default() - self
    }
}
impl Ring for V {
    #[inline(always)]
    fn lift(x: F) -> V {
        V([x; 16])
    }
    #[inline(always)]
    fn scale(self, x: F) -> V {
        self * V([x; 16])
    }
    // 2^-k = -127 * 2^(24 - k), so only the low k bits need a product, and it stays below p.
    #[inline(always)]
    fn halve(self, k: u32) -> V {
        lanes::halve(self, k)
    }
}

/// T[X] modulo X^5 + X^2 - 1.
#[derive(Clone, Copy, PartialEq, Default, Debug)]
pub struct Ext<T>(pub [T; D]);
pub type E = Ext<F>;
pub type EV = Ext<V>;
impl<T: Ring> Add for Ext<T> {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Ext(std::array::from_fn(|i| self.0[i] + o.0[i]))
    }
}
impl<T: Ring> Sub for Ext<T> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Ext(std::array::from_fn(|i| self.0[i] - o.0[i]))
    }
}
impl<T: Ring> Neg for Ext<T> {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Ext(self.0.map(|x| -x))
    }
}
impl<T: Ring> Mul for Ext<T> {
    type Output = Self;
    #[inline]
    fn mul(self, o: Self) -> Self {
        let (a, b) = (&self.0, &o.0);
        let mut c = [T::zero(); 9];
        for i in 0..D {
            for j in 0..D {
                let m = a[i] * b[j];
                c[i + j] = if i == 0 || j == D - 1 { m } else { c[i + j] + m }
            }
        }
        let d = c[5] - c[8]; // X^5 = 1 - X^2, so X^8 = X^3 + X^2 - 1
        Ext([c[0] + d, c[1] + c[6], c[2] + c[7] - d, c[3] + c[8] - c[6], c[4] - c[7]])
    }
}
impl<T: Ring> Ring for Ext<T> {
    #[inline(always)]
    fn lift(x: F) -> Self {
        let mut a = [T::zero(); D];
        a[0] = T::lift(x);
        Ext(a)
    }
    #[inline(always)]
    fn scale(self, x: F) -> Self {
        Ext(self.0.map(|a| a.scale(x)))
    }
}
impl<T: Ring> Over<T> for Ext<T> {
    #[inline(always)]
    fn base(x: T) -> Self {
        let mut a = [T::zero(); D];
        a[0] = x;
        Ext(a)
    }
    #[inline(always)]
    fn ext(x: E) -> Self {
        Ext(x.0.map(T::lift))
    }
    #[inline(always)]
    fn times(self, x: T) -> Self {
        Ext(self.0.map(|a| a * x))
    }
}
impl Over<E> for E {
    fn base(x: E) -> E {
        x
    }
    fn ext(x: E) -> E {
        x
    }
    fn times(self, x: E) -> E {
        self * x
    }
}
impl Over<EV> for EV {
    fn base(x: EV) -> EV {
        x
    }
    fn ext(x: E) -> EV {
        Ext(x.0.map(V::lift))
    }
    fn times(self, x: EV) -> EV {
        self * x
    }
}
impl E {
    pub const ZERO: E = Ext([F::ZERO; D]);
    pub const ONE: E = Ext([F::ONE, F::ZERO, F::ZERO, F::ZERO, F::ZERO]);
    pub fn of(x: &[F]) -> E {
        Ext(std::array::from_fn(|i| x[i]))
    }
    pub fn unit(i: usize) -> E {
        let mut a = E::ZERO;
        a.0[i] = F::ONE;
        a
    }
    /// As D is prime, the generators are the elements outside F.
    pub fn generates(self) -> bool {
        self.0[1..].iter().any(|x| x.0 != 0)
    }
    /// The Galois orbit.
    pub fn orbit(self) -> Vec<E> {
        let mut v = vec![self];
        loop {
            let x = pow(*v.last().unwrap(), P as u64);
            if x == self {
                return v;
            }
            v.push(x)
        }
    }
    pub fn wide(self) -> EV {
        <EV as Over<V>>::ext(self)
    }
}
impl Field for E {
    fn inv(self) -> E {
        let (mut c, mut u) = (self, E::ONE);
        for _ in 1..D {
            c = pow(c, P as u64);
            u = u * c
        }
        u.scale((u * self).0[0].inv())
    }
}
impl EV {
    pub fn lane(&self, k: usize) -> E {
        Ext(self.0.map(|v| v.0[k]))
    }
    pub fn from(f: impl Fn(usize) -> E) -> EV {
        let e: [E; 16] = std::array::from_fn(f);
        Ext(std::array::from_fn(|i| V::from(|k| e[k].0[i])))
    }
    pub fn sum(self) -> E {
        Ext(self.0.map(|v| v.sum()))
    }
}
/// Inverts every entry with one inversion for each lane. No entry may be zero.
pub fn invert_all<T: Ring>(v: &mut [T], inv: impl Fn(T) -> T) {
    let mut acc = T::one();
    let pre: Vec<T> = v
        .iter()
        .map(|&x| {
            let a = acc;
            acc = acc * x;
            a
        })
        .collect();
    acc = inv(acc);
    for (x, a) in v.iter_mut().zip(pre).rev() {
        let y = acc * a;
        acc = acc * *x;
        *x = y
    }
}
/// The weights eq(point, x) for all x, top bit first.
pub fn eq_table(point: &[E]) -> Vec<E> {
    let mut v = vec![E::ONE];
    for &a in point {
        v = v
            .iter()
            .flat_map(|&x| {
                let y = x * a;
                [x - y, y]
            })
            .collect()
    }
    v
}
pub fn eq(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(E::ONE, |r, (&x, &y)| {
        let m = x * y;
        r * (E::ONE - x - y + m + m)
    })
}
pub fn dot<T: Ring>(a: &[T], b: &[T]) -> T {
    a.iter().zip(b).fold(T::zero(), |s, (&x, &y)| s + x * y)
}
pub fn horner<T: Copy, X: Over<T>>(c: &[T], x: X) -> X {
    c.iter().rev().fold(X::zero(), |s, &a| s * x + X::base(a))
}
pub fn flat(v: &[E]) -> Vec<F> {
    v.iter().flat_map(|e| e.0).collect()
}
pub fn words(v: &[F]) -> Vec<E> {
    v.chunks(D).map(E::of).collect()
}

/// Gaussian elimination on the rows of m, whose last rhs columns are right-hand sides.
/// Returns the rank and, if every system has a solution, one solution for each right-hand side.
pub fn solve<T: Field>(mut m: Vec<Vec<T>>, rhs: usize) -> (usize, Option<Vec<Vec<T>>>) {
    let n = m.first().map_or(0, |r| r.len() - rhs);
    let mut pivots = vec![];
    for c in 0..n {
        let r = pivots.len();
        let Some(k) = (r..m.len()).find(|&k| m[k][c] != T::zero()) else { continue };
        m.swap(r, k);
        let i = m[r][c].inv();
        let row: Vec<T> = m[r][c..].iter().map(|&x| x * i).collect();
        for (k, other) in m.iter_mut().enumerate() {
            let a = other[c];
            if k == r {
                other[c..].copy_from_slice(&row)
            } else if a != T::zero() {
                for (x, &y) in other[c..].iter_mut().zip(&row) {
                    *x = *x - a * y
                }
            }
        }
        pivots.push(c);
        if pivots.len() == m.len() {
            break;
        }
    }
    let rank = pivots.len();
    if m[rank..].iter().any(|r| r[n..].iter().any(|&x| x != T::zero())) {
        return (rank, None);
    }
    (
        rank,
        Some(
            (0..rhs)
                .map(|j| {
                    let mut x = vec![T::zero(); n];
                    for (r, &c) in pivots.iter().enumerate() {
                        x[c] = m[r][n + j]
                    }
                    x
                })
                .collect(),
        ),
    )
}
pub fn rank<T: Field>(m: Vec<Vec<T>>) -> usize {
    solve(m, 0).0
}
/// The D rows over F of one row of weights in E.
pub fn coords(row: &[E]) -> Vec<Vec<F>> {
    (0..D).map(|i| row.iter().map(|e| e.0[i]).collect()).collect()
}
