//! K written as k0[T]/(T^2 + T + delta), with k0 = GF(2^64) the field of words. Accumulation and glue compute in this form,
//! in which a word needs no embedding, and convert only messages, challenges and the final weights.
use crate::field::*;
use prover::field::{kmul, kred, kwide, F};
use std::arch::x86_64::*;
use std::ops::{Add, AddAssign, Mul};
use std::sync::OnceLock;

/// X^61 has trace 1 in k0.
pub const DELTA: u64 = 1 << 61;
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[repr(C, align(16))]
pub struct T(pub u64, pub u64);
impl T {
    pub const ZERO: T = T(0, 0);
    pub const ONE: T = T(1, 0);
    #[inline(always)]
    pub fn scale(self, k: u64) -> T {
        if k == 1 {
            self
        } else {
            T(kmul(self.0, k), kmul(self.1, k))
        }
    }
    pub fn k(self) -> K {
        K(apply(&maps().0, self.0 as u128 | (self.1 as u128) << 64))
    }
    pub fn of(x: K) -> T {
        let y = apply(&maps().1, x.0);
        T(y as u64, (y >> 64) as u64)
    }
}
impl Add for T {
    type Output = T;
    #[inline(always)]
    fn add(self, o: T) -> T {
        T(self.0 ^ o.0, self.1 ^ o.1)
    }
}
impl AddAssign for T {
    #[inline(always)]
    fn add_assign(&mut self, o: T) {
        *self = *self + o
    }
}
impl Mul for T {
    type Output = T;
    #[inline(always)]
    fn mul(self, o: T) -> T {
        let mut s = Sum::default();
        s.add(self, o);
        s.value()
    }
}
impl std::iter::Sum for T {
    fn sum<I: Iterator<Item = T>>(i: I) -> T {
        i.fold(T::ZERO, |a, b| a + b)
    }
}
/// An unreduced sum of products.
#[derive(Clone, Copy)]
pub struct Sum([__m128i; 3]);
impl Default for Sum {
    #[inline(always)]
    fn default() -> Sum {
        unsafe { Sum([_mm_setzero_si128(); 3]) }
    }
}
impl Sum {
    #[inline(always)]
    pub fn add(&mut self, a: T, b: T) {
        unsafe {
            let (a, b): (__m128i, __m128i) = (std::mem::transmute(a), std::mem::transmute(b));
            self.0[0] = _mm_xor_si128(self.0[0], _mm_clmulepi64_si128::<0>(a, b));
            self.0[1] = _mm_xor_si128(self.0[1], _mm_clmulepi64_si128::<0x11>(a, b));
            self.0[2] = _mm_ternarylogic_epi64::<0x96>(
                self.0[2],
                _mm_clmulepi64_si128::<1>(a, b),
                _mm_clmulepi64_si128::<0x10>(a, b),
            );
        }
    }
    #[inline(always)]
    pub fn value(self) -> T {
        unsafe {
            T(kred(_mm_xor_si128(self.0[0], kwide(kred(self.0[1]), DELTA))), kred(_mm_xor_si128(self.0[1], self.0[2])))
        }
    }
}
pub fn dot_t(a: &[T], b: &[T]) -> T {
    let mut s = Sum::default();
    for (x, y) in a.iter().zip(b) {
        s.add(*x, *y);
    }
    s.value()
}
/// The first n entries of eq(r, .), with the first coordinate on the low bit.
pub fn eq_t(r: &[T], n: usize) -> Vec<T> {
    let mut t = vec![T::ONE];
    for (i, x) in r.iter().enumerate().rev() {
        let mut u = Vec::with_capacity(2 * t.len());
        for e in &t {
            let p = *e * *x;
            u.extend([*e + p, p]);
        }
        u.truncate(n.div_ceil(1 << i));
        t = u;
    }
    t
}

type Map = Vec<[u128; 256]>;
fn apply(m: &Map, x: u128) -> u128 {
    x.to_le_bytes().iter().zip(m).fold(0, |s, (b, t)| s ^ t[*b as usize])
}
fn tables(col: &[u128]) -> Map {
    col.chunks(8)
        .map(|c| std::array::from_fn(|b| (0..8).filter(|i| b >> i & 1 == 1).fold(0, |s, i| s ^ c[i])))
        .collect()
}
/// The isomorphism and its inverse. Both fields are built by the steps s^2 + s = (product of the earlier s), which matches them up.
fn maps() -> &'static (Map, Map) {
    static M: OnceLock<(Map, Map)> = OnceLock::new();
    M.get_or_init(|| {
        let mut root = Solver::default();
        for i in 1..64 {
            root.add((kmul(1 << i, 1 << i) ^ 1 << i) as u128, 1 << i);
        }
        let (mut a, mut p) = (vec![1u64], vec![K::ONE]);
        for _ in 0..6 {
            let (s, g) = (root.solve(*a.last().unwrap() as u128).unwrap() as u64, artin_schreier(*p.last().unwrap()));
            for j in 0..a.len() {
                a.push(kmul(a[j], s));
                p.push(p[j] * g);
            }
        }
        let mut emb = Solver::default();
        for (x, y) in a.iter().zip(&p) {
            emb.add(*x as u128, y.0);
        }
        let x: Vec<K> = (0..64).map(|i| K(emb.solve(1 << i).unwrap())).collect();
        let t = artin_schreier(x[61]);
        let col: Vec<u128> = x.iter().map(|e| e.0).chain(x.iter().map(|e| (*e * t).0)).collect();
        let mut back = Solver::default();
        for (i, c) in col.iter().enumerate() {
            back.add(*c, 1 << i);
        }
        (tables(&col), tables(&(0..128).map(|i| back.solve(1 << i).unwrap()).collect::<Vec<_>>()))
    })
}

/// The values at Y^0..Y^4 of the linear map with values w at 1, Y, Y^2, where Y^3 = Y + 1.
#[inline(always)]
pub fn hankel(w: [T; 3]) -> [T; 5] {
    [w[0], w[1], w[2], w[0] + w[1], w[1] + w[2]]
}
/// A product in K[Y]/(Y^3 + Y + 1).
pub fn mul3(a: [T; 3], b: [T; 3]) -> [T; 3] {
    let mut c = [T::ZERO; 5];
    for u in 0..3 {
        for v in 0..3 {
            c[u + v] += a[u] * b[v];
        }
    }
    [c[0] + c[3], c[1] + c[3] + c[4], c[2] + c[4]]
}
pub fn lift(e: F) -> [T; 3] {
    e.0.map(|x| T(x, 0))
}

/// Eight words, and unreduced products of eight words.
pub type V = __m512i;
#[derive(Clone, Copy)]
pub struct Wide(V, V);
#[inline(always)]
pub fn zero() -> V {
    unsafe { _mm512_setzero_si512() }
}
#[inline(always)]
pub fn all(x: u64) -> V {
    unsafe { _mm512_set1_epi64(x as i64) }
}
#[inline(always)]
pub fn xor(a: V, b: V) -> V {
    unsafe { _mm512_xor_si512(a, b) }
}
impl Wide {
    #[inline(always)]
    pub fn new() -> Wide {
        Wide(zero(), zero())
    }
    #[inline(always)]
    pub fn add(&mut self, a: V, b: V) {
        unsafe {
            self.0 = xor(self.0, _mm512_clmulepi64_epi128::<0>(a, b));
            self.1 = xor(self.1, _mm512_clmulepi64_epi128::<0x11>(a, b));
        }
    }
    #[inline(always)]
    pub fn value(self) -> V {
        unsafe {
            let (lo, hi) = (_mm512_unpacklo_epi64(self.0, self.1), _mm512_unpackhi_epi64(self.0, self.1));
            let u = _mm512_ternarylogic_epi64::<0x96>(hi, _mm512_srli_epi64::<60>(hi), _mm512_srli_epi64::<61>(hi));
            let a = _mm512_ternarylogic_epi64::<0x96>(lo, u, _mm512_add_epi64(u, u));
            _mm512_ternarylogic_epi64::<0x96>(a, _mm512_slli_epi64::<3>(u), _mm512_slli_epi64::<4>(u))
        }
    }
}
/// Eight words or eight elements of K, one for each slot of a group.
pub trait Lanes: Copy + Send + Sync {
    type Acc: Copy;
    fn zero() -> Self;
    fn map(self, f: impl Fn(V) -> V) -> Self;
    fn xor(self, o: Self) -> Self;
    type Lin: Copy;
    fn lin() -> Self::Lin;
    /// s += k * self, for words k
    fn scale(self, k: V, s: &mut Self::Lin);
    fn lin_value(s: Self::Lin) -> Self;
    fn transposed(x: [Self; 8]) -> [Self; 8];
    fn acc() -> Self::Acc;
    /// s += self * b
    fn fma(self, b: T8, s: &mut Self::Acc);
    fn value(s: Self::Acc) -> T8;
}
#[derive(Clone, Copy)]
pub struct T8(pub V, pub V);
impl T8 {
    #[inline(always)]
    pub fn all(x: T) -> T8 {
        T8(all(x.0), all(x.1))
    }
    pub fn lanes(self) -> [T; 8] {
        let (a, b): ([u64; 8], [u64; 8]) = unsafe { (std::mem::transmute(self.0), std::mem::transmute(self.1)) };
        std::array::from_fn(|i| T(a[i], b[i]))
    }
}
impl Lanes for V {
    type Acc = [Wide; 2];
    #[inline(always)]
    fn zero() -> V {
        zero()
    }
    #[inline(always)]
    fn map(self, f: impl Fn(V) -> V) -> V {
        f(self)
    }
    #[inline(always)]
    fn xor(self, o: V) -> V {
        xor(self, o)
    }
    type Lin = Wide;
    #[inline(always)]
    fn lin() -> Wide {
        Wide::new()
    }
    #[inline(always)]
    fn scale(self, k: V, s: &mut Wide) {
        s.add(self, k)
    }
    #[inline(always)]
    fn lin_value(s: Wide) -> V {
        s.value()
    }
    #[inline(always)]
    fn transposed(x: [V; 8]) -> [V; 8] {
        transpose(x)
    }
    #[inline(always)]
    fn acc() -> [Wide; 2] {
        [Wide::new(); 2]
    }
    #[inline(always)]
    fn fma(self, b: T8, s: &mut [Wide; 2]) {
        s[0].add(self, b.0);
        s[1].add(self, b.1);
    }
    #[inline(always)]
    fn value(s: [Wide; 2]) -> T8 {
        T8(s[0].value(), s[1].value())
    }
}
impl Lanes for T8 {
    type Acc = [Wide; 3];
    #[inline(always)]
    fn zero() -> T8 {
        T8(zero(), zero())
    }
    #[inline(always)]
    fn map(self, f: impl Fn(V) -> V) -> T8 {
        T8(f(self.0), f(self.1))
    }
    #[inline(always)]
    fn xor(self, o: T8) -> T8 {
        T8(xor(self.0, o.0), xor(self.1, o.1))
    }
    type Lin = [Wide; 2];
    #[inline(always)]
    fn lin() -> [Wide; 2] {
        [Wide::new(); 2]
    }
    #[inline(always)]
    fn scale(self, k: V, s: &mut [Wide; 2]) {
        s[0].add(self.0, k);
        s[1].add(self.1, k);
    }
    #[inline(always)]
    fn lin_value(s: [Wide; 2]) -> T8 {
        T8(s[0].value(), s[1].value())
    }
    #[inline(always)]
    fn transposed(x: [T8; 8]) -> [T8; 8] {
        let (a, b) = (transpose(x.map(|y| y.0)), transpose(x.map(|y| y.1)));
        std::array::from_fn(|i| T8(a[i], b[i]))
    }
    #[inline(always)]
    fn acc() -> [Wide; 3] {
        [Wide::new(); 3]
    }
    #[inline(always)]
    fn fma(self, b: T8, s: &mut [Wide; 3]) {
        s[0].add(self.0, b.0);
        s[1].add(self.1, b.1);
        s[2].add(xor(self.0, self.1), xor(b.0, b.1));
    }
    #[inline(always)]
    fn value(s: [Wide; 3]) -> T8 {
        let (mut a, p) = (s[0], s[0].value());
        a.add(s[1].value(), all(DELTA));
        T8(a.value(), xor(p, s[2].value()))
    }
}
/// Transpose eight vectors of eight words.
#[inline(always)]
pub fn transpose(x: [V; 8]) -> [V; 8] {
    unsafe {
        let a: [V; 8] = std::array::from_fn(|i| {
            if i % 2 == 0 {
                _mm512_unpacklo_epi64(x[i], x[i + 1])
            } else {
                _mm512_unpackhi_epi64(x[i - 1], x[i])
            }
        });
        let b: [V; 8] = std::array::from_fn(|i| {
            let j = i / 4 * 4 + i % 2;
            if i & 2 == 0 {
                _mm512_shuffle_i64x2::<0x88>(a[j], a[j + 2])
            } else {
                _mm512_shuffle_i64x2::<0xdd>(a[j], a[j + 2])
            }
        });
        std::array::from_fn(|i| {
            if i < 4 {
                _mm512_shuffle_i64x2::<0x88>(b[i], b[i + 4])
            } else {
                _mm512_shuffle_i64x2::<0xdd>(b[i - 4], b[i])
            }
        })
    }
}
/// The difference of the lanes that differ in bit B of their number.
#[inline(always)]
pub fn diff<const B: usize>(x: V) -> V {
    unsafe {
        xor(
            x,
            match B {
                0 => _mm512_shuffle_epi32::<0x4e>(x),
                1 => _mm512_shuffle_i64x2::<0xb1>(x, x),
                _ => _mm512_shuffle_i64x2::<0x4e>(x, x),
            },
        )
    }
}

#[test]
fn isomorphism() {
    let (a, b) = (T(0x1234_5678_9abc_def1, 77), T(!0, 0xfedc_ba98_7654_3210));
    assert_eq!((a * b).k(), a.k() * b.k());
    assert_eq!(T::of(a.k()), a);
    let mut s = T8::acc();
    T8::all(a).fma(T8::all(b), &mut s);
    assert_eq!(T8::value(s).lanes()[5], a * b);
    let x: [[u64; 8]; 8] = std::array::from_fn(|i| std::array::from_fn(|j| (8 * i + j) as u64));
    let y: [[u64; 8]; 8] = unsafe { std::mem::transmute(transpose(std::mem::transmute(x))) };
    assert!((0..64).all(|i| x[i / 8][i % 8] == y[i % 8][i / 8]));
}
