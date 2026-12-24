//! The fields of aggregate-proof-system.md, section 1.
//!
//! K is `GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`, one word. E depends on the build. It is
//! `E_4 = K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1)` with the feature `wide` and without `small`, and
//! `E_2 = K[Y]/(Y^2 + X Y + 1)` with `small` and without `wide`. Otherwise it is the cubic field `K[Y]/(Y^3 + Y + 1)`,
//! which serves the registered flat form at category 1 and the Keccak layers near category 3
//! (two-layer-variants.md, section 2). An element is its limbs in K, lowest first.
use aggregate_simd::isa::*;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;
use core::ops::MulAssign;

/// Words of an element of E.
pub const ED: usize = if cfg!(feature = "wide") { 4 } else { 3 } - cfg!(feature = "small") as usize;

/// The carry-less product of two words: a polynomial of degree at most 126.
#[inline(always)]
pub fn clmul(a: u64, b: u64) -> u128 {
    // SAFETY: the intrinsic is a safe wrapper; __m128i and u128 have one size, and every bit pattern is a u128.
    unsafe {
        let r = _mm_clmulepi64_si128::<0>(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64));
        core::mem::transmute::<__m128i, u128>(r)
    }
}

/// Reduces a polynomial of degree at most 127 modulo X^64 + X^4 + X^3 + X + 1.
#[inline(always)]
pub fn reduce(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let t = hi ^ (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    lo ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4)
}

/// The product in K.
#[inline(always)]
pub fn kmul(a: u64, b: u64) -> u64 {
    reduce(clmul(a, b))
}
/// The product with X in K.
#[inline(always)]
pub fn kmul_x(a: u64) -> u64 {
    (a << 1) ^ ((a >> 63).wrapping_neg() & 0x1b)
}
/// The square in K.
#[inline(always)]
pub fn ksq(a: u64) -> u64 {
    kmul(a, a)
}
/// a^(2^k) in K.
pub fn kpow2k(mut a: u64, k: usize) -> u64 {
    for _ in 0..k {
        a = ksq(a);
    }
    a
}
/// The inverse in K; zero maps to zero.
pub fn kinv(a: u64) -> u64 {
    let (mut r, mut s) = (1u64, a);
    for _ in 1..64 {
        s = ksq(s);
        r = kmul(r, s);
    }
    r
}
/// The square root in K: a^(2^63).
pub fn ksqrt(a: u64) -> u64 {
    kpow2k(a, 63)
}

/// An element of E.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
#[repr(C)]
pub struct E(pub [u64; ED]);

impl E {
    /// Zero.
    pub const ZERO: Self = Self([0; ED]);
    /// One.
    pub const ONE: Self = Self::from_k(1);
    /// The basis element Y^i.
    pub const fn basis(i: usize) -> Self {
        let mut a = [0u64; ED];
        a[i] = 1;
        Self(a)
    }
    /// An element of K as an element of E.
    #[inline(always)]
    pub const fn from_k(k: u64) -> Self {
        let mut a = [0u64; ED];
        a[0] = k;
        Self(a)
    }
    /// Whether the element is zero.
    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        self.0.iter().fold(0, |a, b| a | b) == 0
    }
    /// Whether the element lies in K.
    #[inline(always)]
    pub fn is_k(&self) -> bool {
        self.0[1..].iter().fold(0, |a, b| a | b) == 0
    }
    /// The product with an element of K.
    #[inline(always)]
    pub fn mul_k(self, k: u64) -> Self {
        Self(crate::outer::arr::map(self.0, |a| kmul(a, k)))
    }
    /// The product with Y.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn mul_y(self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        Self([a3, a0 ^ a3 ^ kmul_x(a3), a1, a2 ^ a3])
    }
    /// The product with its limbs left unreduced, of degree at most 127 each; sums of such products reduce once.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> [u128; ED] {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (self.0, o.0);
        let kar = |x0: u64, x1: u64, y0: u64, y1: u64| {
            let (p, q) = (clmul(x0, y0), clmul(x1, y1));
            [p, clmul(x0 ^ x1, y0 ^ y1) ^ p ^ q, q]
        };
        let (l, h, m) = (kar(a0, a1, b0, b1), kar(a2, a3, b2, b3), kar(a0 ^ a2, a1 ^ a3, b0 ^ b2, b1 ^ b3));
        let (c2, c3, c4) = (l[2] ^ m[0] ^ l[0] ^ h[0], m[1] ^ l[1] ^ h[1], m[2] ^ l[2] ^ h[2] ^ h[0]);
        let (c5, c6) = (h[1], h[2]);
        let (t, u) = (c5 ^ c6, c4 ^ c5 ^ c6);
        [l[0] ^ u, l[1] ^ c4 ^ (u << 1), c2 ^ c5 ^ (t << 1), c3 ^ c4 ^ c5 ^ (c6 << 1)]
    }
    /// The square.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let s = crate::outer::arr::map(self.0, |a| clmul(a, a));
        let (u, x) = (s[2] ^ s[3], s[3] << 1);
        Self::from_wide([s[0] ^ u, s[2] ^ (u << 1), s[1] ^ x, s[2] ^ x])
    }
    /// The inverse, through the norms to GF(2^128) and to K; zero maps to zero.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    pub fn inv(self) -> Self {
        static CONJ: std::sync::OnceLock<[[E; ED]; 2]> = std::sync::OnceLock::new();
        let f =
            CONJ.get_or_init(|| [64, 128].map(|k| crate::outer::arr::from_fn(|i| Self::basis(i).frob(k))));
        let conj = |x: Self, m: &[Self; ED]| (0..ED).map(|i| m[i].mul_k(x.0[i])).sum::<Self>();
        let t = conj(self, &f[1]);
        let n = self * t;
        let n1 = conj(n, &f[0]);
        (t * n1).mul_k(kinv((n * n1).0[0]))
    }
    /// The product with its limbs left unreduced: (a0 b0 + a1 b1) + (m + a0 b0 + a1 b1 + X a1 b1) Y with m = (a0 +
    /// a1)(b0 + b1). X times an unreduced product still fits 128 bits.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> [u128; ED] {
        let ([a0, a1], [b0, b1]) = (self.0, o.0);
        let (p0, p1, m) = (clmul(a0, b0), clmul(a1, b1), clmul(a0 ^ a1, b0 ^ b1));
        [p0 ^ p1, m ^ p0 ^ p1 ^ (p1 << 1)]
    }
    /// The square.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let (s0, s1) = (ksq(self.0[0]), ksq(self.0[1]));
        Self([s0 ^ s1, kmul_x(s1)])
    }
    /// The inverse: the conjugate over K sends Y to Y + X. Zero maps to zero.
    #[cfg(all(feature = "small", not(feature = "wide")))]
    pub fn inv(self) -> Self {
        let c = Self([self.0[0] ^ kmul_x(self.0[1]), self.0[1]]);
        c.mul_k(kinv((self * c).0[0]))
    }
    /// The product with Y.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn mul_y(self) -> Self {
        Self([self.0[2], self.0[0] ^ self.0[2], self.0[1]])
    }
    /// The product with its limbs left unreduced; sums of such products reduce once.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn mul_wide(self, o: Self) -> [u128; ED] {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = o.0;
        let (p0, p1, p2) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2));
        let c1 = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
        let c2 = clmul(a0 ^ a2, b0 ^ b2) ^ p0 ^ p2 ^ p1;
        let c3 = clmul(a1 ^ a2, b1 ^ b2) ^ p1 ^ p2;
        [p0 ^ c3, c1 ^ c3 ^ p2, c2 ^ p2]
    }
    /// Reduces unreduced limbs.
    #[inline(always)]
    pub fn from_wide(w: [u128; ED]) -> Self {
        Self(crate::outer::arr::map(w, reduce))
    }
    /// The square.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    #[inline(always)]
    pub fn sq(self) -> Self {
        let (s0, s1, s2) = (ksq(self.0[0]), ksq(self.0[1]), ksq(self.0[2]));
        Self([s0, s2, s1 ^ s2])
    }
    /// x^(2^k).
    pub fn frob(mut self, k: usize) -> Self {
        for _ in 0..k {
            self = self.sq();
        }
        self
    }
    /// The square root.
    pub fn sqrt(self) -> Self {
        self.frob(64 * ED - 1)
    }
    /// The inverse: x -> x^(2^64) fixes K and sends Y to Y^2. Zero maps to zero.
    #[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
    pub fn inv(self) -> Self {
        let conj = |x: Self| Self([x.0[0], x.0[2], x.0[1] ^ x.0[2]]);
        let c1 = conj(self);
        let c2 = conj(c1);
        let t = c1 * c2;
        let n = (self * t).0[0];
        t.mul_k(kinv(n))
    }
    /// x^e.
    pub fn pow(self, mut e: u64) -> Self {
        let (mut r, mut b) = (Self::ONE, self);
        while e > 0 {
            if e & 1 == 1 {
                r *= b;
            }
            b = b.sq();
            e >>= 1;
        }
        r
    }
}
impl Add for E {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(crate::outer::arr::from_fn(|i| self.0[i] ^ o.0[i]))
    }
}
impl AddAssign for E {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o;
    }
}
impl Mul for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        Self::from_wide(self.mul_wide(o))
    }
}
impl MulAssign for E {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o;
    }
}
impl core::iter::Sum for E {
    fn sum<I: Iterator<Item = Self>>(it: I) -> Self {
        it.fold(Self::ZERO, |a, b| a + b)
    }
}

/// eq for one coordinate: 1 + a + b.
#[inline(always)]
pub fn eq1(a: E, b: E) -> E {
    E::ONE + a + b
}
/// eq(a, b), the product of 1 + a_i + b_i.
pub fn eq_eval(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ONE, |p, (&x, &y)| p * eq1(x, y))
}
/// The table of eq(r, i) for i < 2^len(r); bit k of i pairs with `r[k]`.
pub fn eq_table(r: &[E]) -> Vec<E> {
    let mut t = Vec::with_capacity(1 << r.len());
    t.push(E::ONE);
    for &x in r {
        let n = t.len();
        for i in 0..n {
            let hi = t[i] * x;
            t.push(hi);
            t[i] += hi;
        }
    }
    t
}
/// The multilinear extension of v at r; bit k of an index pairs with `r[k]`.
pub fn mle_eval(v: &[E], r: &[E]) -> E {
    assert_eq!(v.len(), 1 << r.len());
    let mut a = v.to_vec();
    for &x in r.iter().rev() {
        let h = a.len() / 2;
        for i in 0..h {
            a[i] = a[i] + x * (a[i] + a[i + h]);
        }
        a.truncate(h);
    }
    a[0]
}

/// The Cantor basis of K (aggregate-proof-system.md, section 1): cb_0 = 1 and cb_(i-1) = cb_i^2 + cb_i.
pub fn cantor_basis() -> [u64; 64] {
    let mut b = [0u64; 64];
    b[0] = 1;
    for i in 1..64 {
        b[i] = solve_quadratic(b[i - 1]);
    }
    b
}
/// A root of x^2 + x = c. Panics if there is none.
pub fn solve_quadratic(c: u64) -> u64 {
    let mut rows: Vec<(u64, u64)> = (0..64).map(|i| (ksq(1 << i) ^ (1 << i), 1u64 << i)).collect();
    let (mut c, mut x) = (c, 0u64);
    for bit in (0..64).rev() {
        if let Some(p) = rows.iter().position(|r| r.0 >> bit & 1 == 1) {
            let piv = rows.swap_remove(p);
            for r in rows.iter_mut() {
                if r.0 >> bit & 1 == 1 {
                    r.0 ^= piv.0;
                    r.1 ^= piv.1;
                }
            }
            if c >> bit & 1 == 1 {
                c ^= piv.0;
                x ^= piv.1;
            }
        }
    }
    assert_eq!(c, 0, "no root");
    x
}

/// phi(g^i) for i < 8: phi embeds the AES field in K at the least root of the AES polynomial in the span of cb_0 to
/// cb_7.
pub fn gf8_embedding() -> [u64; 8] {
    let c = cantor_basis();
    let mut best: Option<u64> = None;
    for m in 2u32..256 {
        let x = (0..8).filter(|i| m >> i & 1 == 1).fold(0, |a, i| a ^ c[i]);
        let (x2, x4) = (ksq(x), ksq(ksq(x)));
        if ksq(x4) ^ x4 ^ kmul(x2, x) ^ x ^ 1 == 0 {
            best = Some(best.map_or(x, |b| b.min(x)));
        }
    }
    let g = best.expect("root");
    let mut p = [1u64; 8];
    for i in 1..8 {
        p[i] = kmul(p[i - 1], g);
    }
    p
}
/// phi(b): the sum of `emb[i]` over the set bits i of b.
pub fn phi8(emb: &[u64; 8], b: u8) -> u64 {
    (0..8).filter(|i| b >> i & 1 == 1).fold(0, |a, i| a ^ emb[i])
}

/// One step of SplitMix64.
fn splitmix64(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

/// The points at which a system checks its own tables, drawn from a seed made of its key.
///
/// The checks catch mistakes in this code, so the points need no secrecy. Never a source of keys, nonces or challenges.
pub struct CheckRng(u64);
impl CheckRng {
    /// Starts from a seed.
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }
    /// The next element.
    pub fn e(&mut self) -> E {
        E(crate::outer::arr::from_fn(|_| splitmix64(&mut self.0)))
    }
    /// The next n elements.
    pub fn es(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.e()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The product in K from its definition: shifts of a, each reduced by X^64 = X^4 + X^3 + X + 1.
    fn kmul_plain(mut a: u64, b: u64) -> u64 {
        let mut r = 0;
        for i in 0..64 {
            if b >> i & 1 == 1 {
                r ^= a
            }
            a = (a << 1) ^ if a >> 63 == 1 { 0x1b } else { 0 };
        }
        r
    }

    #[test]
    fn products_in_k() {
        let mut rng = CheckRng::new(1);
        for _ in 0..200 {
            let (a, b) = (rng.e().0[0], rng.e().0[0]);
            assert_eq!(kmul(a, b), kmul_plain(a, b));
            assert_eq!(kmul_x(a), kmul_plain(a, 2));
            assert_eq!(kmul(a, kinv(a)), 1);
            assert_eq!(ksq(ksqrt(a)), a);
        }
    }

    /// The Cantor basis of aggregate-proof-system.md, sections 1 and 11.
    #[test]
    fn cantor_basis_known_answers() {
        let cb = cantor_basis();
        assert_eq!((cb[1], cb[8], cb[63]), (0x19c9369f278adc02, 0x4087b8cbb37a32ec, 0x9dc338f8399031b4));
        for i in 1..64 {
            assert_eq!(ksq(cb[i]) ^ cb[i], cb[i - 1])
        }
    }

    #[test]
    fn field_e() {
        let mut rng = CheckRng::new(2);
        for _ in 0..50 {
            let (a, b, c) = (rng.e(), rng.e(), rng.e());
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a.sq(), a * a);
            assert_eq!(a * a.inv(), E::ONE);
            assert_eq!(a.frob(64 * ED), a);
            assert_eq!(a.sqrt().sq(), a);
            assert_eq!(a.mul_k(b.0[0]), a * E::from_k(b.0[0]));
        }
    }
}
