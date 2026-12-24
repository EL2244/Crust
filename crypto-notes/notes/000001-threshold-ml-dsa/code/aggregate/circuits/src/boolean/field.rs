//! The fields of the Boolean half: `K`, its extension `E`, and the AES field of bytes. `K` and the Cantor
//! basis are those of specs/aggregate-proof-system.md, section 1. With the feature `wide`, `E` is `E_4`, of
//! degree 4 over `K`. Without it, `E` has degree 3 over `K`, as in the registered flat form at category 1
//! (specs/moraine-flat.md, section 2). `BASES` also holds the embedding `f8` of bytes and `t1`, `t2`, `t3`
//! of specs/aggregate-inner-proof.md, section 8.
use aggregate_simd::isa::*;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;
use core::ops::MulAssign;
use std::sync::LazyLock;

/// The product in the AES field: bytes modulo `x^8 + x^4 + x^3 + x + 1`.
pub const fn f8_mul(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0u8;
    while b != 0 {
        if b & 1 != 0 {
            r ^= a;
        }
        a = (a << 1) ^ (if a & 0x80 != 0 { 0x1b } else { 0 });
        b >>= 1;
    }
    r
}
/// The power `a^e` in the AES field.
pub const fn f8_pow(a: u8, mut e: u32) -> u8 {
    let (mut r, mut x) = (1u8, a);
    while e != 0 {
        if e & 1 != 0 {
            r = f8_mul(r, x);
        }
        x = f8_mul(x, x);
        e >>= 1;
    }
    r
}
/// The inverse in the AES field, as `a^254`; zero maps to zero.
pub const fn f8_inv(a: u8) -> u8 {
    f8_pow(a, 254)
}
/// The square root in the AES field, as `a^128`.
pub const fn f8_sqrt(a: u8) -> u8 {
    f8_pow(a, 128)
}

/// The carry-less product of two words, a polynomial of degree at most 126.
#[inline(always)]
fn clmul(a: u64, b: u64) -> u128 {
    // SAFETY: `__m128i` and `u128` both have 16 bytes, and every bit pattern is a valid value of each.
    // The intrinsics of `aggregate_simd::isa` have no other duty for the caller.
    unsafe {
        core::mem::transmute(_mm_clmulepi64_si128::<0>(
            _mm_cvtsi64_si128(a as i64),
            _mm_cvtsi64_si128(b as i64),
        ))
    }
}
#[inline(always)]
/// Reduces a carry-less product modulo `X^64 + X^4 + X^3 + X + 1`.
pub fn reduce128(p: u128) -> u64 {
    let (lo, hi) = (p as u64, (p >> 64) as u64);
    // `t` also folds in the bits that the shifts below push past `X^63`.
    let t = hi ^ (hi >> 63) ^ (hi >> 61) ^ (hi >> 60);
    lo ^ t ^ (t << 1) ^ (t << 3) ^ (t << 4)
}

/// An element of `K`: bit `i` of the word is the coefficient of `X^i`.
#[derive(Copy, Clone, Default, PartialEq, Eq, Debug, Hash)]
#[repr(transparent)]
pub struct K(pub u64);
impl Add for K {
    type Output = Self;
    #[inline(always)]
    #[expect(clippy::suspicious_arithmetic_impl, reason = "addition in a field of characteristic 2 is XOR")]
    fn add(self, o: Self) -> Self {
        Self(self.0 ^ o.0)
    }
}
impl AddAssign for K {
    #[inline(always)]
    #[expect(clippy::suspicious_op_assign_impl, reason = "addition in a field of characteristic 2 is XOR")]
    fn add_assign(&mut self, o: Self) {
        self.0 ^= o.0
    }
}
impl Mul for K {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        Self(reduce128(clmul(self.0, o.0)))
    }
}
impl MulAssign for K {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o
    }
}
impl K {
    /// The zero of `K`.
    pub const ZERO: Self = Self(0);
    /// The one of `K`.
    pub const ONE: Self = Self(1);
    /// The square of the element.
    #[inline(always)]
    pub fn sqr(self) -> Self {
        self * self
    }
    /// The power `e` of the element.
    pub fn pow(self, mut e: u64) -> Self {
        let (mut r, mut x) = (Self::ONE, self);
        while e != 0 {
            if e & 1 != 0 {
                r *= x;
            }
            x = x.sqr();
            e >>= 1;
        }
        r
    }
    /// The power `2^64 - 2`: the inverse, and zero for zero.
    pub fn inv(self) -> Self {
        self.pow(u64::MAX - 1)
    }
}

/// The degree of `E` over `K`, and so its count of limbs: 4 with the feature `wide`, else 3.
pub const ED: usize = if cfg!(feature = "wide") { 4 } else { 3 };
/// The round-error target of the inner proof, in bits: the inner target of `crate::outer::ledger`.
#[cfg(feature = "wide")]
pub const TARGET_BITS: f64 = crate::outer::ledger::INNER_TARGET;
/// An element of `E`: its `ED` limbs over `K` in the basis 1, `Y`, `Y^2` and so on, lowest first.
///
/// With the feature `wide`, `Y` has the polynomial `Y^4 + Y^3 + (X + 1) Y + 1`; without it, `Y^3 + Y + 1`.
#[derive(Copy, Clone, Default, PartialEq, Eq, Debug, Hash)]
#[repr(C)]
pub struct E(pub [u64; ED]);
impl Add for E {
    type Output = Self;
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(crate::boolean::arr::from_fn(|l| self.0[l] ^ o.0[l]))
    }
}
impl AddAssign for E {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl Mul for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        EAcc::prod(self, o).reduce()
    }
}
impl MulAssign for E {
    #[inline(always)]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o
    }
}
impl Mul<K> for E {
    type Output = Self;
    #[inline(always)]
    fn mul(self, o: K) -> Self {
        Self(crate::boolean::arr::map(self.0, |l| reduce128(clmul(l, o.0))))
    }
}
impl From<K> for E {
    #[inline(always)]
    fn from(k: K) -> Self {
        let mut e = Self::ZERO;
        e.0[0] = k.0;
        e
    }
}
impl core::iter::Sum for E {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ZERO, |a, b| a + b)
    }
}
impl core::iter::Product for E {
    fn product<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Self::ONE, |a, b| a * b)
    }
}

/// A sum of products in `E` before reduction modulo the polynomial of `K`.
///
/// It has `ED` coefficients of 128 bits, already reduced modulo the polynomial of `Y`.
#[derive(Copy, Clone, Default)]
pub struct EAcc(pub [u128; ED]);
impl EAcc {
    /// The product of `a` and `b`, reduced modulo the polynomial of `Y` but not modulo that of `K`.
    #[cfg(feature = "wide")]
    #[inline(always)]
    pub fn prod(a: E, b: E) -> Self {
        let [a0, a1, a2, a3] = a.0;
        let [b0, b1, b2, b3] = b.0;
        let (p0, p1, p2, p3) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2), clmul(a3, b3));
        let (l1, h1) = (clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1, clmul(a2 ^ a3, b2 ^ b3) ^ p2 ^ p3);
        let (m0, m2) = (clmul(a0 ^ a2, b0 ^ b2), clmul(a1 ^ a3, b1 ^ b3));
        let m1 = clmul(a0 ^ a1 ^ a2 ^ a3, b0 ^ b1 ^ b2 ^ b3) ^ m0 ^ m2;
        Self::fold([p0, l1, p1 ^ m0 ^ p0 ^ p2, m1 ^ l1 ^ h1, m2 ^ p1 ^ p3 ^ p2, h1, p3])
    }
    /// Reduces the coefficients of `Y^0` to `Y^6` by `Y^4 = Y^3 + (X + 1) Y + 1`.
    ///
    /// Each coefficient has degree at most 126 in `X`, so one shift for the factor `X` stays within 128 bits.
    #[cfg(feature = "wide")]
    #[inline(always)]
    fn fold(c: [u128; 7]) -> Self {
        let (t, u) = (c[5] ^ c[6], c[4] ^ c[5] ^ c[6]);
        Self([c[0] ^ u, c[1] ^ c[4] ^ u << 1, c[2] ^ c[5] ^ t << 1, c[3] ^ c[4] ^ c[5] ^ c[6] << 1])
    }
    /// The product of `a` and `b`, reduced modulo the polynomial of `Y` but not modulo that of `K`.
    #[cfg(not(feature = "wide"))]
    #[inline(always)]
    pub fn prod(a: E, b: E) -> Self {
        let [a0, a1, a2] = a.0;
        let [b0, b1, b2] = b.0;
        let (p0, p1, p2) = (clmul(a0, b0), clmul(a1, b1), clmul(a2, b2));
        let c1 = clmul(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
        let c2 = clmul(a0 ^ a2, b0 ^ b2) ^ p0 ^ p1 ^ p2;
        let c3 = clmul(a1 ^ a2, b1 ^ b2) ^ p1 ^ p2;
        // Y^3 = Y + 1 and Y^4 = Y^2 + Y.
        Self([p0 ^ c3, c1 ^ c3 ^ p2, c2 ^ p2])
    }
    /// Adds the product of `a` and `b` to the sum.
    #[inline(always)]
    pub fn add_prod(&mut self, a: E, b: E) {
        let p = Self::prod(a, b);
        for i in 0..ED {
            self.0[i] ^= p.0[i];
        }
    }
    /// Adds the product of `a` and the element `b` of `K` to the sum.
    #[inline(always)]
    pub fn add_prod_k(&mut self, a: E, b: K) {
        for i in 0..ED {
            self.0[i] ^= clmul(a.0[i], b.0);
        }
    }
    /// Reduces each coefficient modulo the polynomial of `K`.
    #[inline(always)]
    pub fn reduce(self) -> E {
        E(crate::boolean::arr::map(self.0, reduce128))
    }
}
impl E {
    /// The zero of `E`.
    pub const ZERO: Self = Self([0; ED]);
    /// The one of `E`.
    pub const ONE: Self = {
        let mut a = [0; ED];
        a[0] = 1;
        Self(a)
    };
    /// The generator `Y` of `E` over `K`.
    pub const Y: Self = {
        let mut a = [0; ED];
        a[1] = 1;
        Self(a)
    };
    /// The count of bits of an element.
    pub const BITS: usize = 64 * ED;
    /// The count of bytes of an element.
    pub const BYTES: usize = 8 * ED;
    /// The square of the element.
    #[cfg(feature = "wide")]
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        EAcc::fold([clmul(a0, a0), 0, clmul(a1, a1), 0, clmul(a2, a2), 0, clmul(a3, a3)]).reduce()
    }
    /// The square of the element.
    #[cfg(not(feature = "wide"))]
    #[inline(always)]
    pub fn sqr(self) -> Self {
        let [a0, a1, a2] = self.0;
        let (p0, p1, p2) = (clmul(a0, a0), clmul(a1, a1), clmul(a2, a2));
        Self([reduce128(p0), reduce128(p2), reduce128(p1 ^ p2)])
    }
    /// The power `2^k`, that is, `k` squarings, with `k` taken modulo `BITS`.
    pub fn frob(self, k: usize) -> Self {
        let mut x = self;
        for _ in 0..k % Self::BITS {
            x = x.sqr();
        }
        x
    }
    /// The inverse, through the norm to `K`; zero maps to zero.
    ///
    /// With `t` the product of the conjugates `x^(2^(64 k))` for `0 < k < ED`, the norm `x t` lies in `K`.
    pub fn inv(self) -> Self {
        let mut a = self.frob64();
        let mut t = a;
        for _ in 2..ED {
            a = a.frob64();
            t *= a;
        }
        let n = self * t;
        debug_assert!(n.0[1..].iter().all(|l| *l == 0));
        t * K(n.0[0]).inv()
    }
    /// The power `2^64`. It fixes `K`, so it is determined by the images of the powers of `Y`, computed once.
    #[cfg(feature = "wide")]
    pub fn frob64(self) -> Self {
        static IMG: LazyLock<[E; ED]> = LazyLock::new(|| {
            let y = E::Y.frob(64);
            crate::boolean::arr::from_fn(|l| y.pow(l as u64))
        });
        let mut a = EAcc::default();
        for l in 0..ED {
            a.add_prod_k(IMG[l], K(self.0[l]));
        }
        a.reduce()
    }
    /// The power `2^64`. It fixes `K` and sends `Y` to `Y^2`, since `Y` lies in the field of 8 elements.
    #[cfg(not(feature = "wide"))]
    #[inline(always)]
    pub fn frob64(self) -> Self {
        let [a0, a1, a2] = self.0;
        Self([a0, a2, a1 ^ a2])
    }
    /// Whether the element is zero.
    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        *self == Self::ZERO
    }
    /// `f8(a)` of specs/aggregate-inner-proof.md, section 8, as an element of `E`.
    pub fn from_f8(a: u8) -> Self {
        Self::from(f8_to_k(a))
    }
    /// The power `e` of the element.
    pub fn pow(self, mut e: u64) -> Self {
        let (mut r, mut x) = (Self::ONE, self);
        while e != 0 {
            if e & 1 != 0 {
                r *= x;
            }
            x = x.sqr();
            e >>= 1;
        }
        r
    }
}
/// `eq` in one variable: `1 + a + b`.
#[inline(always)]
pub fn eq1(a: E, b: E) -> E {
    E::ONE + a + b
}
/// `eq(a, b)`, the product over `k` of `1 + a_k + b_k`, for two points of one length.
pub fn eq_eval(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| eq1(*x, *y)).product()
}
/// `eq(r, x)` for an integer `x`: bit `k` of `x` pairs with coordinate `k` of `r`.
pub fn eq_at(r: &[E], x: usize) -> E {
    r.iter().enumerate().map(|(k, v)| if (x >> k) & 1 == 1 { *v } else { E::ONE + *v }).product()
}
/// The table of `scale eq(r, x)` for `x` below 2 to the length of `r`, with bit `k` of `x` paired with
/// coordinate `k` of `r`.
pub fn eq_table_scaled(r: &[E], scale: E) -> Vec<E> {
    let mut t = vec![E::ZERO; 1 << r.len()];
    t[0] = scale;
    for (k, v) in r.iter().enumerate() {
        let h = 1 << k;
        for x in 0..h {
            let hi = t[x] * *v;
            t[x + h] = hi;
            t[x] += hi;
        }
    }
    t
}
/// The table of `eq(r, x)` for `x` below 2 to the length of `r`.
pub fn eq_table(r: &[E]) -> Vec<E> {
    eq_table_scaled(r, E::ONE)
}

/// The fixed elements of `K`: the Cantor basis, the embedding of bytes and the tower basis.
pub struct Bases {
    /// The Cantor basis `cb_0..cb_63`: `cb_0 = 1` and `cb_i^2 + cb_i = cb_(i-1)`, with bit 0 clear for
    /// `i > 0`.
    pub cantor: [K; 64],
    /// `f8[v]` is `f8(v)`: the sum of `al^i` over the set bits `i` of the byte `v`.
    pub f8: [K; 256],
    /// `tower[8 s + b]` is `al^b` times `t1`, `t2`, `t3` for the set bits 0, 1, 2 of `s`.
    ///
    /// So `tower[8 s]` is `tw(s)` for `s < 4`.
    pub tower: [K; 64],
    /// The byte tables of `phi`.
    phi: Vec<[u64; 256]>,
    /// The byte tables of `phi_inv`.
    phi_inv: Vec<[u64; 256]>,
}
/// Solves `sum_i x_i cols[i] = rhs` over GF(2) and returns one solution as the bits of a word, or `None`.
pub fn solve_f2(cols: &[u64; 64], rhs: u64) -> Option<u64> {
    let mut basis: Vec<(u64, u64)> = vec![];
    for (i, c) in cols.iter().enumerate() {
        let (mut v, mut t) = (*c, 1u64 << i);
        for (bv, bt) in &basis {
            if v ^ bv < v {
                v ^= bv;
                t ^= bt;
            }
        }
        if v != 0 {
            basis.push((v, t));
            basis.sort_by_key(|b| core::cmp::Reverse(b.0));
        }
    }
    let (mut v, mut t) = (rhs, 0u64);
    for (bv, bt) in &basis {
        if v ^ bv < v {
            v ^= bv;
            t ^= bt;
        }
    }
    (v == 0).then_some(t)
}
/// For each byte position `s < 8`, the table over bytes `x` of the sum of `cols[8 s + b]` over set bits `b`.
fn byte_tables(cols: &[u64; 64]) -> Vec<[u64; 256]> {
    (0..8)
        .map(|s| {
            let mut t = [0u64; 256];
            for x in 1..256usize {
                t[x] = t[x & (x - 1)] ^ cols[8 * s + x.trailing_zeros() as usize];
            }
            t
        })
        .collect()
}
/// The fixed elements of `K`, computed once on first use.
pub static BASES: LazyLock<Bases> = LazyLock::new(|| {
    let cols: [u64; 64] = crate::boolean::arr::from_fn(|i| {
        let x = K(1 << i);
        (x.sqr() + x).0
    });
    let mut cantor = [K::ONE; 64];
    for i in 1..64 {
        let s = solve_f2(&cols, cantor[i - 1].0).expect("Cantor step");
        // The two roots differ in bit 0, and the root with bit 0 clear is kept.
        cantor[i] = K(s & !1);
    }
    let span = |m: usize| (0..8).fold(K::ZERO, |a, i| if (m >> i) & 1 == 1 { a + cantor[i] } else { a });
    // `al` is the root of the AES polynomial in the span of `cb_0..cb_7` with the least word.
    let a = (2..256)
        .map(span)
        .filter(|g| g.pow(8) + g.pow(4) + g.pow(3) + *g + K::ONE == K::ZERO)
        .min_by_key(|g| g.0)
        .expect("AES root");
    let mut f8 = [K::ZERO; 256];
    for x in 1..256usize {
        f8[x] = f8[x & (x - 1)] + a.pow(x.trailing_zeros() as u64);
    }
    let t = [cantor[8], cantor[16], cantor[32]];
    let tower: [K; 64] = crate::boolean::arr::from_fn(|i| {
        let s = i >> 3;
        let mut v = f8[1 << (i & 7)];
        for k in 0..3 {
            if (s >> k) & 1 == 1 {
                v *= t[k];
            }
        }
        v
    });
    let fw: [u64; 64] = crate::boolean::arr::from_fn(|i| tower[i].0);
    let bw: [u64; 64] =
        crate::boolean::arr::from_fn(|i| solve_f2(&fw, 1 << i).expect("tower basis is a basis"));
    Bases { cantor, f8, tower, phi: byte_tables(&fw), phi_inv: byte_tables(&bw) }
});
/// `f8(a)` as an element of `K`.
#[inline]
pub fn f8_to_k(a: u8) -> K {
    BASES.f8[a as usize]
}
/// Maps a word in the tower basis to `K`: the sum of `tower[s]` over the set bits `s` of `w`.
#[inline]
pub fn phi(w: u64) -> K {
    let t = &BASES.phi;
    K((0..8).fold(0, |a, s| a ^ t[s][((w >> (8 * s)) & 255) as usize]))
}
/// The inverse of `phi`.
#[inline]
pub fn phi_inv(k: K) -> u64 {
    let t = &BASES.phi_inv;
    (0..8).fold(0, |a, s| a ^ t[s][((k.0 >> (8 * s)) & 255) as usize])
}
/// `cm(m)` of specs/aggregate-proof-system.md, section 1: the sum of `cb_i` over the set bits `i` of `m`.
pub fn omega(mut m: u64) -> K {
    let c = &BASES.cantor;
    let mut r = K::ZERO;
    while m != 0 {
        r += c[m.trailing_zeros() as usize];
        m &= m - 1;
    }
    r
}
