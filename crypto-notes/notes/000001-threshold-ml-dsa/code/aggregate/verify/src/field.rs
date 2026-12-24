//! The fields of the outer proof (aggregate-proof-system.md, section 1). K is GF(2^64) as a word. E is
//! K\[Y\]/(Y^4 + Y^3 + (X + 1) Y + 1) for D = 4, and K\[Y\]/(Y^3 + Y + 1) for D = 3.
//!
//! The parameter HW lets a loop test for the carry-less instruction once. It is true only after clmul::hw()
//! has returned true, so the default build takes only the branches for false.
use crate::clmul::V;
use crate::clmul::hw;
use crate::clmul::soft;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;
use core::ops::MulAssign;

/// Runs a function with the instruction if it is there, and otherwise a copy in software.
macro_rules! pick {
    (($($a:ident: $t:ty),*) -> $r:ty, $d:expr, $f:ident) => {{
        #[inline(never)]
        fn slow<const D: usize>($($a: $t),*) -> $r {
            $f::<false, D>($($a),*)
        }
        if hw() { $f::<true, $d>($($a),*) } else { slow::<$d>($($a),*) }
    }};
}

/// The product in K, for constants.
pub const fn kmul_const(a: u64, b: u64) -> u64 {
    let (lo, hi) = soft(a, b);
    let h = hi ^ hi >> 63 ^ hi >> 61 ^ hi >> 60;
    lo ^ h ^ h << 1 ^ h << 3 ^ h << 4
}
/// The product in K.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub fn kmul(a: u64, b: u64) -> u64 {
    if hw() {
        let p = V::new(a, 0).mul::<true, 0>(V::new(b, 0));
        p.reduce_one::<true>().get()[0]
    } else {
        kmul_slow(a, b)
    }
}
#[inline(never)]
fn kmul_slow(a: u64, b: u64) -> u64 {
    kmul_const(a, b)
}
/// The product with X in K.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub const fn kmul_x(a: u64) -> u64 {
    a << 1 ^ ((a >> 63).wrapping_neg() & 0x1b)
}

/// An element, by its coordinates in the basis 1, Y, Y^2 and so on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct E<const D: usize>(pub [u64; D]);
/// A sum of products before its reduction.
#[derive(Clone, Copy)]
pub struct Wide<const D: usize> {
    c: [V; 7],
}

#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
fn halves<const D: usize>(a: E<D>) -> (V, V) {
    (V::new(a.0[0], a.0[1]), V::new(a.0[2], if D == 4 { a.0[D - 1] } else { 0 }))
}
/// The product of two pairs of words: three multiplications in software, four with the instruction.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
fn kara<const HW: bool>(a: V, b: V) -> [V; 3] {
    let (lo, hi) = (a.mul::<HW, 0x00>(b), a.mul::<HW, 0x11>(b));
    let mid = if HW {
        a.mul::<HW, 0x01>(b).xor(a.mul::<HW, 0x10>(b))
    } else {
        a.xor(a.his(a)).mul::<HW, 0>(b.xor(b.his(b))).xor(lo).xor(hi)
    };
    [lo, mid, hi]
}
/// The product before its reduction.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn wide<const HW: bool, const D: usize>(a: E<D>, b: E<D>) -> Wide<D> {
    let ((a0, a1), (b0, b1), z) = (halves(a), halves(b), V::zero());
    if D == 3 {
        let (p0, p1, p2) = (a0.mul::<HW, 0x00>(b0), a0.mul::<HW, 0x11>(b0), a1.mul::<HW, 0x00>(b1));
        let (s, t) = (a0.xor(a1.los(a1)), b0.xor(b1.los(b1)));
        let (p02, p12) = (s.mul::<HW, 0x00>(t), s.mul::<HW, 0x11>(t));
        let p01 = s.xor(s.his(s)).mul::<HW, 0x00>(t.xor(t.his(t)));
        let q = p0.xor(p1);
        let c = [q.xor(p2).xor(p12), p0.xor(p01).xor(p12), q.xor(p02), z, z, z, z];
        Wide { c }
    } else {
        let (l, h, m) = (kara::<HW>(a0, b0), kara::<HW>(a1, b1), kara::<HW>(a0.xor(a1), b0.xor(b1)));
        let t = l[2].xor(h[0]);
        let c =
            [l[0], l[1], m[0].xor(l[0]).xor(t), m[1].xor(l[1]).xor(h[1]), m[2].xor(h[2]).xor(t), h[1], h[2]];
        Wide { c }
    }
}
/// The product with an element of K before its reduction.
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn wide_k<const HW: bool, const D: usize>(a: E<D>, k: u64) -> Wide<D> {
    let ((a0, a1), k, z) = (halves(a), V::new(k, 0), V::zero());
    let c = [
        a0.mul::<HW, 0>(k),
        a0.mul::<HW, 1>(k),
        a1.mul::<HW, 0>(k),
        if D == 4 { a1.mul::<HW, 1>(k) } else { z },
        z,
        z,
        z,
    ];
    Wide { c }
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
fn wide_sq<const HW: bool, const D: usize>(a: E<D>) -> Wide<D> {
    let ((a0, a1), z) = (halves(a), V::zero());
    let (p0, p1, p2) = (a0.mul::<HW, 0x00>(a0), a0.mul::<HW, 0x11>(a0), a1.mul::<HW, 0x00>(a1));
    if D == 3 {
        Wide { c: [p0, p2, p1.xor(p2), z, z, z, z] }
    } else {
        Wide { c: [p0, z, p1, z, p2, z, a1.mul::<HW, 0x11>(a1)] }
    }
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn mul<const HW: bool, const D: usize>(a: E<D>, b: E<D>) -> E<D> {
    wide::<HW, D>(a, b).reduce_with::<HW>()
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn mul_k<const HW: bool, const D: usize>(a: E<D>, k: u64) -> E<D> {
    wide_k::<HW, D>(a, k).reduce_low::<HW>()
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
pub(crate) fn sq<const HW: bool, const D: usize>(a: E<D>) -> E<D> {
    wide_sq::<HW, D>(a).reduce_with::<HW>()
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
fn dot<const HW: bool, const D: usize>(a: &[E<D>], b: &[E<D>]) -> E<D> {
    let mut s = Wide::zero();
    for i in 0..a.len().min(b.len()) {
        s += wide::<HW, D>(a[i], b[i])
    }
    s.reduce_with::<HW>()
}
#[cfg_attr(debug_assertions, inline)]
#[cfg_attr(not(debug_assertions), inline(always))]
fn dot_k<const HW: bool, const D: usize>(a: &[E<D>], k: &[u64]) -> E<D> {
    let mut s = Wide::zero();
    for i in 0..a.len().min(k.len()) {
        s += wide_k::<HW, D>(a[i], k[i])
    }
    s.reduce_low::<HW>()
}

impl<const D: usize> Wide<D> {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn zero() -> Self {
        Self { c: [V::zero(); 7] }
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn add_mul(&mut self, a: E<D>, b: E<D>) {
        *self += a.mul_wide(b)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn add_mul_k(&mut self, a: E<D>, k: u64) {
        *self += a.mul_k_wide(k)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn add_e(&mut self, a: E<D>) {
        for i in 0..D {
            self.c[i] = self.c[i].xor(V::new(a.0[i], 0))
        }
    }
    /// Reduces a sum with no power of Y from D on.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn reduce_low<const HW: bool>(self) -> E<D> {
        let [a, b] = self.c[0].reduce(self.c[1]).get();
        let [c, d] = if D == 3 { self.c[2].reduce_one::<HW>() } else { self.c[2].reduce(self.c[3]) }.get();
        E::from_words(a, b, c, d)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn reduce(self) -> E<D> {
        if hw() { self.reduce_with::<true>() } else { self.reduce_with::<false>() }
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn reduce_with<const HW: bool>(self) -> E<D> {
        if D == 3 {
            return self.reduce_low::<HW>();
        }
        // Y^4 = Y^3 + (X + 1) Y + 1 from the top. Products have degree below 127, so the factor X fits.
        let c = self.c;
        let c5 = c[5].xor(c[6]);
        let c4 = c[4].xor(c5);
        let lo = c[0].xor(c4).reduce(c[1].xor(c[4]).xor(c4.times_x()));
        let (c2, c3) = (c[2].xor(c[5]).xor(c5.times_x()), c[3].xor(c[4]).xor(c[5]).xor(c[6].times_x()));
        let hi = if HW { c2.reduce_one::<HW>().los(c3.reduce_one::<HW>()) } else { c2.reduce(c3) };
        let ([a, b], [c, d]) = (lo.get(), hi.get());
        E::from_words(a, b, c, d)
    }
}
impl<const D: usize> Add for Wide<D> {
    type Output = Self;
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn add(mut self, o: Self) -> Self {
        for i in 0..if D == 3 { 3 } else { 7 } {
            self.c[i] = self.c[i].xor(o.c[i])
        }
        self
    }
}
impl<const D: usize> AddAssign for Wide<D> {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}

impl<const D: usize> E<D> {
    pub const ZERO: Self = {
        assert!(D == 3 || D == 4);
        Self([0; D])
    };
    pub const ONE: Self = Self::from_k(1);
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub const fn from_k(k: u64) -> Self {
        let mut r = Self::ZERO;
        r.0[0] = k;
        r
    }
    /// The element with exactly these D coordinates.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn join(w: &[u64]) -> Self {
        debug_assert_eq!(w.len(), D, "join: words");
        let mut r = [0u64; D];
        for i in 0..D {
            if i < w.len() {
                r[i] = w[i]
            }
        }
        Self(r)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn from_words(a: u64, b: u64, c: u64, d: u64) -> Self {
        let mut r = [0u64; D];
        r[0] = a;
        r[1] = b;
        r[2] = c;
        if D == 4 {
            r[D - 1] = d
        }
        Self(r)
    }
    /// Y^i for i below D.
    pub const fn basis(i: usize) -> Self {
        let mut r = Self::ZERO;
        r.0[i] = 1;
        r
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn is_zero(self) -> bool {
        self == Self::ZERO
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn mul_wide(self, b: Self) -> Wide<D> {
        let a = self;
        pick!((a: E<D>, b: E<D>) -> Wide<D>, D, wide)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn mul_k_wide(self, k: u64) -> Wide<D> {
        let a = self;
        pick!((a: E<D>, k: u64) -> Wide<D>, D, wide_k)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn mul_k(self, k: u64) -> Self {
        let a = self;
        pick!((a: E<D>, k: u64) -> E<D>, D, mul_k)
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn sq(self) -> Self {
        let a = self;
        pick!((a: E<D>) -> E<D>, D, sq)
    }
    /// The product with Y.
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub fn mul_y(self) -> Self {
        let (a, t) = (self.0, self.0[D - 1]);
        let mut r: [u64; D] = core::array::from_fn(|i| if i == 0 { t } else { a[i - 1] });
        if D == 3 {
            r[1] ^= t
        } else {
            r[1] ^= t ^ kmul_x(t);
            r[D - 1] ^= t
        }
        Self(r)
    }
    /// self^(2^n).
    pub fn sq_n(self, n: usize) -> Self {
        (0..n).fold(self, |x, _| x.sq())
    }
    /// The inverse. Zero maps to zero.
    pub fn inv(self) -> Self {
        // r = self^(2^n - 1), along the bits of 64 D - 1.
        let (t, mut r, mut n) = (64 * D - 1, self, 1);
        for b in (0..t.ilog2()).rev() {
            r = r.sq_n(n) * r;
            n *= 2;
            if t >> b & 1 == 1 {
                r = r.sq() * self;
                n += 1
            }
        }
        r.sq()
    }
    /// The sum of a_i b_i over lists of equal length.
    #[inline]
    pub fn dot(a: &[Self], b: &[Self]) -> Self {
        debug_assert_eq!(a.len(), b.len(), "dot: lengths");
        pick!((a: &[E<D>], b: &[E<D>]) -> E<D>, D, dot)
    }
    /// The sum of a_i k_i for k_i in K, over the length of k.
    #[inline]
    pub fn dot_k(a: &[Self], k: &[u64]) -> Self {
        debug_assert!(a.len() >= k.len(), "dot_k: lengths");
        pick!((a: &[E<D>], k: &[u64]) -> E<D>, D, dot_k)
    }
}
impl<const D: usize> Add for E<D> {
    type Output = Self;
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    #[expect(clippy::suspicious_arithmetic_impl, reason = "addition in a field of characteristic 2 is XOR")]
    fn add(self, o: Self) -> Self {
        let mut r = self.0;
        for i in 0..D {
            r[i] ^= o.0[i]
        }
        Self(r)
    }
}
impl<const D: usize> Mul for E<D> {
    type Output = Self;
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn mul(self, b: Self) -> Self {
        let a = self;
        pick!((a: E<D>, b: E<D>) -> E<D>, D, mul)
    }
}
impl<const D: usize> AddAssign for E<D> {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl<const D: usize> MulAssign for E<D> {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o
    }
}
impl<const D: usize> core::iter::Sum for E<D> {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        let mut s = Self::ZERO;
        for x in i {
            s += x
        }
        s
    }
}
impl<const D: usize> core::iter::Product for E<D> {
    fn product<I: Iterator<Item = Self>>(i: I) -> Self {
        let mut p = Self::ONE;
        for x in i {
            p *= x
        }
        p
    }
}

/// scale times eq(r, i), for each i below 2^len(r).
pub fn eq_table<const D: usize>(r: &[E<D>], scale: E<D>) -> Vec<E<D>> {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn fill<const HW: bool, const D: usize>(r: &[E<D>], t: &mut [E<D>]) {
        for k in 0..r.len() {
            let (x, half) = (r[k], 1 << k);
            for i in 0..half {
                let high = mul::<HW, D>(t[i], x);
                t[i] += high;
                t[half + i] = high
            }
        }
    }
    let mut v = vec![E::ZERO; 1 << r.len()];
    v[0] = scale;
    let t = &mut v[..];
    pick!((r: &[E<D>], t: &mut [E<D>]) -> (), D, fill);
    v
}
/// eq(a, b), the product of 1 + a_i + b_i.
pub fn eq<const D: usize>(a: &[E<D>], b: &[E<D>]) -> E<D> {
    debug_assert_eq!(a.len(), b.len(), "eq: lengths");
    let mut p = E::ONE;
    for i in 0..a.len().min(b.len()) {
        p *= E::ONE + a[i] + b[i]
    }
    p
}
/// eq(r, i) for an integer i below 2^len(r).
pub fn eq_at<const D: usize>(r: &[E<D>], i: usize) -> E<D> {
    debug_assert!(r.len() >= usize::BITS as usize || i >> r.len() == 0, "eq_at: index");
    let mut p = E::ONE;
    for k in 0..r.len() {
        p *= if i >> k & 1 == 1 { r[k] } else { E::ONE + r[k] }
    }
    p
}
/// The n entries t, t^2, t^4 and so on.
pub fn pow_point<const D: usize>(mut t: E<D>, n: usize) -> Vec<E<D>> {
    (0..n)
        .map(|_| {
            let x = t;
            t = t.sq();
            x
        })
        .collect()
}

#[cfg(test)]
pub(crate) mod tests;
