//! The field of the outer proof's rounds, K\[Y\]/(Y^2 + X Y + 1) with 2^128 elements
//! (aggregate-proof-system.md, section 1), and the operations that the Keccak layers ask of a field.
use crate::E;
use crate::clmul::V;
use crate::clmul::hw;
use core::ops::Add;
use core::ops::AddAssign;
use core::ops::Mul;

/// A field over K in which the verifier computes.
pub trait Fe:
    Copy + PartialEq + core::fmt::Debug + Add<Output = Self> + AddAssign + Mul<Output = Self>
{
    const ZERO: Self;
    const ONE: Self;
    /// Words of an element.
    const ED: usize;
    fn sq(self) -> Self;
    /// The element with exactly these coordinates, lowest first.
    fn from_words(w: &[u64]) -> Self;
    /// Coordinate t.
    fn coord(self, t: usize) -> u64;
    /// The product with an element of K.
    fn mul_k(self, k: u64) -> Self;
}

/// The element a0 + a1 Y.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(transparent)]
pub struct S2(pub [u64; 2]);

/// A sum of products before its reduction: the terms of 1, Y and Y^2.
#[derive(Clone, Copy)]
pub(crate) struct Wide2([V; 3]);

/// Runs a product with the instruction if it is there, and otherwise a copy in software.
macro_rules! pick {
    (($($a:ident: $t:ty),*), $f:ident) => {{
        #[inline(never)]
        fn slow($($a: $t),*) -> Wide2 {
            Wide2::$f::<false>($($a),*)
        }
        if hw() { Wide2::$f::<true>($($a),*) } else { slow($($a),*) }
    }};
}

impl Wide2 {
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn zero() -> Self {
        Self([V::zero(); 3])
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn product<const HW: bool>(a: S2, b: S2) -> Self {
        let (a, b) = (a.lanes(), b.lanes());
        let cross = a.mul::<HW, 0x01>(b).xor(a.mul::<HW, 0x10>(b));
        Self([a.mul::<HW, 0x00>(b), cross, a.mul::<HW, 0x11>(b)])
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn square<const HW: bool>(a: S2) -> Self {
        let a = a.lanes();
        Self([a.mul::<HW, 0x00>(a), V::zero(), a.mul::<HW, 0x11>(a)])
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn scaled<const HW: bool>(a: S2, k: u64) -> Self {
        let (a, k) = (a.lanes(), V::new(k, 0));
        Self([a.mul::<HW, 0x00>(k), a.mul::<HW, 0x01>(k), V::zero()])
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn add(&mut self, o: Self) {
        self.0 = [self.0[0].xor(o.0[0]), self.0[1].xor(o.0[1]), self.0[2].xor(o.0[2])]
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn add_mul(&mut self, a: S2, b: S2) {
        self.add(pick!((a: S2, b: S2), product))
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn add_mul_k(&mut self, a: S2, k: u64) {
        self.add(pick!((a: S2, k: u64), scaled))
    }
    /// Y^2 = X Y + 1. Products of words have degree below 127, so the factor X fits.
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn reduce(self) -> S2 {
        let [low, cross, high] = self.0;
        S2(low.xor(high).reduce(cross.xor(high.times_x())).get())
    }
}

impl S2 {
    pub const ZERO: Self = Self([0, 0]);
    pub const ONE: Self = Self([1, 0]);
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn lanes(self) -> V {
        V::new(self.0[0], self.0[1])
    }
}

impl Add for S2 {
    type Output = Self;
    #[inline]
    fn add(self, o: Self) -> Self {
        Self([self.0[0] ^ o.0[0], self.0[1] ^ o.0[1]])
    }
}
impl AddAssign for S2 {
    #[inline]
    fn add_assign(&mut self, o: Self) {
        *self = *self + o
    }
}
impl Mul for S2 {
    type Output = Self;
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn mul(self, b: Self) -> Self {
        let a = self;
        pick!((a: S2, b: S2), product).reduce()
    }
}

impl Fe for S2 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    const ED: usize = 2;
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn sq(self) -> Self {
        let a = self;
        pick!((a: S2), square).reduce()
    }
    fn from_words(w: &[u64]) -> Self {
        debug_assert_eq!(w.len(), 2, "from_words: words");
        Self([if w.is_empty() { 0 } else { w[0] }, if w.len() < 2 { 0 } else { w[1] }])
    }
    #[inline]
    fn coord(self, t: usize) -> u64 {
        self.0[t]
    }
    #[cfg_attr(debug_assertions, inline)]
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn mul_k(self, k: u64) -> Self {
        let a = self;
        pick!((a: S2, k: u64), scaled).reduce()
    }
}

impl<const D: usize> Fe for E<D> {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    const ED: usize = D;
    #[inline]
    fn sq(self) -> Self {
        Self::sq(self)
    }
    fn from_words(w: &[u64]) -> Self {
        Self::join(w)
    }
    #[inline]
    fn coord(self, t: usize) -> u64 {
        self.0[t]
    }
    #[inline]
    fn mul_k(self, k: u64) -> Self {
        Self::mul_k(self, k)
    }
}
