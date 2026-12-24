//! Products in E on eight lanes: each limb of eight elements is one vector, and the kernels multiply by
//! carry-less products of 64-bit words. E is K[Y]/(Y^4 + Y^3 + (X + 1) Y + 1) of four limbs in a build with
//! the feature wide (four), and K[Y]/(Y^3 + Y + 1) of three limbs in the others (three), K being
//! GF(2)[X]/(X^64 + X^4 + X^3 + X + 1).

use crate::boolean::field::E;

use crate::boolean::simd::*;

/// The limbs of an element of E, 64 bits each.
pub const ED: usize = E::BITS / 64;

#[cfg(feature = "wide")]
pub use four::*;
#[cfg(not(feature = "wide"))]
pub use three::*;
/// The carry-less products of the low words of each pair of 64-bit lanes of a and b.
#[inline(always)]
pub(crate) fn cl0(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x00>(a, b)
}
/// The carry-less products of the high words of each pair of 64-bit lanes of a and b.
#[inline(always)]
pub(crate) fn cl1(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x11>(a, b)
}
#[cfg(feature = "wide")]
mod four;
#[cfg(not(feature = "wide"))]
mod three;
