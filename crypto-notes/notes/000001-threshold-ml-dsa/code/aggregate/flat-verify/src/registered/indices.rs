//! Sums over the set indices and over the slots in use.
//! They give the term sum_(j<s) eq(xs, j) eq(xz[6..], i_j) of be0 and be0', sel~ at a point, and eq at one slot.
//! See moraine-flat-registered.md, section 3, step 9, and moraine-flat.md, section 2.
use crate::fp::Fp;
use crate::fq::F;

#[cfg(any(test, not(feature = "vector")))]
mod plain;
#[cfg(not(feature = "vector"))]
pub use plain::{digest, ring};
#[cfg(feature = "vector")]
mod quick;

/// The sum over slots j of eq(slot, j) eq(index, i_j) over F. The indices rise, and the points have 5 to 15 coordinates.
#[cfg(feature = "vector")]
pub fn ring(slot: &[F], index: &[F], indices: &[usize]) -> F {
    quick::ring::<crate::words::Best>(slot, index, indices)
}
/// The same sum over F'.
#[cfg(feature = "vector")]
pub fn digest(slot: &[Fp], index: &[Fp], indices: &[usize]) -> Fp {
    quick::digest::<crate::words::Best>(slot, index, indices)
}

/// eq(point, j), which is zero from j = 2^len on, where len is the count of coordinates, below 32.
pub fn eq_at(point: &[Fp], j: usize) -> Fp {
    if j >> point.len() != 0 {
        return Fp::ZERO;
    }
    let mut product = Fp::ONE;
    for k in 0..point.len() {
        product = product * if j >> k & 1 == 1 { point[k] } else { Fp::ONE - point[k] }
    }
    product
}

/// sel~(point), the sum of eq(point, j) over j below s, for s at most 2^len and len below 32.
pub fn below(point: &[F], s: usize) -> F {
    // At s = 2^len the sum covers every j, and the weights of eq sum to 1.
    if s >> point.len() != 0 {
        return F::ONE;
    }
    // After bit k, sum covers the values of bits 0 to k that lie below those of s.
    let mut sum = F::ZERO;
    for k in 0..point.len() {
        let x = point[k];
        sum = if s >> k & 1 == 1 { F::ONE - x + x * sum } else { sum - x * sum }
    }
    sum
}

#[cfg(test)]
mod tests;
