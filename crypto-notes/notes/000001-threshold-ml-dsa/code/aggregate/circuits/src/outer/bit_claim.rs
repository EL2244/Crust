//! What the ring switch leaves and shares with the prover (moraine-tree.md, section 2, step 2).
use crate::outer::field::*;
use aggregate_simd::isa::*;

use std::sync::OnceLock;

/// Challenges of the switch. Challenge j serves the Horner steps 32 j + 1 to 32 j + 32.
pub const RS_CHALS: usize = 2;

/// The claim sum_y A(y) W(y) = target that the switch leaves for the opening, with A(y) the switch's map of eq(rho, y).
#[derive(Clone, Debug)]
pub struct BitClaim<V> {
    /// The point of the bit claims.
    pub rho: Vec<V>,
    /// The switch's challenges.
    pub c: Vec<V>,
    /// The claimed sum.
    pub target: V,
}

/// The square root in K: the even bits stay, and the odd bits are multiplied by the root of X.
fn ksqrt_fast(a: u64) -> u64 {
    static SX: OnceLock<u64> = OnceLock::new();
    _pext_u64(a, 0x5555555555555555) ^ kmul(_pext_u64(a, 0xaaaaaaaaaaaaaaaa), *SX.get_or_init(|| ksqrt(2)))
}
/// The square root in the cubic field. Squaring sends the limbs (s0, s1, s2) to (s0^2, s2^2, s1^2 + s2^2); this undoes
/// it.
#[cfg(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide"))))]
pub fn sqrt_fast(a: E) -> E {
    E([ksqrt_fast(a.0[0]), ksqrt_fast(a.0[1] ^ a.0[2]), ksqrt_fast(a.0[1])])
}
/// The square root in E: the roots of the limbs, spread over the powers of the root of Y.
#[cfg(not(any(all(feature = "small", feature = "wide"), not(any(feature = "small", feature = "wide")))))]
#[expect(
    clippy::needless_range_loop,
    reason = "i's parity and half choose the limb of even or odd that s[i] goes to"
)]
pub fn sqrt_fast(a: E) -> E {
    static ROOT_Y: OnceLock<E> = OnceLock::new();
    let s = crate::outer::arr::map(a.0, ksqrt_fast);
    let (mut even, mut odd) = (E::ZERO, E::ZERO);
    for i in 0..ED {
        if i % 2 == 0 { even.0[i / 2] = s[i] } else { odd.0[i / 2] = s[i] }
    }
    even + *ROOT_Y.get_or_init(|| E::basis(1).sqrt()) * odd
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn square_roots() {
        let mut rng = CheckRng::new(4);
        for _ in 0..50 {
            let a = rng.e();
            assert_eq!(sqrt_fast(a).sq(), a);
        }
    }
}
