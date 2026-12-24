//! Tests of the prime fields and of the trees' schedule.
use super::claims::schedule;
use super::fq::*;

/// An element with spread coordinates.
fn element<const M: u32>(seed: u64) -> G<M> {
    G(core::array::from_fn(|i| ((seed + 1).pow(3) * 2_654_435_761 + 977 * (i as u64).pow(5)) as u32 % M))
}
fn products_are_schoolbook<const M: u32>() {
    for seed in 0..20 {
        let (a, b) = if seed == 0 {
            (G([M - 1; DF]), G([M - 1; DF]))
        } else {
            (element::<M>(seed), element(seed + 50))
        };
        let mut want = [0u64; DF];
        for i in 0..DF {
            for j in 0..DF {
                let wrap = if i + j < DF { 1 } else { 2 };
                want[(i + j) % DF] += wrap * (a.0[i] as u64 * b.0[j] as u64 % M as u64)
            }
        }
        assert_eq!(a * b, G::from_ints(&want));
        assert_eq!(a.mul_x(4), a * G(core::array::from_fn(|i| (i == 4) as u32)));
        assert_eq!(a - b + b, a);
    }
}
#[test]
fn products_in_both_fields() {
    products_are_schoolbook::<Q>();
    products_are_schoolbook::<P2>()
}
#[test]
fn two_is_no_cube_and_the_generators_generate() {
    for (m, g) in PRIMES.into_iter().zip(GENS) {
        assert!((m - 1) % 9 % 3 == 0 && powm(2, (m as u64 - 1) / 3, m) != 1);
        let factors = (2..2000).filter(|p| (m - 1) % p == 0 && (2..*p).all(|d| p % d != 0));
        factors.for_each(|p| assert_ne!(powm(g, ((m - 1) / p) as u64, m), 1));
        assert_eq!(mulm(invm(12_345, m), 12_345, m), 1)
    }
    assert_eq!(powq(ZETA, 256), Q - 1)
}
#[test]
fn one_binary_layer_at_most() {
    assert_eq!((schedule(5), schedule(4)), (vec![1, 2, 2], vec![2, 2]))
}
