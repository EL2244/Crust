//! The constants of the Boolean half, computed from their definitions.
use super::*;
use crate::e::CANTOR;
use crate::e::mul_k as times;

fn power(a: u64, e: u32) -> u64 {
    (0..e).fold(1, |x, _| times(x, a))
}
fn inverse(a: u64) -> u64 {
    E::from_k(a).inv().0[0]
}
fn f8(v: usize) -> u64 {
    (0..8).filter(|i| v >> i & 1 == 1).fold(0, |s, i| s ^ power(ALPHA, i))
}
fn tw(y: usize) -> u64 {
    times(power(CANTOR[8], y as u32 % 2), power(CANTOR[16], y as u32 / 2))
}

#[test]
fn the_root_is_the_least_in_the_span() {
    let span = |m: usize| (0..8).filter(|i| m >> i & 1 == 1).fold(0, |s, i| s ^ CANTOR[i]);
    let root = |g: &u64| power(*g, 8) ^ power(*g, 4) ^ power(*g, 3) ^ *g ^ 1 == 0;
    assert_eq!((0..256).map(span).filter(root).min(), Some(ALPHA));
    assert_eq!(times(R0, CANTOR[32] ^ 1), CANTOR[32])
}
#[test]
fn the_weights_meet_their_definitions() {
    let g = |k: usize| power(ALPHA, k as u32);
    assert_eq!(ZK_LOW, [tw(0), tw(1), tw(2), tw(3), f8(0x20) ^ times(f8(0x08), tw(1))]);
    assert_eq!(ZK_HIGH, core::array::from_fn(|i| times(tw(i / 4), f8(1 << (2 * (i % 4))))));
    assert_eq!(DELTA, core::array::from_fn(|k| times(g(5), inverse(times(g(k), g((k + 2) % 5))))));
    for i in 0..25 {
        let (k, zk) = (i % 5, ZK_LOW[i / 5]);
        let square = if k == 1 { times(DELTA[1], DELTA[1]) } else { 0 };
        assert_eq!(WB0[i], times(zk, g(k) ^ g((k + 3) % 5) ^ square));
        assert_eq!(WO[i], times(zk, g(k)))
    }
    assert_eq!(RC, aggregate_hash::keccak::RC);
    assert!((0..26).all(|i| public_lane(i) == 32 * ((i + 8) / 17) + (i + 8) % 17))
}
#[test]
fn the_skip_domain_meets_its_definition() {
    let at = |k: usize, z: usize| STEP[..k].iter().fold(f8(z), |x, step| times(*step, times(x, x) ^ x));
    for k in 0..6 {
        assert_eq!(at(k + 1, 2 << k), 1);
        assert!((0..64 >> k).all(|h| what(k, h) == at(k, h << (k + 1))))
    }
}
