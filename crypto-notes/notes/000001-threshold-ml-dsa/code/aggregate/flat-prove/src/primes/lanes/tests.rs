//! Tests of the eight-lane arithmetic modulo p and of its number-theoretic transform, against the scalar code.

use super::*;

/// A small generator of test values.
struct Random(u64);
impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}
#[test]
fn lanes_equal_the_scalar_field() {
    let (top, mut sum, mut twice) = (sp(P - 1), Sum::of(sp(P - 1)), Sum::zero());
    for _ in 0..1 << 10 {
        sum.add(top, shift(top));
        sum.add(top, shift(top));
        twice.add(vadd(top, top), shift(top))
    }
    assert_eq!([words(sum.reduce()), words(twice.reduce())], [[(1 << 11) - 1; 8], [1 << 11; 8]]);
    let mut r = Random(4);
    for round in 0..100 {
        let mut draw = || from_fn(|_| Fp(from_fn(|_| if round == 0 { P - 1 } else { r.word() % P })));
        let (a, b, x): ([Fp; 8], [Fp; 8], [Fp; 8]) = (draw(), draw(), draw());
        let gather = |v: &[Fp; 8]| Fp8(from_fn(|t| lanes(from_fn(|l| v[l].0[t]))));
        let (u, v, w) = (gather(&a), gather(&b), gather(&x).shift());
        assert_eq!(u.mul(&w).scatter(), from_fn(|l| a[l] * x[l]));
        assert_eq!(u.fold(v, &w).scatter(), from_fn(|l| a[l] + x[l] * (b[l] - a[l])));
        assert_eq!(u.times_x().scatter(), map(a, Fp::times_x));
        assert_ne!(u.mul(&w).scatter(), from_fn(|l| a[l] * (x[l] + Fp::ONE)));
    }
}
/// The transform gives odd powers of the root in bit-reversed order, and the reverse steps restore the input.
#[test]
fn the_transform_evaluates() {
    let mut r = Random(5);
    let a: Vec<V> = (0..RING)
        .map(|i| lanes(from_fn(|l| if l == 0 { P - 1 } else { (r.word() % P) >> (i % 2) })))
        .collect();
    let plain = |v: &[V]| v.iter().map(|x| words(*x)).collect::<Vec<_>>();
    let mut b = a.clone();
    transform(&mut b);
    for i in [0, 1, 1234, RING - 1] {
        let at = |e: u64| {
            from_fn(|l| plain(&a).iter().rev().fold(0, |s, x| fp::addp(fp::mulp(s, power(ROOT, e)), x[l])))
        };
        let e = 2 * ((i as u16).reverse_bits() >> 4) as u64 + 1;
        assert_eq!(words(b[i]), at(e));
        assert_ne!(words(b[i]), at(e + 2));
    }
    transposed(&mut b);
    mirror(&mut b);
    assert_eq!(plain(&b), plain(&a));
    mirror(&mut b);
    transform(&mut b);
    transposed(&mut b);
    assert_eq!(plain(&b), plain(&a));
}
