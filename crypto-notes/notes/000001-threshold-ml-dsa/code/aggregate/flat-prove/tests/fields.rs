//! The verifier's field E, its eq tables and its Cantor basis agree with those of the engine.
include!("kit/name.rs");

use engine::boolean::field as theirs;
use flat_prove::writer::from_engine;
use flat_prove::writer::to_engine;
use flat_verify::e;
use flat_verify::e::E;
use std::array::from_fn;

/// A SplitMix64 generator of reproducible test words.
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
fn e_equals_the_engine() {
    let mut r = Random(1);
    for _ in 0..200 {
        let (x, y, k) = (E(from_fn(|_| r.word())), E(from_fn(|_| r.word())), r.word());
        let (a, b) = (to_engine(x), to_engine(y));
        assert_eq!((x * y, x.sq(), x.inv()), (from_engine(a * b), from_engine(a * a), from_engine(a.inv())));
        assert_ne!(x * y, from_engine(a * (b + theirs::E::ONE)));
        assert_eq!(x.mul_k(k), from_engine(a * theirs::K(k)))
    }
    let p: Vec<E> = (0..5).map(|_| E(from_fn(|_| r.word()))).collect();
    let table = theirs::eq_table(&p.iter().map(|x| to_engine(*x)).collect::<Vec<_>>());
    assert_eq!(e::eq_table(&p), table.into_iter().map(from_engine).collect::<Vec<_>>());
    assert_eq!(e::CANTOR, theirs::BASES.cantor.map(|k| k.0))
}
