//! Tests the bits and exponents of the places against moraine-flat-registered.md, section 3.

use super::*;
use flat_verify::link::bases::Prime;

/// A deterministic source of test words and of elements of F and F'.
struct Draw(u64);
impl Draw {
    /// Steps the generator and returns one mixed word.
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        self.0 ^ self.0 >> 29
    }
    /// Draws an element of F from fresh words, as a challenge is drawn.
    fn f(&mut self) -> F {
        F::from_draw(&from_fn(|_| self.word()))
    }
    /// Draws an element of F' from coordinates of 41 bits.
    fn fp(&mut self) -> Fp {
        Fp::from_words(&from_fn(|_| self.word() >> 23))
    }
}
#[test]
fn parts_and_exponents_follow_the_text() {
    let (tree, mut d) = (Tree { n: 6, r: 4, top: 68, slots: 1 }, Draw(21));
    let e = tree.log_places();
    let (ring, digest): (Vec<F>, Vec<Fp>) =
        ((0..e).map(|_| d.f()).collect(), (0..e).map(|_| d.fp()).collect());
    let weights = Weights { entries: (d.f(), d.fp()), records: (d.f(), d.fp()) };
    let places = Places::new(tree, &ring, &digest, &weights);
    let parts = [(&places.entries, 0, weights.entries), (&places.records, LOG_NODE_ENTRIES, weights.records)];
    let mut past_the_modulus = 0;
    for (blocks, from, weight) in parts {
        let (ring_side, digest_side) = blocks.sides();
        let bits = ring_side.parts.iter().chain(&digest_side.parts);
        assert!(bits.clone().map(|p| p.plane).eq(0..412));
        for p in bits {
            let g = if p.plane < 207 { p.segment } else { fq::DEGREE + p.segment };
            assert_eq!(bit(g, p.weight.trailing_zeros() as usize), Some(p.plane))
        }
        let (xs, ys) = (fq::eq_table(&ring[from..e]), fp::eq_table(&digest[from..e]));
        for x in 0..1 << (e - from) {
            let lane = |c: &[[u64; 8]], t: usize| c[t][x % 8];
            let fa = weight.0 * xs[x];
            for (v, list) in ring_side.exponents.iter().enumerate() {
                let c = &list[x / 8].0;
                past_the_modulus += (0..fq::DEGREE).filter(|t| lane(c, *t) >= u64::from(fq::Q)).count();
                assert_eq!(F::of(from_fn(|t| lane(c, t))), F::power_of_x(v) * fa)
            }
            for (m, list) in digest_side.exponents.iter().enumerate() {
                let (v, digit) = (m / 3, m % 3);
                let c = &list[x / 8].0;
                let block = (weight.1 * ys[x]).scale(1 << (14 * digit));
                let power = Fp(from_fn(|t| u64::from(t == v)));
                assert_eq!(Fp::of(from_fn(|t| lane(c, t))), power * block)
            }
        }
    }
    assert!(past_the_modulus > 0);
}
