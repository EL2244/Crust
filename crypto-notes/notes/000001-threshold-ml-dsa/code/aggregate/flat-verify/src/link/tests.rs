//! The plain and the quick kernels of the link give the same values.
use super::*;
use crate::pins::Form;
use crate::run::Serial;
use core::array::from_fn;

struct Random(u64);
impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn es(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| E(from_fn(|_| self.word()))).collect()
    }
    fn fs(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| F::from_draw(&from_fn(|_| self.word()))).collect()
    }
    fn fps(&mut self, n: usize) -> Vec<Fp> {
        (0..n).map(|_| Fp::from_words(&from_fn(|_| self.word()))).collect()
    }
}

#[test]
fn the_twins_agree() {
    let mut r = Random(7);
    for digested in [true, false] {
        let drawn = r.es(ROW_WORDS);
        let eta = from_fn(|t| if digested || t < fq::DEGREE { drawn[t] } else { E::ONE });
        let (plain, quick) =
            (plain::Generators::of(&eta, digested, &Serial), quick::Generators::of(&eta, digested, &Serial));
        assert_eq!(plain.eta, quick.eta);
        let mut rows: Vec<[u64; ROW_WORDS]> = (0..16).map(|_| from_fn(|_| r.word())).collect();
        let mut above: Vec<[u64; fp::DEGREE]> =
            (0..9).map(|_| from_fn(|_| r.word() >> (64 - HIGH_BITS))).collect();
        (rows[1], above[1]) = ([u64::MAX; ROW_WORDS], [(1 << HIGH_BITS) - 1; fp::DEGREE]);
        for above in [&above[..], &[]] {
            assert_eq!(plain.roots(&rows, above, &Serial), quick.roots(&rows, above, &Serial))
        }
        for (form, slots, bits) in [(Form::Whole, 1, 7), (Form::Half, 33, 7), (Form::Whole, 64, 4)] {
            let shape = Shape { n: 6, r: 5, slots };
            let ring = Point { slot: r.fs(6), coefficient: r.fs(8) };
            let digest = Point { slot: r.fps(6), coefficient: r.fps(8) };
            let ring = Share::of_planes(planes::over_f(form), shape, &ring, &r.fs(12));
            let parts = if digested { planes::digits(form, bits) } else { Vec::new() };
            let digest = Share::of_planes(parts, shape, &digest, &r.fps(32));
            let side = Side::of_block(shape, &r.es(shape.log_words() + 6), ring, digest);
            assert_eq!(
                plain::sums(&side, &Serial, &plain),
                quick::sums(&side, &Serial, &quick),
                "{slots} slots"
            )
        }
    }
}
