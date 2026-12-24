//! Tests of the error digits of a rounded digest (moraine-flat.md, section 4) and of long sums.

use super::*;

/// A generator of test words, seeded by its one field.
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
fn error_digits_give_back_the_dropped_part() {
    let mut r = Random(6);
    for (d, half) in [10, 12, 14].map(Digits::of).iter().flat_map(|d| [(d, 0), (d, 1)]) {
        let most = (1u64 << d.dropped[half]) - 1;
        let last = d.errors.iter().rfind(|g| g.0 == half).unwrap().1;
        let ends = (0..1 << 12).flat_map(|x| [x, most - x]);
        let steps = (1..1 << d.bits).flat_map(|k| [0, 1, 2].map(|x| (most + x - 1) / k));
        let near = (1..1 << d.bits).flat_map(|k| [0, 1, 2].map(|x| k * last + x - 1));
        let random: Vec<u64> = (0..1 << 14).map(|_| r.word() & most).collect();
        let all = ends.chain(steps).chain(near).chain(random);
        for x in all.filter(|x| *x <= most) {
            let mut out = vec![0; d.errors.len()];
            error_parts(d, half, x, &mut out);
            assert!(out.iter().all(|y| y >> d.bits == 0));
            let terms = out.iter().zip(d.errors.iter());
            assert_eq!(terms.map(|(y, g)| u64::from(*y) * g.1).sum::<u64>(), x)
        }
    }
}
/// A round's sums over many slots at the largest values do not overflow.
#[test]
fn long_sums_do_not_overflow() {
    let top = Fp([fp::P - 1; fp::DEGREE]);
    // The upper half lies one below the lower, so that the differences are the largest too.
    let below = Fp([fp::P - 2; fp::DEGREE]);
    let table = [top, below].map(|x| vec![[Fp8::splat(x).0; 2]; 1 << 12]).concat();
    let count = Fp(from_fn(|t| if t == 0 { 1 << 12 } else { 0 }));
    assert_eq!(map(sums(&table, 1 << 12), Fp8::scatter), [[count * top * top; 8]; 2])
}
