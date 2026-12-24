use moulin_core::hash::g;

use super::*;
use crate::clear::{self, Signs};
use crate::profile::{D18, D35};

#[test]
fn the_factors_are_those_of_the_definition() {
    for p in [D18, D35] {
        let mut signs = Signs::draw(&p, &[1; 32]);
        let (short, long) = factors(&p, &signs.public, &signs.residues());
        let four = Fp::reduce(DIVISOR);
        let got = (
            Vec::from_iter(short.iter().map(|&x| (four * x).centred())),
            Vec::from_iter(long.iter().map(|x| x.centred())),
        );
        assert!(got == clear::factors(&p, &signs));
        // Control: one public bit moves one line.
        signs.public[p.row(3, 50, 7)] ^= 4;
        let moved = clear::factors(&p, &signs).1;
        let places = Vec::from_iter((0..p.lines()).filter(|&l| moved[l] != got.1[l]));
        assert_eq!(places, [p.place(3, 7 * p.prime + 2)]);
    }
}

#[test]
fn shares_of_signs_give_shares_of_factors() {
    let p = D35;
    let signs = Signs::draw(&p, &[2; 32]);
    let whole = signs.residues();
    // The points at 1 and 2 of lines through the signs, so that a value is twice the first less the second.
    let slopes = g("lines/test/slopes", &[]).values::<Fp>(whole.len());
    let at = |x: u64| Vec::from_iter(whole.iter().zip(slopes.iter()).map(|(&s, &m)| s + Fp::reduce(x) * m));
    let [one, two] = [1, 2].map(|x| factors(&p, &signs.public, &at(x)));
    let join = |a: &[Fp], b: &[Fp]| Vec::from_iter(a.iter().zip(b).map(|(&a, &b)| a + a - b));
    let due = factors(&p, &signs.public, &whole);
    assert!(join(&one.0, &two.0) == *due.0 && join(&one.1, &two.1) == *due.1);
    // Control: one share alone is not the value.
    assert!(*one.0 != *due.0 && *one.1 != *due.1);
}

#[test]
fn the_largest_values_do_not_overflow() {
    let p = D18;
    for (value, byte) in [(P - 1, 0), (0, 255), (1, 255)] {
        let (_, long) = factors(&p, &vec![byte; p.public_bytes()], &vec![Fp::reduce(value); p.outer()]);
        let sum = (SHORT..p.levels).map(|k| p.weight(0, k) as i64).sum::<i64>();
        let due = [-sum - 22, 0, 22 - sum][if value > 1 { 0 } else { 1 + value as usize }];
        assert_eq!(long[0].centred(), due);
    }
}

#[test]
#[should_panic(expected = "the sizes fit the profile")]
fn too_few_signs_are_refused() {
    factors(&D35, &vec![0; D35.public_bytes()], &vec![Fp::ONE; D35.outer() - 1]);
}
