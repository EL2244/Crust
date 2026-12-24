//! The program that makes the key inside the engine, in rounds 4 to 16 of key generation.
use moulin_core::dist::{CANDIDATE_BITS, COORDINATES};
use moulin_core::field::{Fp, P};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::ntt::{N, forward_each, inverse};
use moulin_core::params::POLYNOMIALS;
use moulin_core::secret::Secret;

use crate::coins::{Comparisons, number};
use crate::engine::{Engine, Sizes, bits};
use crate::suite::PARAMS;

/// The random sums that tie the shares mod P and mod q.
pub const ROWS: usize = 21;
/// The values that give the seed of A.
pub const SEEDS: usize = 12;
/// The wide masks, for s1 and for the random sums.
pub const WIDE: usize = LEN_L + ROWS;
/// The bits of each multiple of q that hides A s1 + s2 over the integers.
pub const QUOTIENT_BITS: usize = 20;
/// The candidates for the two masks of the key test.
pub const CANDIDATES: usize = 6;
/// The values tied to kept masks: s and the multiples of q.
pub const TIED: usize = COORDINATES + LEN_K;
/// The free coefficients of the autocorrelation.
pub const GRAM: usize = N / 2;
/// The random values whose cubes open, two for each coefficient of the key.
pub const TRITS: usize = 2 * COORDINATES;
/// The place of the first kept mask.
pub const FIRST_MASK: usize = ROWS + SEEDS + TRITS;
/// The round in which the key is tied to kept masks.
pub const TIE_ROUND: usize = 6;
/// A cube root of unity mod P, and the exponent that gives a cube root of a cube.
const OMEGA: Fp = Fp::from_i64(15_615_747_618_011);
const CUBE_ROOT: u64 = 3_661_460_056_747;

/// What the program takes from the engine. The key test takes 519 masks. The products are 30,984 squares of signs,
/// 11,264 for the cubes, 1,408 and 127 for the autocorrelation, and 522 for the comparisons.
pub const SIZES: Sizes = Sizes {
    signs: QUOTIENT_BITS * LEN_K + CANDIDATES * CANDIDATE_BITS,
    masks: 519 + TRITS,
    kept: [FIRST_MASK + TIED + GRAM + 2, WIDE],
    first: FIRST_MASK,
    products: 44_305,
};

/// The relations that the key's own steps open in rounds 4 to 16, and those of the key test, which follow them.
const KEY_STEPS: [usize; 13] = [TRITS, TRITS, TIED + GRAM, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const TEST_STEPS: [usize; 13] = [132, 126, 60, 30, 12, 6, 6, 2, 84, 40, 20, 8, 2];

/// The relations that a round opens.
pub fn count(round: usize) -> usize {
    KEY_STEPS[round - 4] + TEST_STEPS[round - 4]
}

/// The autocorrelation by coefficient, from its first 128 slots. Slots k and 255 - k agree.
pub fn gram(half: &[Fp]) -> Secret<Vec<Fp>> {
    let mut all = Secret::new(half.to_vec());
    for k in 0..half.len() {
        all.push(half[GRAM - 1 - k]);
    }
    if !all.is_empty() {
        inverse(&mut all);
    }
    Secret::new(all[..half.len()].to_vec())
}

/// What the key test has opened: the two candidates that serve as masks, and the two tested values under them.
#[derive(Default)]
pub struct Opened {
    /// The numbers of the candidates.
    pub good: [usize; 2],
    /// The masked values.
    pub masked: Vec<Fp>,
}

/// A dealer's state.
#[derive(Default)]
pub struct Program {
    bits: Secret<Vec<Fp>>,
    squares: Secret<Vec<Fp>>,
    pairs: Secret<Vec<Fp>>,
    /// The two values that the key test bounds: coefficient 0 of the autocorrelation, and the sum of squares of the others.
    tested: Secret<Vec<Fp>>,
    tests: Comparisons,
}

impl Program {
    fn candidate(&self, c: usize) -> &[Fp] {
        let at = QUOTIENT_BITS * LEN_K + CANDIDATE_BITS * c;
        &self.bits[at..at + CANDIDATE_BITS]
    }

    /// The key. If a is uniform and a^3 is public, then a over a fixed cube root of a^3 is a uniform cube root of unity
    /// u, and (u - u^2)/(omega - omega^2) is uniform on -1, 0, 1. Two such trits give a uniform value on [-4, 4].
    fn key(&self, a: &[Fp], cubes: &[Fp]) -> Secret<Vec<Fp>> {
        let (mut s, scale) = (Secret::new(vec![Fp::ZERO; COORDINATES]), (OMEGA - OMEGA * OMEGA).inv());
        for j in 0..TRITS {
            let over = cubes[j].pow(CUBE_ROOT).inv();
            let trit = scale * (a[j] * over - self.squares[j] * over * over);
            s[j / 2] = s[j / 2] + if j % 2 == 0 { trit + trit + trit } else { trit };
        }
        s
    }

    /// Ties the key and the multiples of q to kept masks, and opens the slots of the autocorrelation under kept masks.
    fn tie(&self, engine: &mut Engine, mut s: Secret<Vec<Fp>>) {
        for i in 0..COORDINATES {
            engine.tie(s[i]);
        }
        for i in 0..LEN_K {
            engine.tie(number(&self.bits[QUOTIENT_BITS * i..QUOTIENT_BITS * (i + 1)], QUOTIENT_BITS));
        }
        forward_each(&mut s);
        for k in 0..GRAM {
            for b in 0..POLYNOMIALS {
                let scale = Fp::from_i64(PARAMS.scale(b) * PARAMS.scale(b));
                engine.work.relations.product(scale * s[N * b + k], s[N * b + N - 1 - k]);
            }
            engine.tie(Fp::ZERO);
        }
    }

    /// The first tested value, and the relation that gives the second.
    fn sum_squares(&mut self, engine: &mut Engine, half: &[Fp]) {
        let (gram, over) = (gram(half), Fp::from_i64(PARAMS.scale(0) * PARAMS.scale(0)).inv());
        for i in 1..GRAM {
            engine.work.relations.product(over * gram[i], over * gram[i]);
        }
        engine.work.masked(Fp::ZERO);
        self.tested.push(over * gram[0]);
    }

    /// The key's own relations of a round, on the opened values and the outputs of the round before.
    fn key_step(&mut self, engine: &mut Engine, round: usize, opened: &[Fp], out: &[Fp]) {
        let a = Secret::new(engine.kept.0[ROWS + SEEDS..FIRST_MASK].to_vec());
        match round {
            4 => {
                for j in 0..TRITS {
                    engine.work.times(a[j], a[j]);
                }
            }
            5 => {
                self.squares = Secret::new(out[..TRITS].to_vec());
                for j in 0..TRITS {
                    engine.work.relations.product(a[j], out[j]);
                    engine.work.relations.close(Fp::ZERO, Fp::ZERO);
                }
            }
            6 => self.tie(engine, self.key(&a, opened)),
            7 => self.sum_squares(engine, &out[TIED..TIED + GRAM]),
            8 => self.tested.push(out[0]),
            _ => {}
        }
    }

    /// Adds the comparison of candidate c with a bound.
    fn compare(&self, tests: &mut Comparisons, c: usize, bound: u64) {
        tests.push(self.candidate(c), &self.pairs[22 * c..22 * (c + 1)], bound);
    }

    /// Round 5 compares each candidate with P. Round 12 compares each mask r with o + 1 and with o - cap, where o = x + r
    /// is public.
    fn comparisons(&self, round: usize, opened: &Opened) -> Comparisons {
        let mut tests = Comparisons::default();
        if round == 5 {
            for c in 0..CANDIDATES {
                self.compare(&mut tests, c, P);
            }
        } else {
            for n in 0..2 {
                let (o, cap) = (opened.masked[n], Fp::from_i64(PARAMS.caps[n] as i64));
                self.compare(&mut tests, opened.good[n], o.value() + 1);
                self.compare(&mut tests, opened.good[n], (o - cap).value());
            }
        }
        tests
    }

    /// The bit [x <= cap], from the last two segments of both comparisons, under a kept mask.
    fn within_cap(&self, engine: &mut Engine, n: usize, o: Fp) {
        let (low, high) = (self.tests.segment(2 * n, 0), self.tests.segment(2 * n + 1, 0));
        engine.work.relations.product(low[1], self.tests.segment(2 * n, 1)[0]);
        engine.work.relations.product(-high[1], self.tests.segment(2 * n + 1, 1)[0]);
        engine.tie(low[0] - high[0] + Fp::from_i64((o.value() < PARAMS.caps[n]) as i64));
    }

    /// The relations of the key test, on the outputs of its relations in the round before.
    fn test_step(&mut self, engine: &mut Engine, round: usize, opened: &Opened, out: &[Fp]) {
        if round == 5 {
            self.pairs = Secret::new(out.to_vec());
        }
        if round == 5 || round == 12 {
            self.tests = self.comparisons(round, opened);
        } else if round != 11 {
            self.tests.join(out);
        }
        match round {
            10 => {
                for c in 0..CANDIDATES {
                    engine.work.relations.close(self.tests.segment(c, 0)[0], Fp::ZERO);
                }
            }
            11 => {
                for n in 0..2 {
                    let mask = number(self.candidate(opened.good[n]), CANDIDATE_BITS);
                    engine.work.relations.close(self.tested[n] + mask, Fp::ZERO);
                }
            }
            16 => {
                self.within_cap(engine, 0, opened.masked[0]);
                self.within_cap(engine, 1, opened.masked[1]);
            }
            _ => self.tests.open(&mut engine.work),
        }
    }

    /// Writes the relations of a round. out holds the signs in round 4, and else the outputs of the round before, whose
    /// opened values are shown.
    pub fn step(&mut self, engine: &mut Engine, round: usize, shown: &[Fp], out: &[Fp], opened: &Opened) {
        if round == 4 {
            self.bits = bits(out);
        }
        self.key_step(engine, round, shown, out);
        if round == 4 {
            engine.work.pairs(&self.bits[QUOTIENT_BITS * LEN_K..]);
        } else {
            self.test_step(engine, round, opened, &out[KEY_STEPS[round - 5]..]);
        }
    }
}
