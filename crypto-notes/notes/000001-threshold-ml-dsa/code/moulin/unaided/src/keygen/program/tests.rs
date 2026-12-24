use std::cell::Cell;

use moulin_core::params::{FIPS_SMALL, WIDE_SMALL};

use super::*;
use crate::mac::{check_share, element};
use crate::testing::{World, sum};

thread_local! {
    /// While it is set, the calls on this thread play a build that derives another first vector from toss 4.
    pub static OTHER_BUILD: Cell<bool> = const { Cell::new(false) };
}

pub fn in_this_build(mut vector: Secret<Vec<Fp>>) -> Secret<Vec<Fp>> {
    if OTHER_BUILD.get() {
        vector.reverse();
    }
    vector
}

fn run(params: &Params, parties: usize, name: &str) -> (World, Vec<KeygenProgram>, Vec<usize>) {
    let (placement, toss) = (Placement::keygen(params.key), Coin::on([1; 64], 4, [2; 64]));
    let mut world = World::new(placement.layout(), parties, name);
    let mut stages = world.each(|program| KeygenProgram::new(program, &placement, params).unwrap());
    let mut counts = Vec::new();
    while world.programs.iter_mut().zip(&mut stages).all(|(program, own)| own.stage(program, &toss).unwrap())
    {
        counts.push(world.open());
    }
    (world, stages, counts)
}

/// Coefficients 0 to 127 of the weighted sum of the s_b s_b* over the integers.
fn gram(s: &[i64], weights: [i64; 2]) -> Vec<i64> {
    let at = |b: usize, j: usize| {
        (0..N)
            .map(|i| s[N * b + i] * if i + j < N { s[N * b + i + j] } else { -s[N * b + i + j - N] })
            .sum::<i64>()
    };
    (0..GRAM).map(|j| (0..POLYNOMIALS).map(|b| weights[(b >= PART_1) as usize] * at(b, j)).sum()).collect()
}

#[test]
fn a_fips_key_is_uniform_on_its_range() {
    let mut counts = [0f64; 9];
    for k in 0..4 {
        let (world, stages, _) = run(&FIPS_SMALL, 1, &format!("key {k}"));
        world.values(stages[0].s).iter().for_each(|x| counts[(x.centred() + 4) as usize] += 1.0);
    }
    let mean = 4.0 * 2_816.0 / 9.0;
    // Chi-squared with eight degrees of freedom passes 42.7 with chance 10^-6.
    assert!(counts.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>() < 42.7, "{counts:?}");
}

#[test]
fn the_rounds_open_the_specified_counts() {
    let counts = [28_267, 5_758, 15_932, 3_103, 12, 6, 6, 2, 84, 40, 20, 8, 4, 5_897];
    assert_eq!(run(&FIPS_SMALL, 1, "counts").2, counts);
}

#[test]
fn the_program_makes_the_key_vector_its_macs_the_test_bits_and_t() {
    // A run whose t passes the range test in all 1,536 values is compared in all of them; others are drawn again.
    for (params, weights) in [(FIPS_SMALL, [1, 16]), (WIDE_SMALL, [16, 400])] {
        for attempt in 0.. {
            assert!(attempt < 8, "eight runs fail the range test");
            let (world, stages, _) = run(&params, 2, &format!("whole {attempt}"));
            assert!(world.openings_hold());
            let s: Vec<i64> = world.values(stages[0].s).iter().map(|x| x.centred()).collect();
            let dealt = world.values(stages[0].dealt);
            let kept: Vec<Kept> =
                stages.into_iter().zip(&world.programs).map(|(own, p)| own.keep(p)).collect();
            let k: Vec<Fp> = dealt.iter().zip(&kept[0].shift).map(|(&a, &b)| a + b).collect();
            let gamma = gram(&s, weights);
            let vector: Vec<Fp> = s.iter().chain(&gamma).chain(&[0, 0]).map(|&x| Fp::from_i64(x)).collect();
            assert!(k[..KEY_VECTOR] == vector);
            let (chi, macs) = (element(&k[KEY_VECTOR..], 0), &k[KEY_VECTOR + 3..]);
            assert!((0..KEY_VECTOR / 3).all(|b| element(macs, b) == chi * element(&vector, b)));
            // The openings after the final check, with their MAC check.
            let (matrix, zeros) = (Matrix::expand(&[3; 32]), [Fp::ZERO; convert::WIDE]);
            let seeds: Vec<_> = kept.into_iter().map(Kept::seed).collect();
            let conversion = convert::weights(
                &[4; 64],
                &sum(&seeds.iter().map(|x| x.0.shares().to_vec()).collect::<Vec<_>>()),
            );
            let claims: Vec<_> =
                seeds.into_iter().map(|x| x.1.claims(&matrix, &conversion, &zeros)).collect();
            let opened =
                [0, 1, 2].map(|i| sum(&claims.iter().map(|c| c[i].shares().to_vec()).collect::<Vec<_>>()));
            let checks: Vec<_> = claims
                .into_iter()
                .map(|c| check_share(c.into_iter().zip(opened.clone()).collect()).to_vec())
                .collect();
            assert!(sum(&checks) == [Fp::ZERO; 3]);
            let unscaled: Vec<i64> = gamma.iter().map(|g| g / weights[0]).collect();
            let squares = unscaled[1..].iter().map(|g| g * g).sum::<i64>();
            let bits = [unscaled[0] as u64 <= params.caps[0], squares as u64 <= params.caps[1], false];
            assert!(opened[0] == bits.map(|b| Fp::from_i64(b as i64)));
            let s: Vec<_> = s.iter().map(|&x| moulin_core::field::Fq::from_i64(x)).collect();
            let (t, a_s1) = (t_values(&opened[2]), matrix.times(&s[..LEN_L]));
            let passing = |i: &usize| t[*i].value() < (Q as u64) << QUOTIENT_BITS;
            if (0..LEN_K).all(|i| passing(&i)) {
                assert!(
                    (0..LEN_K).all(|i| t[i].value() % Q as u64 == (a_s1[i] + s[LEN_L + i]).value() as u64)
                );
                break;
            }
        }
    }
}

#[test]
fn the_range_test_refuses_a_failed_bit_and_a_large_value() {
    let (bits, top) = ([Fp::ONE, Fp::ONE, Fp::ZERO], (Q as u64) << QUOTIENT_BITS);
    assert!(test_key(&bits, &[Fp::reduce(top - 1)]).is_ok() && test_key(&bits, &[Fp::reduce(top)]).is_err());
    assert!(test_key(&[Fp::ONE, Fp::ZERO, Fp::ZERO], &[]).is_err() && test_key(&[Fp::ONE; 3], &[]).is_err());
}

#[test]
fn the_key_test_is_exact_at_its_caps() {
    let (world, stages, _) = run(&FIPS_SMALL, 1, "caps");
    let gamma = gram(&world.values(stages[0].s).iter().map(|x| x.centred()).collect::<Vec<_>>(), [1, 16]);
    let values = [gamma[0] as u64, gamma[1..].iter().map(|g| g * g).sum::<i64>() as u64];
    for (less, bits) in [([0, 0], [1, 1]), ([1, 0], [0, 1]), ([0, 1], [1, 0])] {
        let params = Params { caps: [values[0] - less[0], values[1] - less[1]], ..FIPS_SMALL };
        let (world, stages, _) = run(&params, 1, "caps");
        let rows = stages[0].sets[TEST_BITS].keep(&world.programs[0]);
        assert_eq!([rows.value(0, 0).value(), rows.value(0, 1).value()], bits);
    }
}
