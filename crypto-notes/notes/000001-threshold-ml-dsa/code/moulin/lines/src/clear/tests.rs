use super::*;
use crate::profile::{D18, D35};
use crate::suite::{SUITE_18, SUITE_35};

/// The mean of the values, of their squares and of their fourth powers, in units of the profile's deviation.
fn moments(p: &Profile, x: &[i64]) -> [f64; 3] {
    let deviation = (p.variance as f64).sqrt();
    [1, 2, 4].map(|e| x.iter().map(|&x| (x as f64 / deviation).powi(e)).sum::<f64>() / x.len() as f64)
}

#[test]
fn coordinates_have_the_moments_of_a_normal_variable() {
    for p in [D18, D35] {
        let signs = Signs::draw(&p, &[3; 32]);
        let x = nonces(&p, &Paley::new(p.lines()), &signs);
        assert_eq!(x.len(), p.attempts * 2_816);
        // A block has about 670,000 coordinates, so the bounds are five or more standard errors.
        let [mean, square, fourth] = moments(&p, &x);
        assert!(mean.abs() < 0.007 && (square - 1.0).abs() < 0.012, "{mean} {square}");
        assert!((fourth / square.powi(2) - 3.0).abs() < 0.04, "{fourth}");
        // Control: before the mix an entry is far smaller.
        assert!(moments(&p, &entries(&p, &signs))[1] < 1e-5);
    }
}

#[test]
#[should_panic(expected = "an entry is an integer")]
fn an_odd_weight_gives_fractions() {
    let p = Profile { own_long: 22, ..D35 };
    entries(&p, &Signs::draw(&p, &[4; 32]));
}

#[test]
fn the_noise_is_exponential_at_six_times_the_variance() {
    // The share of draws in [2^41, 2^42) over that in [2^40, 2^41) is e^-a (1 + e^-a), for a = 2^40 over the scale.
    let ratio = |suite: &Suite| {
        let (mut rng, mut counts) = (Rng::new(5), [0f64; 64]);
        (0..4_000_000).for_each(|_| counts[noise(suite, &mut rng).ilog2() as usize] += 1.0);
        counts[41] / counts[40]
    };
    let due = |suite: &Suite| {
        let e = (-(2f64.powi(40)) / (6.0 * suite.profile.variance as f64)).exp();
        e * (1.0 + e)
    };
    for (suite, other) in [(SUITE_18, SUITE_35), (SUITE_35, SUITE_18)] {
        let got = ratio(&suite);
        assert!((got - due(&suite)).abs() < 0.01, "{got}");
        // Control: the other variance gives another ratio.
        assert!((got - due(&other)).abs() > 0.04);
    }
}

/// The whole dithers of Table 3 have the widths 11,432 and 1,810, and 15,250 and 3,645, in units of P.
#[test]
fn all_dithers_add_up_to_their_shares_of_the_whole() {
    for (suite, whole) in [(SUITE_18, [11_432.0, 1_810.0]), (SUITE_35, [15_250.0, 3_645.0])] {
        for (f, part) in [(1, 0), (1, 1), (8, 0), (33, 1)] {
            let mut rng = Rng::new(f as u64);
            let places = [0..LEN_L, LEN_L..LEN_L + LEN_K][part].clone();
            let all =
                Vec::from_iter((0..100).flat_map(|_| dithers(&suite, f, &mut rng)[places.clone()].to_vec()));
            let square = all.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / all.len() as f64;
            let ratio = square.sqrt() / P as f64 / whole[part];
            let due = ((2 * f + 1) as f64 / (f + 1) as f64).sqrt();
            assert!((ratio / due - 1.0).abs() < 0.01, "{ratio} against {due}");
        }
    }
}

#[test]
fn a_block_signs_and_stock_verifiers_accept() {
    for suite in [SUITE_18, SUITE_35] {
        let mut rng = Rng::new(6);
        let mut key = Key::new(&suite.params, &mut rng);
        let (table, mu) = (OffsetTable::new(key.public.matrix()), key.public.mu(&[0, 0, 7]));
        let x = block(&suite.profile, &Paley::new(suite.profile.lines()), &[6; 32]);
        let mut signed = |key: &Key, test: bool| {
            let ends =
                x.chunks(2_816).take(60).map(|x| attempt(&suite, key, &table, &mu, x, 8, test, &mut rng));
            Vec::from_iter(ends.filter_map(|end| if let Outcome::Signed(s) = end { Some(s) } else { None }))
        };
        let tested = signed(&key, true);
        tested.iter().for_each(|s| harness::stock::assert_verifies(key.public.bytes(), &[], &[7], s));
        assert!(tested.len() >= 20 && tested.len() <= 48, "{}", tested.len());
        // Controls: with no test nearly all attempts sign, and with a false key none does.
        assert!(signed(&key, false).len() > 48);
        key.s[0] += 1;
        assert!(signed(&key, false).is_empty());
    }
}
