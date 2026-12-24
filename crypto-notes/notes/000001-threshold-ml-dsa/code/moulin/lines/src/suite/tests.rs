use moulin_core::field::P;
use moulin_core::gauss::widths::{MOST_F, honest_majority_share, square};
use moulin_core::params::{FIPS_SMALL, PARAM_SETS};

use super::*;

/// Each suite with its bound B on the shift, in millionths.
const SUITES: [(Suite, u128); 2] = [(SUITE_18, 51_993), (SUITE_35, 54_455)];
/// The largest bounds that the rejection theorem takes.
const MOST: [u128; 2] = [54_600, 57_300];
/// The deviations that smooth the two parts under each suite.
const SMOOTH: [[f64; 2]; 2] = [[9_182.0, 1_193.0], [7_127.0, 1_391.0]];

/// Whether each threshold is the nearest integer to its formula at this variance.
fn thresholds_fit(thresholds: &[u64; 13], variance: u64) -> bool {
    let (scale, full) = (6.0 * variance as f64, 2f64.powi(46));
    let top = (-(2f64.powi(42)) / scale).exp();
    let due = |u: usize| match u {
        11 => full * (top + top * top) / (1.0 + top + top * top),
        12 => full * top * top / (1.0 + top + top * top),
        _ => full / (1.0 + (2f64.powi(31 + u as i32) / scale).exp()),
    };
    (0..13).all(|u| (thresholds[u] as f64 - due(u)).abs() < 0.5)
}

#[test]
fn thresholds_follow_the_variance() {
    assert!(thresholds_fit(&THRESHOLDS.map(|row| row.1), moulin_core::dist::ALPHA));
    for (suite, _) in SUITES {
        assert!(thresholds_fit(&suite.thresholds, suite.profile.variance));
        // Control: a variance that is larger by one part in 10^9 has other thresholds.
        assert!(!thresholds_fit(&suite.thresholds, suite.profile.variance + 500));
    }
}

/// The least window with theta_max >= 9 B and theta_cap >= 16.8 B.
fn window(variance: u64, bound: u128) -> [u64; 2] {
    let unit = 6 * variance as u128 * bound;
    [(4 << 31) + (9 * unit).div_ceil(1_000_000) as u64, (3 << 42) - (168 * unit).div_ceil(10_000_000) as u64]
}

/// Whether the key test and the challenge filter keep the shift within B times the deviation.
fn shift_fits(suite: &Suite, bound: u128) -> bool {
    let ([first, second], scale) = (suite.params.caps.map(|cap| cap as f64), suite.params.scales[0] as f64);
    let shift = 4.0 * scale * scale * (49.0 * first + 2.0 * (1_250.0 * second).sqrt());
    shift * (1.0 + 1e-9) < (bound as f64 / 1e6).powi(2) * suite.profile.variance as f64
}

#[test]
fn the_window_serves_a_bound_on_the_shift() {
    for (suite, bound) in SUITES {
        assert_eq!(suite.params.window, window(suite.profile.variance, bound));
        assert!(shift_fits(&suite, bound));
        // Controls: a smaller bound gives another window, and the shift can pass it.
        assert_ne!(suite.params.window, window(suite.profile.variance, bound - 1));
        assert!(!shift_fits(&suite, bound - 1));
    }
}

/// Condition 3 of the signing layer on this window: the public chance of acceptance times e^(9B), the mass above the
/// window's low end, and the room before the test wraps mod P.
fn chances(variance: u64, [low, high]: [u64; 2]) -> (f64, f64, bool) {
    let (unit, step, top) = (6.0 * variance as f64, 2f64.powi(31), 3 << 42);
    let spread = (step / unit).exp_m1() * unit / step;
    let mass = -(-step / unit).exp_m1() * unit / step / -(-(top as f64) / unit).exp_m1() * spread.powi(4);
    let above = |from: u64| mass * (-(from as f64) / unit).exp();
    let peak = (above(low) - above(high)) * ((low as f64 - 4.0 * step) / unit).exp();
    (peak, above(low), low + high + P > 2 * top + (4 << 31))
}

#[test]
fn the_rejection_theorem_and_the_signing_layer_take_the_window() {
    for ((suite, bound), most) in SUITES.into_iter().zip(MOST) {
        let (peak, tail, room) = chances(suite.profile.variance, suite.params.window);
        assert!(bound <= most && peak <= 0.989 && tail < 0.737 && room, "{peak} {tail}");
        // Controls: a window up to the top of the noise, one from a lower end, and one that ends too low.
        let ([low, high], variance) = (suite.params.window, suite.profile.variance);
        assert!(chances(variance, [low, 3 << 42]).0 > 0.989);
        assert!(chances(variance, [low / 2, high]).1 > 0.738);
        assert!(!chances(variance, [low, high - (2 << 42)]).2);
    }
}

/// The deviation that a whole dither keeps for smoothing, once the profile's normal noise is taken out.
fn rest(suite: &Suite, whole: Gaussian, part: usize) -> f64 {
    let (all, scale) =
        (13.2f64.powi(2) * square(whole) as f64 / (P as f64).powi(2), suite.params.scales[part] as f64);
    (all - suite.profile.variance as f64 / (4.0 * suite.profile.noise as f64 * scale * scale)).max(0.0).sqrt()
}

#[test]
fn the_whole_dither_holds_the_noise_and_the_smoothing() {
    for ((suite, _), smooth) in SUITES.iter().zip(SMOOTH) {
        assert!((0..2).all(|part| rest(suite, suite.params.dithers[part], part) > smooth[part]));
    }
    // Control: the dithers of majority Moulin are too narrow for 35 directions.
    assert!((0..2).all(|part| rest(&SUITE_35, FIPS_SMALL.dithers[part], part) < SMOOTH[1][part]));
}

#[test]
fn each_share_of_the_dither_is_a_chain_that_fits_a_word() {
    let mut chain = vec![1u128, 6];
    (2..21).for_each(|i| chain.push(7 * chain[i - 1] - chain[i - 2]));
    for (suite, f, part) in
        SUITES.iter().flat_map(|l| (1..=MOST_F).flat_map(move |f| [(l.0, f, 0), (l.0, f, 1)]))
    {
        let (whole, own) = (suite.params.dithers[part], honest_majority_share(suite.params.dithers[part], f));
        assert!((f as u128 + 1) * square(own) >= square(whole), "f + 1 shares reach the whole");
        assert!(
            (2 * f as u128 + 1) * square(own) < 2 * square(whole),
            "all shares stay below twice the whole"
        );
        assert!(own.extra as u128 <= chain[own.draws], "the last weight is at most the next of the chain");
        assert!(own.top() < 1 << 62);
        // Control: f shares do not reach the whole.
        assert!((f as u128) * square(own) < square(whole));
    }
}

#[test]
fn keys_scales_and_the_key_test_are_those_of_the_plain_batch() {
    for (suite, _) in SUITES {
        let (own, base) = (suite.params, FIPS_SMALL);
        assert!(
            own.key == base.key
                && own.scales == base.scales
                && own.lifts == base.lifts
                && own.caps == base.caps
                && own.margin == base.margin
        );
        for part in 0..2 {
            let aim = own.widths[part] as f64 * P as f64 / (own.signers as f64).sqrt();
            let deviation = 13.2 * (square(own.dithers[part]) as f64).sqrt();
            assert!(aim <= deviation && deviation < 1.002 * aim, "the widths describe the dithers");
        }
        assert!(PARAM_SETS.iter().all(|set| set.id != own.id));
    }
    assert!(SUITE_18.params.dithers == FIPS_SMALL.dithers);
    assert_eq!(SUITE_35.params.dithers, [Gaussian::plus(20, 506 << 45), Gaussian::plus(19, 505 << 43)]);
    assert!(Of18::SUITE == SUITE_18 && Of35::SUITE == SUITE_35 && SUITE_18.params.id != SUITE_35.params.id);
}
