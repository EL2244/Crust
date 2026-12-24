use moulin_core::field::P;
use moulin_core::gauss::widths::square;
use moulin_core::params::PARAM_SETS;

use super::*;

/// Each set with its bound B on the shift, in millionths, and the deviations that smooth its two parts.
const SETS: [(Params, u128, [f64; 2]); 2] =
    [(SMALL, 51_993, [9_182.0, 1_193.0]), (LARGE, 62_391, [9_716.0, 1_050.0])];

/// The least window with theta_max >= 9 B and theta_cap >= 16.8 B.
fn window(bound: u128) -> [u64; 2] {
    let unit = 6 * D18.variance as u128 * bound;
    [(4 << 31) + (9 * unit).div_ceil(1_000_000) as u64, (3 << 42) - (168 * unit).div_ceil(10_000_000) as u64]
}

/// Whether the key test and the challenge filter keep the shift within B times the deviation.
fn shift_fits(params: &Params, bound: u128) -> bool {
    let ([first, second], scale) = (params.caps.map(|cap| cap as f64), params.scales[0] as f64);
    let shift = 4.0 * scale * scale * (49.0 * first + 2.0 * (1_250.0 * second).sqrt());
    shift * (1.0 + 1e-9) < (bound as f64 / 1e6).powi(2) * D18.variance as f64
}

#[test]
fn each_window_serves_a_bound_on_the_shift() {
    for (params, bound, _) in SETS {
        assert!(params.window == window(bound) && shift_fits(&params, bound));
        // Controls: a smaller bound gives another window, and the shift can pass it.
        assert!(params.window != window(bound - 1) && !shift_fits(&params, bound - 1));
    }
}

/// The deviation that one party's dither keeps for smoothing, once normal noise of the variance over g is taken out.
fn rest(params: &Params, part: usize, g: u64) -> f64 {
    let all = 13.2f64.powi(2) * square(params.dithers[part]) as f64 / (P as f64).powi(2);
    let scale = params.scales[part] as f64;
    (all - D18.variance as f64 / (4.0 * g as f64 * scale * scale)).max(0.0).sqrt()
}

#[test]
fn one_dither_holds_the_noise_and_the_smoothing() {
    for (params, _, smooth) in SETS {
        assert!((0..2).all(|part| rest(&params, part, D18.noise) > smooth[part]));
        // Control: it does not hold the share of noise that 35 directions need.
        assert!((0..2).all(|part| rest(&params, part, 24) < smooth[part]));
    }
}

#[test]
fn the_key_set_fixes_the_parameters() {
    let ids = |set| [2, 40, 41, 128, 129].map(|t| params(set, t).map_or(0, |params| params.id));
    assert_eq!([ids(5), ids(6), ids(0)], [[5, 5, 0, 0, 0], [6, 6, 6, 6, 0], [0; 5]]);
    assert!(PARAM_SETS.iter().all(|set| set.id != 5 && set.id != 6));
    assert!(SMALL.caps == LARGE.caps && SMALL.window == SUITE_18.params.window);
}
