//! The strawman signs, the mean tends to the key, and with rejection it does not.
#[path = "../examples/farm/mod.rs"]
mod farm;

use farm::{advance, attack, threads};
use harness::seed::fixed;
use harness::stock::{assert_refused, assert_verifies};
use leak_demo::L;
use leak_demo::attack::{forge, solve};
use leak_demo::noise::{CUT, Widths, pair};
use leak_demo::run::{Group, Tally, proved_count};
use leak_demo::signer::{deal, weighted};
use mldsa::keccak::Xof;
use mldsa::ring::{add, centred, challenge_times, mul, vector_intt};

fn after(t: usize, n: usize, reject: bool, attempts: u64, threads: u64) -> (Group, Tally) {
    let group = Group::new(t, n, reject, fixed("leak-demo/test", t as u64));
    let mut tally = Tally::default();
    advance(&group, &mut tally, attempts, threads);
    (group, tally)
}

#[test]
fn the_group_signs_for_stock_verifiers() {
    for (t, n) in [(1, 1), (2, 3), (17, 25)] {
        let group = Group::new(t, n, false, fixed("leak-demo/test", 0));
        let (i, sig) = (0..).find_map(|i| Some((i, group.attempt(i, true, &mut Tally::default())?))).unwrap();
        assert_verifies(&group.public.pk, b"", &Group::message(i), &sig);
        assert_refused(&group.public.pk, b"", &Group::message(i + 1), &sig);
    }
}

#[test]
fn the_mean_tends_to_the_key_at_the_predicted_rate() {
    let (group, tally) = after(67, 100, false, 1 << 13, threads());
    let reading = group.read(&tally.sums);
    assert!((reading.slope - 1.0).abs() < 0.1, "{reading:?}");
    assert!((reading.error_two / reading.predicted_two - 1.0).abs() < 0.06, "{reading:?}");
    assert!((tally.valid as f64 / tally.finished as f64 - 0.89).abs() < 0.07);
}

#[test]
fn with_rejection_the_mean_tends_to_zero() {
    let (group, tally) = after(67, 100, true, 1 << 16, threads());
    let reading = group.read(&tally.sums);
    assert!(reading.count > 1 << 12 && reading.slope.abs() < 0.05, "{reading:?}");
    // The test is exact in all but a few attempts in a million.
    assert!(tally.capped * 10_000 <= tally.attempts, "{} of {}", tally.capped, tally.attempts);
}

/// The offset of a pair across the nearest of 4,096 rays through the origin, and the normal of that ray.
fn across(a: f64, b: f64) -> (f64, (f64, f64)) {
    let step = std::f64::consts::TAU / 4096.0;
    let nearest = (a.atan2(b).rem_euclid(std::f64::consts::TAU) / step - 0.5).round();
    let (sin, cos) = ((nearest + 0.5) * step).sin_cos();
    (a * cos - b * sin, (cos, -sin))
}

/// A sampler with a table of 4,096 angles puts each pair of the nonce on a ray. An accepted response then lies off
/// its ray by the part of c s1 across it, and 4 to 6 responses give the key at 17 of 25. Here the offsets fit the key no better
/// than they fit another key.
#[test]
fn accepted_responses_lie_off_the_4096_rays() {
    let group = Group::new(17, 25, true, fixed("leak-demo/test", 3));
    let mut other = group.key.one;
    other.rotate_left(1);
    let (mut far, mut fits) = (0, [0; 2]);
    for shown in (0..).filter_map(|i| group.shown(i, &mut Tally::default())).take(32) {
        for (fit, key) in fits.iter_mut().zip([&group.key.one, &other]) {
            for (x, s) in shown.x.one.iter().zip(key) {
                let shift = challenge_times(&shown.challenge.c, s);
                for j in (0..256).step_by(2) {
                    let (a, b) = (x[j] as f64, x[j + 1] as f64);
                    let (offset, normal) = across(a, b);
                    let moved = shift[j] as f64 * normal.0 + shift[j + 1] as f64 * normal.1;
                    far += (a.hypot(b) > 60_000.0) as u32;
                    *fit += (a.hypot(b) > 60_000.0 && (offset - moved).abs() < 1.0) as u32;
                }
            }
        }
    }
    assert!(far > 4000 && fits[0] * 10 < far / 2 && fits[0] < 2 * fits[1], "{fits:?} of {}", far / 2);
}

/// At a width where rounding hides nothing, radius and angle fill a grid of 16 by 16 cells evenly at each scale down
/// to 2^-26. A table, a coarse draw or a link between their bits at the same scale shows in some grid.
#[test]
fn radius_and_angle_fill_a_grid_at_each_scale() {
    let sigma = (1u64 << 27) as f64;
    let least = (-CUT * CUT / 2.0).exp();
    let mut stream = Xof::shake128().with(b"leak-demo/test/grid").finish();
    let (mut cells, mut pairs) = (vec![[0u32; 256]; 23], 0.0);
    for _ in 0..200 {
        let y = pair(Widths { one: sigma, two: sigma }, &mut stream);
        for p in y.one.iter().chain(&y.two).flat_map(|p| p.chunks(2)) {
            let (a, b) = (p[0] as f64, p[1] as f64);
            let radius = ((-(a * a + b * b) / (2.0 * sigma * sigma)).exp() - least) / (1.0 - least);
            let angle = (a.atan2(b) / std::f64::consts::TAU).rem_euclid(1.0);
            pairs += 1.0;
            for (bits, count) in cells.iter_mut().enumerate() {
                let cell = |x: f64| (((x * (1u64 << bits) as f64).rem_euclid(1.0) * 16.0) as usize).min(15);
                count[16 * cell(radius) + cell(angle)] += 1;
            }
        }
    }
    for count in cells {
        let chi: f64 = count.iter().map(|&x| (x as f64 - pairs / 256.0).powi(2) / (pairs / 256.0)).sum();
        assert!((chi - 255.0) / 510f64.sqrt() < 6.0);
    }
}

#[test]
fn the_shares_differ_and_any_t_give_the_key() {
    let (_, shares, key) = deal(3, 5, &fixed("leak-demo/test", 4));
    assert!(shares[0] != shares[1]);
    // The shares lie on a polynomial of degree 2, so third differences vanish and second differences do not.
    for s in 0..L {
        for first in 0..2 {
            let at = |i: usize, j: usize| shares[first + i][s][j];
            assert!((0..256).all(|j| add(at(3, j), mul(3, at(1, j))) == add(at(0, j), mul(3, at(2, j)))));
            assert!((0..256).any(|j| add(at(0, j), at(2, j)) != mul(2, at(1, j))));
        }
    }
    let mut sum = weighted(&shares, 0..3, 3);
    vector_intt(&mut sum, L);
    assert!(sum.map(|p| centred(&p)) == key.one);
}

#[test]
fn the_proved_counts_are_those_of_the_table() {
    for (t, bits) in [(3, 25.66), (7, 24.45), (17, 23.19), (67, 21.25)] {
        assert!((proved_count(t).log2() - bits).abs() < 0.005, "{t}");
    }
}

#[test]
fn threads_do_not_change_the_sums() {
    assert!(after(3, 5, false, 64, 1).1.sums.sum == after(3, 5, false, 64, 3).1.sums.sum);
}

#[test]
fn five_right_elements_of_six_give_the_key() {
    let group = Group::new(2, 3, false, fixed("leak-demo/test", 1));
    let mut guess = group.key.two;
    let turn = |x: i32| if x > 0 { x - 1 } else { x + 1 };
    guess[2][7] = turn(guess[2][7]);
    let sk = solve(&group.public, &guess).expect("one wrong element is left out");
    assert_verifies(&group.public.pk, b"", b"forged", &forge(&sk, b"forged", &[1; 32]));
    guess[4][0] = turn(guess[4][0]);
    assert!(solve(&group.public, &guess).is_none());
}

#[test]
fn insiders_forge_within_the_proved_count() {
    let group = Group::new(256, 256, false, fixed("leak-demo/test", 2));
    let (tally, key) = attack(&group, proved_count(256) as u64, |_| ());
    let count = tally.sums.count as f64;
    assert!(count > proved_count(256) / 4.0 && count <= proved_count(256));
    assert_verifies(&group.public.pk, b"", b"forged", &forge(&key.expect("found"), b"forged", &[2; 32]));
}
