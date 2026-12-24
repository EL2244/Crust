//! Tests of Round against floats.
#![allow(missing_docs)]
use super::*;
use crate::units::OnRow;

/// The least coin at which the result of Round is no longer the one at the coin from.
fn edge(g: &Grid, centre: u64, from: u128) -> u128 {
    let (at, mut lo, mut hi) = (g.round(centre, from), from, 1u128 << 96);
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if g.round(centre, mid) == at { lo = mid } else { hi = mid }
    }
    hi
}
/// The largest relative error of a point's chance of 2^-40 or more, where points beyond the gap lie gap further.
fn worst(g: &Grid, c: u64, kappa: f64, centre: u64, gap: i64) -> f64 {
    let (mut from, mut worst, mut seen) = (0u128, 0f64, 0);
    while from < 1 << 96 && g.round(centre, from).1 == 0 {
        let (k, next) = (i64::from(g.round(centre, from).0), edge(g, centre, from));
        let y = (k * g.step as i64 + gap * k.div_euclid(g.points as i64) - centre as i64) as f64;
        let want = c as f64 / 2f64.powi(64) * (-kappa * y * y).exp();
        if want > 2f64.powi(-40) {
            worst = worst.max(((next - from) as f64 / 2f64.powi(96) / want - 1.0).abs());
            seen += 1;
        }
        from = next;
    }
    assert!(seen >= 8);
    worst
}

fn chances_meet_floats_at_the_grids_and_at_the_long_gap(row: Row) {
    let wide = row.wide();
    let fine = 1.0 / (2f64.powi(41) * (row.bb - row.ba) as f64);
    for (g, c, kappa) in [
        (Grid::coarse(&wide), wide.ca, wide.ba as f64 / 2f64.powi(41)),
        (Grid::coarse(&row), row.ca, row.ba as f64 / 2f64.powi(41)),
        (Grid::fine(&row), row.cb, fine),
    ] {
        let (end, d, e) = (g.points * g.step + g.unit, g.step, g.unit);
        let near =
            [0, 1, d - 1, d, d + 1, 2 * d + d / 3, end - 1, end - e, end - e - 1, end - d, end - 3 * d];
        for centre in near {
            assert!(worst(&g, c, kappa, centre, e as i64) < 1e-12);
            // The control: a grid with no long gap has other chances here.
            assert!(worst(&g, c, kappa, centre, 0) > 1e-5);
        }
        for centre in [end / 2, end / 3 + 17, 20 * d + d / 2] {
            assert!(worst(&g, c, kappa, centre, e as i64) < 1e-12);
        }
    }
}

fn points_step_over_the_long_gap(_: Row) {
    assert_eq!([point(-1, 10, 4), point(0, 10, 4), point(3, 10, 4), point(4, 10, 4)], [-11, 0, 30, 41]);
}

pub const ALL: &[(&str, OnRow)] = &[
    (
        "chances_meet_floats_at_the_grids_and_at_the_long_gap",
        chances_meet_floats_at_the_grids_and_at_the_long_gap,
    ),
    ("points_step_over_the_long_gap", points_step_over_the_long_gap),
];
