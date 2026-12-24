//! Dealt keys lie in the ranges under which the Lean proofs show that no sum overflows.
#[allow(dead_code)]
mod common;
use glaze::params::ROWS;
use glaze::params::ROWS_65_GROUPS;
use glaze::params::ROWS_87;

/// The squared length, with the given bits after the point.
fn square(a: impl Iterator<Item = i128>, bits: i32) -> f64 {
    a.map(|x| (x as f64 * 2f64.powi(-bits)).powi(2)).sum()
}

#[test]
fn dealt_keys_lie_in_the_ranges_of_the_proof() {
    for row in ROWS.iter().chain(&ROWS_87).chain(&ROWS_65_GROUPS).filter(|r| r.t == r.n || r.n <= 10) {
        let deal = |s: u8| {
            if row.t == row.n {
                glaze::dealer::deal_for(*row, glaze_proof::Params::level192(), &[s; 32]).ok()
            } else {
                common::big_key(*row, 40 + s, 4).ok()
            }
        };
        let (_, keys) = (0..8).find_map(deal).expect("a key");
        assert!(keys.iter().all(|k| k.share.iter().flatten().all(|v| v.abs() < 1 << 40)));
        for t in keys.iter().map(|k| &k.tested) {
            let scale = (t.rest.scale as f64).powi(2);
            assert!((1..1 << 20).contains(&t.rest.scale));
            assert!(t.rest.x.iter().flatten().all(|v| v.abs() <= t.rest.scale << 12));
            assert!(t.variances.iter().all(|v| v.0 < 1 << 50 && v.1 < 1 << 31));
            assert!(scale * square(t.inverse.into_iter(), 96) < 2f64.powi(20));
            assert!(scale * square(t.phi.into_iter(), 96) < 2f64.powi(36));
            let mut load = 0.0;
            for (j, x) in t.rest.x.iter().enumerate() {
                let (num, den) = t.variances[usize::from(j >= t.l)];
                let length = square(x.iter().map(|&v| v as i128), 0) / scale;
                assert!(length * (den as f64) < num as f64 * 2f64.powi(-10) && length < 2f64.powi(22));
                load += length * den as f64 / num as f64;
            }
            assert!(load < 2f64.powi(-10));
        }
    }
}
