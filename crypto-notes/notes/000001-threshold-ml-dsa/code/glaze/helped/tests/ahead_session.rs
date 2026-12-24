//! Whole runs with helpers ahead, into the stock verifiers.
#[allow(dead_code)]
mod common;
use common::{Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::Meter;
use harness::seed::Seeds;

/// A generated key, and pools of both forms on two sets of signers.
fn signs(kind: Kind, stock: bool, n: usize, attempts: usize) {
    let fits = |r: &&rows::Row| (r.kind, r.stock, r.base.n) == (kind, stock, n);
    let plan = ahead::plan(rows::ahead().iter().find(fits).unwrap());
    let (mut m, seeds) = (Meter::new(n), Seeds::Fixed("ahead"));
    let made = keys::generated(&mut m, &plan, seeds);
    for turn in 0..2 {
        let (set, signers) = ahead::sets(&plan, 1 + turn);
        let own = keys::keys(&made.stores, &set, &signers);
        let shape = Shape { coin: turn == 1, series: 4, blocks: 3, attempts };
        let mut run =
            ahead::pool(&mut m, &own, shape, Source::Engine, seeds, turn as u64, &|_, _| {}).unwrap();
        run.ahead = stock;
        run.sign(&mut m, b"ctx", b"one").unwrap();
        run.sign(&mut m, b"", b"two").unwrap();
    }
}

#[test]
fn ramp_3_of_5() {
    signs(Kind::Ramp, false, 5, 3);
}

#[test]
fn triangle_3_of_5() {
    signs(Kind::Triangle, false, 5, 3);
}

#[test]
fn stock_4_of_7() {
    signs(Kind::Triangle, true, 7, 6);
}

#[test]
fn ramp_5_of_9() {
    signs(Kind::Ramp, false, 9, 7);
}
