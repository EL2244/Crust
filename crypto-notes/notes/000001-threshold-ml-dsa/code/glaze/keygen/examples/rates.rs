//! How often a run of key generation for all sets fails its key check (proofs/glaze-keygen.md, section 5).
//! cargo run --release -p glaze-keygen --example rates -- ROW RUNS
//!
//! The runs take fixed seeds, and all count. A failed check ends round 3 with Own, and any other end stops the program.
//! The line gives the rate p with its standard error, and what it adds to log2 R, where 1/R = 1 - p. With no failure it
//! gives the rate that the runs exclude at 95%.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze_keygen::Alone;
use harness::seed::Seeds;
use harness::{Meter, Phase};

fn main() {
    let word =
        |at| std::env::args().nth(at).and_then(|x| x.parse::<u64>().ok()).expect("use: rates ROW RUNS");
    let (at, runs) = (word(1) as u8, word(2));
    let (row, list) = (glaze::list::row(at).expect("a row"), common::list(&[at], &[]));
    let fails = |&run: &u64| {
        let mut meter = Meter::new(row.n).with_long_steps();
        let Err(why) = common::generate(&mut meter, &list, Seeds::Fixed("rates"), run, &Alone) else {
            return false;
        };
        assert!(meter.of(Phase::Keygen).rounds == 3 && why.ends_with("Aborted(Own)"), "run {run}: {why}");
        true
    };
    // Four runs go side by side, on the threads of the meter.
    let part = |first: u64| Vec::from_iter((first..runs).step_by(4).filter(fails));
    let mut failed = std::thread::scope(|s| {
        let parts = Vec::from_iter((0..4).map(|first| s.spawn(move || part(first))));
        Vec::from_iter(parts.into_iter().flat_map(|p| p.join().expect("a thread")))
    });
    failed.sort();
    let (p, bits) = (failed.len() as f64 / runs as f64, |p: f64| -(1.0 - p).log2());
    let rate = if failed.is_empty() {
        let most = 1.0 - 0.05f64.powf(1.0 / runs as f64);
        format!("under {:.2}% at 95%, or {:.4} bit", 100.0 * most, bits(most))
    } else {
        let error = (p * (1.0 - p) / runs as f64).sqrt();
        format!("{:.2}% +- {:.2}, or {:.4} bit; runs {failed:?}", 100.0 * p, 100.0 * error, bits(p))
    };
    println!("{} of {}, row {at}: {} of {runs} runs failed the check, {rate}", row.t, row.n, failed.len());
}
