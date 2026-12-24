//! The row on void attempts, for benchmarks of whole batches in which each request opens one attempt.
use harness::{Meter, Phase, Row, Setting, bench};

/// Void attempts over prepared ones. The row accept divides by all prepared attempts, and the void ones are those that
/// no request opened. The run stops if a driver has not noted each attempt of its batches of this size.
pub fn row(design: &str, setting: &Setting, size: usize, runs: &[Meter]) -> Row {
    let one = |i: usize| {
        let accept = bench::rows(design, setting, &runs[i..=i]).into_iter().find(|row| row.what == "accept");
        let prepared = accept.expect("a run notes its attempts").runs;
        assert_eq!(prepared, size as u64 * runs[i].of(Phase::Offline).begun, "each attempt is noted");
        ((prepared - runs[i].of(Phase::Online).begun) as f64, prepared)
    };
    Row::mean(design, setting, "void", "count", &Vec::from_iter((0..runs.len()).map(one)))
}
