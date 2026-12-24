//! Bytes and times of a run of key generation on small groups, for Table 12 of specs/rime-earned.md. Rows 205 and 206
//! are the rows for tests at 7 of 10, on groups of two and three. Rows 13, 17 and 14 give the other lines. Numbers name
//! rows in place of these five. The word times makes five runs on each row and adds the processor time of the busiest
//! party, whose run ends with a Load, and of one further Load. runs/run-costs.txt holds a report.
#[path = "../tests/common/mod.rs"]
mod common;

use common::runs::Keys;
use harness::meter::thread_time;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime_earned::Row;

/// The median, the least and the most of five values.
fn spread(mut x: Vec<f64>) -> String {
    x.sort_by(f64::total_cmp);
    format!("{:.3} ({:.3} to {:.3})", x[2], x[0], x[4])
}

fn main() {
    let named: Vec<u8> = std::env::args().filter_map(|a| a.parse().ok()).collect();
    let times = std::env::args().any(|a| a == "times");
    if times {
        println!("built {} AVX2", if cfg!(target_feature = "avx2") { "with" } else { "without" });
    }
    println!("row, T of N | most bytes sent; received | longest string | description and certificate");
    for number in if named.is_empty() { vec![205, 206, 13, 17, 14] } else { named } {
        let row = Row::find(number).expect("a row");
        let (n, mut lines, mut runs, mut loads) = (row.parties(), Vec::new(), Vec::new(), Vec::new());
        for run in 0..if times { 5 } else { 1 } {
            let mut meter = Meter::new(n);
            let keys = Keys::make(&mut meter, &row, Seeds::Run(run), 1).expect("a key");
            let (x, most) = (meter.of(Phase::Keygen), |x: &[u64]| x.iter().copied().max().expect("a party"));
            let string = keys.strings.iter().map(Vec::len).max().expect("a party");
            let public = keys.description.len() + keys.certificate.len();
            let (sent, received, t) = (most(&x.sent), most(&x.received), row.threshold());
            lines.push(format!("{number}, {t} of {n} | {sent}; {received} | {string} | {public}"));
            runs.push(x.cpu.iter().copied().fold(0.0, f64::max));
            loads.push(thread_time(|| drop(keys.signer(0))).1);
        }
        assert!(lines.iter().all(|x| *x == lines[0]), "lengths follow from the row alone");
        println!("{}", lines[0]);
        if times {
            println!("  s of one core, medians of five: a run {}; a Load {}", spread(runs), spread(loads));
        }
    }
}
