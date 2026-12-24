//! Bytes, sessions and rounds of a signature on the ramp, over many signatures of one message on fresh seeds, in the
//! setting of the benchmark cell ramp-17-of-25: a dealt key, checked on the one signer set that signs.
//! cargo run --release -p rime-wider --example many [T N KEY SIGNATURES], by default 7 10 0 200. At 17 of 25 the deal
//! and the loads of a key take over one core-hour, and 1,000 signatures a third of one. A key first signs 20 messages on
//! the seeds of its number, which for key 0 at 17 of 25 repeats the benchmark's run. These stay out of the means. Stock
//! verifiers check each signature. The rate of acceptance is over all attempts of all sessions, and that of the format
//! over SIGNATURES / rate tries. The report is runs/many.txt.
#[allow(dead_code)]
#[path = "demo.rs"]
mod demo;

use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, bench};
use rime_wider::Row;
use std::sync::atomic::Ordering;

/// The mean and its standard error.
fn mean(x: &[f64]) -> (f64, f64) {
    let n = x.len() as f64;
    let m = x.iter().sum::<f64>() / n;
    (m, (x.iter().map(|v| (v - m) * (v - m)).sum::<f64>() / (n - 1.0) / n).sqrt())
}

/// The value of one of the benchmark's rows.
fn row_value(row: &Row, meter: Meter, what: &str) -> f64 {
    let setting = Setting::new(row.signers(), row.parties(), row.corrupt());
    bench::rows("rime-majority", &setting, &[meter]).iter().find(|r| r.what == what).unwrap().value
}

fn main() {
    let given: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let [t, n, key, count] = if given.is_empty() { [7, 10, 0, 200] } else { given.try_into().unwrap() };
    let row = Row::find(t as u16, n as u16, 0).unwrap();
    let mut meter = Meter::new(row.parties()).with_long_steps();
    let dealt = demo::run_checking(&mut meter, &row, 20, Seeds::Run(key)).unwrap();
    let short = row_value(&row, meter, "bytes-later");
    let mut meter = Meter::new(row.parties()).with_long_steps();
    let before = demo::TRIED.load(Ordering::Relaxed);
    let (mut bytes, mut sessions, mut rounds, mut last) = (Vec::new(), Vec::new(), Vec::new(), [0; 3]);
    for k in 0..count {
        let seeds = Seeds::Run(((key + 1) << 32) + k);
        demo::sign_all(&mut meter, &row, &dealt.group, &dealt.parties, 1, seeds, false).unwrap();
        let (ahead, online) = (meter.of(Phase::Offline), meter.of(Phase::Online));
        let most = ahead.sent.iter().zip(&online.sent).map(|(a, b)| a + b).max().unwrap();
        let now = [most, online.begun, online.rounds];
        for (list, i) in [(&mut bytes, 0), (&mut sessions, 1), (&mut rounds, 2)] {
            list.push((now[i] - last[i]) as f64);
        }
        last = now;
    }
    let fits = count as f64 / (demo::TRIED.load(Ordering::Relaxed) - before) as f64;
    let ((b, eb), (s, es), (r, er)) = (mean(&bytes), mean(&sessions), mean(&rounds));
    let accept = row_value(&row, meter, "accept");
    println!(
        "{t} of {n}, key {key}: first 20 messages {short:.0} B | {count} more: {b:.0} +- {eb:.0} B, \
         {s:.3} +- {es:.3} sessions of {} attempts, {r:.2} +- {er:.2} rounds online, all accept {accept:.4}, \
         the format fits {fits:.3}",
        row.attempts()
    );
}
