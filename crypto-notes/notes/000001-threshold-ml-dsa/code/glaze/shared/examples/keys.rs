//! Measurements of keys. cargo run --release -p pingo --example keys -- WHAT T N ACTIVE [COUNT]
//!   deal      time of the dealer for one signer set, and the variance of its rests in units of the key's widths
//!   load      time and peak memory of one party, on one thread, to load a signer set from its seeds (Linux)
//!   pass      the share of COUNT dealt keys whose rests pass the check in all sets that can be active
//!   generate  bytes, rounds and time of key generation
#[allow(dead_code)]
#[path = "../tests/common/keys.rs"]
mod keys;

use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase};
use pingo::params::row;
use pingo::{ramp, shape};
use rayon::prelude::*;
use std::time::Instant;

fn memory(what: &str) -> String {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status.lines().find(|l| l.starts_with(what)).unwrap_or("").split_whitespace().collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: Vec<usize> = args.iter().skip(2).map(|a| a.parse().unwrap_or(0)).collect();
    let known = args.get(1).is_some_and(|a| ["deal", "load", "pass", "generate"].contains(&&a[..]));
    let Some(row) = n.get(..3).filter(|_| known).and_then(|n| row(n[0], n[1], n[2])) else {
        eprintln!("use: keys deal | load | pass | generate T N ACTIVE [COUNT]");
        std::process::exit(2);
    };
    let (set, count): (Vec<usize>, _) = ((0..row.t).collect(), n.get(3).copied().unwrap_or(1) as u64);
    let (name, start) = (format!("{} of {}, {} active:", row.t, row.n, row.active), Instant::now());
    match &args[1][..] {
        "deal" => {
            let (mut sum, mut rests) = ([0i128; 2], 0.0);
            for s in 0..count {
                let Ok((_, keys)) = keys::deal(&row, &set, &fixed("deal", s)) else { continue };
                for t in keys.iter().flat_map(|k| k.turns.iter().flatten()) {
                    for (j, p) in t.shape.rest.iter().enumerate() {
                        let squares: i128 = p.iter().map(|&x| (x as i128).pow(2)).sum();
                        sum[usize::from(j >= 5)] += (squares << 32) / (t.shape.scale as i128).pow(2);
                    }
                    rests += 1.0;
                }
            }
            let sum = sum.map(|x| x as f64 / 2f64.powi(32));
            let v = [sum[0] / 1280.0 / 7.2 / 7.2 / rests, sum[1] / 1536.0 / 1.475 / 1.475 / rests];
            let each = start.elapsed().as_secs_f64() / count as f64;
            println!("{name} {each:.2} s a key, {rests} rests of variance {v:.4?}, {}", memory("VmHWM"));
        }
        "load" => {
            let store = keys::pieces(&row, &[], &fixed("deal", 0)).unwrap().store(0);
            // The peak counts from here on, so the dealer's work is left out.
            std::fs::write("/proc/self/clear_refs", "5").expect("the peak can be reset");
            let start = Instant::now();
            let seeds = store.group_seeds(&set).map(|_| start.elapsed().as_secs_f64()).unwrap();
            let start = Instant::now();
            let fine = store.key(&set).is_ok();
            let (all, bytes, peak) = (start.elapsed().as_secs_f64(), store.bytes().len(), memory("VmHWM"));
            println!("{name} {all:.3} s ({seeds:.3} s for seeds), check {fine}, {bytes} B of seeds, {peak}");
        }
        "pass" => {
            let sets = ramp::subsets(row.n, row.active);
            let passes = |s: u64| {
                let dealt = keys::pieces(&row, &[], &fixed("pass", s)).unwrap();
                let g = &dealt.group;
                (0..row.n).into_par_iter().all(|i| {
                    let mine: Vec<u64> = sets.iter().copied().filter(|a| (a >> i) & 1 == 1).collect();
                    let rests = dealt.store(i).shares(&mine).unwrap();
                    rests.iter().all(|r| shape::check(&g.d, &r.1, g.ramp.scale()).is_ok())
                })
            };
            let passed = (0..count).into_par_iter().filter(|&s| passes(s)).count();
            println!("{name} {passed} keys of {count} pass, {:.1} s", start.elapsed().as_secs_f64());
        }
        _ => {
            let mut meter = Meter::new(row.n);
            let done = keys::generate(&mut meter, &row, Seeds::Run(0), count).map(|_| ());
            let t = meter.of(Phase::Keygen);
            let (sent, got) = (t.sent.iter().max().unwrap(), t.received.iter().max().unwrap());
            let cpu = t.cpu.iter().fold(0.0, |m: f64, &x| m.max(x));
            println!(
                "{name} {done:?}, {} rounds, {sent} B sent, {got} B received, {cpu:.3} s a party",
                t.rounds
            );
        }
    }
}
