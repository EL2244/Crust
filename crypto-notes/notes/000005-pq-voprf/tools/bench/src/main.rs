//! bench base|v3|v4 time|check [FILTER]: prints one line per case: name, microseconds per call, checksum.
use std::time::Instant;
use sylvanite_ct::cpu::{Level, level, limit};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let want = match a[1].as_str() {
        "v4" => Level::V4,
        "v3" => Level::V3,
        _ => Level::Base,
    };
    limit(want);
    eprintln!("level {:?}", level());
    for (name, setup) in sylvanite_bench::cases() {
        if a.get(3).is_some_and(|f| !name.contains(f)) {
            continue;
        }
        let mut run = setup();
        let first = run();
        let mut best = f64::NAN;
        if a[2] == "time" {
            let mut time = |n: u32| {
                let t = Instant::now();
                for _ in 0..n {
                    std::hint::black_box(run());
                }
                t.elapsed().as_secs_f64()
            };
            let mut n = 1;
            while time(n) < 0.004 {
                n *= 2;
            }
            let start = Instant::now();
            let more = |r: &u32| *r < 4 || start.elapsed().as_secs_f64() < 1.0;
            best = (0..60).take_while(more).map(|_| time(n) / n as f64 * 1e6).fold(f64::MAX, f64::min);
        }
        println!("{name}\t{best:.3}\t{first:016x}");
    }
}
