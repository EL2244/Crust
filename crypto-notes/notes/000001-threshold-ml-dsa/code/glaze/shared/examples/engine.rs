//! Bytes, rounds and processor time of the engine for a pool of 1,000 attempts.
//! Run: cargo run --release -p pingo --example engine [T N ACTIVE ATTEMPTS-OF-A-BLOCK]
#[allow(dead_code)]
#[path = "../tests/engine_support/mod.rs"]
mod engine_support;
use harness::Meter;
use harness::meter::Phase;
use pingo::engine::Layout;

fn main() {
    let a: Vec<usize> = std::env::args().skip(1).filter_map(|x| x.parse().ok()).collect();
    let rows =
        if a.len() == 4 { vec![(a[0], a[1], a[2], a[3])] } else { vec![(7, 10, 4, 5), (17, 25, 17, 10)] };
    for (t, n, active, attempts) in rows {
        let Some(row) = pingo::params::row(t, n, active).filter(|_| attempts > 0) else {
            eprintln!("use: engine [T N ACTIVE ATTEMPTS-OF-A-BLOCK]");
            std::process::exit(2);
        };
        let (layout, mut meter) = (Layout { blocks: 1000 / attempts, attempts }, Meter::new(t));
        let held = engine_support::group(&row, 1);
        let (mut clock, mut parts) = (std::time::Instant::now(), Vec::new());
        let out = engine_support::run(&mut meter, &held, &vec![[7; 64]; t], layout, 0, &mut |turn| {
            parts.push((turn.round, clock.elapsed().as_secs_f64()));
            clock = std::time::Instant::now();
        });
        assert!(out.iter().all(|x| x.is_ok()));
        let o = meter.of(Phase::Offline);
        let last = o.cpu.iter().sum::<f64>() / t as f64;
        // With METER_THREADS=1 these are the milliseconds of one signer in the rounds that take over one.
        let slow = parts.iter().map(|(r, s)| (r, 1e3 * s / t as f64)).filter(|x| x.1 > 1.0);
        println!("{}", slow.map(|(r, ms)| format!("round {r}: {ms:.0}")).collect::<Vec<_>>().join(", "));
        println!(
            "{t} of {n}, {active} active, {} attempts: sent {} B, received {} B, {} rounds, {last:.3} s a signer, {:.4} s coordinator",
            layout.count(),
            o.sent[0],
            o.received[0],
            o.rounds,
            o.coordinator_cpu
        );
    }
}
