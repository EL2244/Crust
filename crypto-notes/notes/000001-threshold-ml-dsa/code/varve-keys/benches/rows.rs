//! Benchmark rows. Costs of the phase, and what the tails add to the session, are divided by the number of keys.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use varve::Plan;

const DESIGN: &str = "varve-keys";

fn cell(n: usize, count: usize) {
    let plan = Plan { views: count, spare: 0, first: 1, every: 1, count, timely: true };
    let (world, plain) =
        (World::new(n, plan, Seeds::Run(0)), World::new(n, Plan::plain(count), Seeds::Run(0)));
    let setting = Setting::new(world.setup.t, n, world.setup.f).with("keys", count);
    let (mut meter, mut bare) = (Meter::new(n), Meter::new(n));
    let (table, carries) = prepare_on(&mut meter, &world, &[]);
    prepare_on(&mut bare, &plain, &[]);
    let (made, _, voids) = keys(&mut meter, &world, &table, carries, &mut Calm).unwrap();
    assert!(voids.is_empty() && made.keys.iter().all(Option::is_some));
    let most = |counts: &[u64]| *counts.iter().max().unwrap() as f64;
    let (phase, session, without) =
        (meter.of(Phase::Keygen), meter.of(Phase::Offline), bare.of(Phase::Offline));
    let per = count as u64;
    Row::mean(DESIGN, &setting, "bytes-keygen", "B", &[(most(&phase.sent), per)]).print();
    Row::mean(DESIGN, &setting, "in-bytes-keygen", "B", &[(most(&phase.received), per)]).print();
    Row::mean(DESIGN, &setting, "bytes-offline", "B", &[(most(&session.sent) - most(&without.sent), per)])
        .print();
    let busiest = phase.cpu.iter().copied().fold(0.0, f64::max);
    Row::median(DESIGN, &setting, "cpu-party-keygen", &[(busiest, per)]).print();
    Row::exact(DESIGN, &setting, "rounds-keygen", phase.rounds as usize, "count").print();
}

fn main() {
    if bench::quick() {
        return cell(4, 2);
    }
    for (n, count) in [(4, 64), (10, 64), (25, 64), (37, 32), (100, 8)] {
        cell(n, count);
    }
}
