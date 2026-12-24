//! Benchmark rows. Costs of the session are divided by the number of rows of the table.
#[path = "../tests/common/mod.rs"]
mod common;
use common::*;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use varve::{HashedHead, Plan};

const DESIGN: &str = "varve";

fn cell(n: usize, views: usize, late: usize, repeats: usize) {
    let new = |run: usize| World::new(n, Plan::plain(views), Seeds::Run(run as u64));
    let world = new(repeats - 1);
    let setup = &world.setup;
    let setting = Setting::new(setup.t, n, setup.f).with("views", views).with("late", late);
    let late: Vec<u16> = (0..late).map(|k| (n - k) as u16).collect();
    let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
    let mut last = None;
    for (run, meter) in meters.iter_mut().enumerate() {
        // The last run takes the world whose join lists the voters read below.
        let other = (run + 1 < repeats).then(|| new(run));
        last = session(meter, other.as_ref().unwrap_or(&world), &late, &mut Calm).swap_remove(0);
    }
    let over = |of: &dyn Fn(&harness::meter::Tally) -> f64| -> Vec<(f64, u64)> {
        meters.iter().map(|m| (of(m.of(Phase::Offline)), views as u64)).collect()
    };
    let most = |counts: &[u64]| *counts.iter().max().unwrap() as f64;
    Row::mean(DESIGN, &setting, "bytes-offline", "B", &over(&|t| most(&t.sent))).print();
    Row::mean(DESIGN, &setting, "in-bytes-offline", "B", &over(&|t| most(&t.received))).print();
    let busiest = over(&|t| t.cpu.iter().copied().fold(0.0, f64::max));
    Row::median(DESIGN, &setting, "cpu-party-offline", &busiest).print();
    Row::median(DESIGN, &setting, "cpu-coordinator-offline", &over(&|t| t.coordinator_cpu)).print();
    Row::median(DESIGN, &setting, "wall-offline", &over(&|t| t.wall)).print();
    let rounds = meters[0].of(Phase::Offline).rounds as usize;
    Row::exact(DESIGN, &setting, "rounds-offline", rounds, "count").print();

    // The highest T parties vote, so that the late ones are among them.
    let table = last.unwrap().table;
    let (head, row) = (&table.head, &table.rows[0]);
    let voters: Vec<u16> = (setup.f + 1..=n).map(|j| j as u16).collect();
    let voter = |j: u16| world.voter(j, &table).unwrap();
    let fields: Vec<_> = voters.iter().map(|&j| voter(j).field(setup, head, row, 1).unwrap()).collect();
    let (top, longest) = (voter(n as u16), fields.last().unwrap());
    let table_bytes = table.to_bytes().len() as f64;
    Row::mean(DESIGN, &setting, "store", "B", &[(table_bytes, views as u64)]).print();
    Row::exact(DESIGN, &setting, "row-bytes", row.to_bytes().len(), "B").print();
    Row::exact(DESIGN, &setting, "bytes-online", longest.len(), "B").print();
    Row::exact(DESIGN, &setting, "verify-bytes", fields.iter().map(Vec::len).sum(), "B").print();
    let path = head.to_bytes().len() + row.to_bytes().len() + table.path(1).concat().len();
    Row::exact(DESIGN, &setting, "verify-bytes-table", path, "B").print();
    Row::time(DESIGN, &setting, "cpu-party-online", || top.field(setup, head, row, 1).unwrap()).print();
    let hashed = HashedHead::new(head.clone());
    let check = || row.check_hashed(setup, &hashed, 1, n as u16, longest).unwrap();
    Row::time(DESIGN, &setting, "verify-time-vote", check).print();
    Row::time(DESIGN, &setting, "verify-time", || row.open_seed(setup, head, 1, &voters, &fields).unwrap())
        .print();
}

fn main() {
    if bench::quick() {
        return cell(4, 256, 1, 1);
    }
    // The views are as many as one process can hold for all parties at once.
    for (n, calm, late) in [
        (4, 16384, 16384),
        (7, 16384, 16384),
        (10, 16384, 16384),
        (25, 16384, 8192),
        (37, 8192, 2048),
        (100, 2048, 128),
    ] {
        if bench::cells(&[(n - (n - 1) / 3, n)]).is_empty() {
            continue;
        }
        cell(n, calm, 0, 3);
        cell(n, late, (n - 1) / 3, 3);
    }
}
