//! The share of attempts for which the coordinator names an offset, on each row and on the matrix of the stored
//! file. It runs on request, and ATTEMPTS sets the least count for each row.
mod common;

use common::world::{World, ids};
use harness::Meter;
use harness::seed::Seeds;

/// Runs sessions through Open, and gives the attempts that got an offset and all attempts.
fn named(w: &mut World, least: usize) -> [usize; 2] {
    let (set, each) = (w.last_set(), w.lead().group().row().attempts());
    let (mut got, mut all, mut meter) = (0, 0, Meter::new(w.hosts.len()));
    w.meet(set);
    while all < least {
        w.begun += 1;
        let (s, r) = w.lead().begin(set, &w.seeds.get("session", 0, w.begun)).unwrap();
        let replies = w.round(&mut meter, &ids(set), &r).ok().unwrap();
        let (s, r) = s.committed(w.lead(), &replies).unwrap();
        let replies = w.round(&mut meter, &ids(set), &r).ok().unwrap();
        let s = s.opened(w.lead(), &replies).unwrap().0;
        (got, all) = (got + s.in_play(), all + each);
        w.expire(set, &s);
    }
    [got, all]
}
fn show(name: &str, got: usize, all: usize) -> f64 {
    let share = got as f64 / all as f64;
    let error = (share * (1.0 - share) / all as f64).sqrt();
    println!("{name}: {got} of {all} attempts get an offset, {share:.4} with a standard error of {error:.4}");
    share
}

#[test]
#[ignore = "a measurement"]
fn nearly_all_attempts_get_an_offset() {
    let least = std::env::var("ATTEMPTS").ok().and_then(|s| s.parse().ok()).unwrap_or(200);
    let rows = [1, 2, 5, 9, 10, 12, 13, 14, 17];
    let run = |row: u8| {
        let mut w = World::on(96 + row, Seeds::Run(7), 0);
        let plain = named(&mut World::new(&w.keys, &common::files::unit(), Seeds::Run(8), 0), 40);
        [named(&mut w, least), plain]
    };
    let counts: Vec<_> = std::thread::scope(|s| {
        let start = |row| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, move || run(row));
        let jobs: Vec<_> = rows.iter().map(|&row| start(row).unwrap()).collect();
        jobs.into_iter().map(|job| job.join().unwrap()).collect()
    });
    for (row, c) in rows.iter().zip(&counts) {
        show(&format!("row {row}"), c[0][0], c[0][1]);
    }
    let sum = |file: usize, k: usize| counts.iter().map(|c| c[file][k]).sum::<usize>();
    assert!(show("all rows", sum(0, 0), sum(0, 1)) > 0.95);
    assert!(show("control, a file that centres nothing", sum(1, 0), sum(1, 1)) < 0.05);
}
