//! The whole check of one party of a dealt key, on all sets, with processor time and peak memory.
//! cargo run --release -p glaze-groups --example check -- ROW [PARTY DEPTH THREADS KEY WIDER]
//! PARTY 99 checks all parties in turn and ends the deal. THREADS 1 names the kind of a failure. THREADS 0 runs the
//! first job alone, which is the largest if the row is for T signers, and then times single draws and checks. A number
//! above 0 for KEY fixes the deal, so that runs for all parties check one key. 0 deals a fresh key. As a control, WIDER
//! scales the variances of all copies, in thousandths. The folder runs holds reports.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/cases/counted.rs"]
mod counted;

use glaze_groups::class::{self, Class};
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Table};
use glaze_groups::sets;
use harness::meter::measured;

/// The most memory that this process has held, in GB.
fn peak() -> f64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap_or_default();
    line.split_whitespace().next().and_then(|x| x.parse::<f64>().ok()).unwrap_or(0.0) * 1024.0 / 1e9
}

/// The processor time, in ms, of one draw of a copy with its sum, and of KeyCheck on a rest that was just read.
fn rates(class: &Class, table: &Table, i: usize) -> [f64; 2] {
    let (n, row, times) = (class.n(), class.rows()[0], 50);
    let set =
        |from: usize| (0..class.t() - 1).fold(1 << i, |s, x| s | 1 << ((i + 1 + (from + x) % (n - 1)) % n));
    let form = || Vec::from_iter((0..n - 1).map(|from| table.rest(set(from)).expect("a rest")));
    let ((formed, forming), numbers) = (measured(form), glaze_joined::rows::follows(&row).check);
    let design = |rest| (0..times).filter(|_| glaze::key::design(&row.core, &numbers, rest).is_ok()).count();
    let (passed, checking) = measured(|| formed.iter().map(design).sum::<usize>());
    assert_eq!(passed, times * (n - 1), "the rests pass");
    let draws = (n - 1) * counted::copies(class, 0, class.m() - 1);
    [1e3 * forming.0 / draws as f64, 1e3 * checking.0 / passed as f64]
}

fn main() {
    let word = |at: usize, or: usize| std::env::args().nth(at).map_or(or, |x| x.parse().expect("a number"));
    let (row, party, depth) = (word(1, common::SMALL as usize), word(2, 0), word(3, 2));
    let (threads, key, wider) = (word(4, 8), word(5, 0) as u64, word(6, 1000) as u64);
    let class = common::class(&[row as u8], &[]).widened(wider);
    let seed = if key == 0 { harness::seed::fresh() } else { harness::seed::fixed("check", key) };
    let deal = Deal::new(&class, &[5; 64], &seed).expect("a deal");
    let name = format!("row {row}, key {}", harness::hex(&deal.record().kid()[..6]));
    let mut passes = Vec::new();
    for i in if party == 99 { 0..class.n() } else { party..party + 1 } {
        let (table, mut jobs) = (deal.table(i).expect("a table"), rests::jobs(&class, i, depth));
        jobs.truncate(if threads == 0 { 1 } else { jobs.len() });
        let run = || match threads {
            0 | 1 => {
                Result::from_iter(jobs.iter().map(|&job| table.check(job))).map_err(|why| format!("{why:?}"))
            }
            _ => common::check(&class, &table, i, depth, 1, threads).ok_or("a job".to_string()),
        };
        let (seen, (cpu, wall)): (Result<Vec<_>, _>, _) = measured(run);
        let said = match &seen {
            Ok(seen) => {
                let (of, made) = (rests::count(&class, i), counted::drawn(&class, i, &jobs));
                format!(
                    "{} of {of} rests pass; jobs {}, copies by count {made}",
                    common::count(seen),
                    jobs.len()
                )
            }
            Err(why) => format!("{why} fails"),
        };
        println!(
            "{name}, party {i}, depth {depth}, threads {threads}: {said}; processor {cpu:.0} s, elapsed {wall:.0} s, \
             peak {:.2} GB",
            peak()
        );
        if threads == 0 && seen.is_ok() && class.signs(class.t()) {
            let [draw, check] = rates(&class, &table, i);
            println!("{name}, party {i}: on single rests, {draw:.3} ms a copy and {check:.3} ms a check");
        }
        passes.extend(seen.unwrap_or_default());
    }
    if party == 99 {
        println!(
            "{name}: the deal {}",
            if deal.finish(&passes).is_some() { "ends with stores" } else { "is refused" }
        );
    }
}
