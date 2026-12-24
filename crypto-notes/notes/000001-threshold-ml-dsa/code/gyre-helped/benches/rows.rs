//! Benchmark rows of helped Gyre: whole runs from key generation on, with f = T - 1.
//! cargo bench -p gyre-helped --bench rows -- quick, or -- 9-of-25 (names of cells), or with no argument for all.
//! Setting A (the holders help) at 2 of 3, 3 of 5, 7 of 13, 9 of 25, 13 of 25 and 34 of 100; setting B (25 helpers,
//! 8 of them corrupt at most, hold no key) at 17 of 25. The row void gives the share of lanes that were void, and
//! store-pool the attempts of one batch as a signer holds them in memory.
#[path = "../tests/support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};
use run::Cell;

/// The cells: T, N, and the run's shape. k is the most lanes that 2 (h + k - 1) < m allows, and a batch holds
/// about the given number of attempts.
fn cell(t: usize, n: usize, attempts: usize) -> Cell {
    if (t, n) == (17, 25) {
        return Cell::b(17, 25, 25, 8, 5, attempts.div_ceil(5));
    }
    let h = t - 1;
    let k = ((n - 1) / 2 + 1 - h).min(h + 1);
    Cell::a(t, n, k, attempts.div_ceil(k))
}

const SUPPORTED: [(usize, usize); 7] = [(2, 3), (3, 5), (7, 13), (9, 25), (13, 25), (17, 25), (34, 100)];

fn main() {
    // Runs sign at least this many messages, and then spend their last batch.
    let (repeats, signatures, attempts) = if bench::quick() { (1, 1, 8) } else { (3, 17, 32) };
    for (t, n) in bench::cells(&SUPPORTED) {
        let c = cell(t, n, attempts);
        let mut setting =
            Setting::new(t, n, t - 1).with("m", c.m).with("h", c.h).with("k", c.k).with("groups", c.groups);
        if !c.shared {
            setting = setting.with_text("helpers", "keyless");
        }
        let mut meters: Vec<Meter> = (0..repeats).map(|_| Meter::new(c.parties())).collect();
        let (mut last, mut void, mut pool) = (None, Vec::new(), Vec::new());
        for (repeat, meter) in meters.iter_mut().enumerate() {
            let out = run::run_with(meter, &c, signatures, true, Seeds::Run(repeat as u64))
                .expect("an honest run signs");
            void.push((out.void as f64, out.void + out.attempts));
            pool.push((out.pool as f64, 1));
            last = Some(out);
        }
        bench::report("gyre-helped", &setting, &meters);
        Row::mean("gyre-helped", &setting, "void", "count", &void).print();
        Row::mean("gyre-helped", &setting, "store-pool", "B", &pool).print();
        let out = last.unwrap();
        let (message, sig) = &out.signed[0];
        Row::exact("gyre-helped", &setting, "verify-bytes", sig.len(), "B").print();
        Row::time("gyre-helped", &setting, "verify-time", || {
            harness::stock::ml_dsa(&out.pk, b"", message, sig)
        })
        .print();
    }
}
