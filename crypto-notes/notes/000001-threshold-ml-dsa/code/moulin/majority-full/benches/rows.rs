//! Benchmark rows for plain and packed preprocessing. Two settings show the trade between bytes and rounds: batches
//! of 32 attempts that run one at a time, and batches of 4 attempts that run side by side. All parties live in
//! one process, which takes 7 GB at 17 of 25 and 15 GB at 67 of 100.
#[path = "../tests/support/counted.rs"]
mod counted;
#[path = "../tests/support/mod.rs"]
mod support;

use counted::{rows, run};
use harness::seed::Seeds;
use harness::{Row, Setting, bench};

fn main() {
    // The cell 2 of 3 is left out, since a committee needs t of at least 3.
    for (t, n) in bench::cells(&bench::CELLS[1..]) {
        let f = (t - 1) / 2;
        // Large committees take long to simulate, so they run fewer repeats.
        let repeats = if bench::quick() {
            1
        } else if n > 25 {
            2
        } else {
            4
        };
        for (design, packed) in [("moulin-majority", false), ("moulin-packed", true)] {
            // Plan::widen packs from f = 3 on, so 3 of 5 has no packed row.
            if packed && f < 3 {
                continue;
            }
            for (attempts, parallel, batches) in [(32, 1, 1), (4, 4, 4)] {
                // The quick form leaves out batches of 32, to end within a minute.
                if bench::quick() && attempts > 4 {
                    continue;
                }
                let (cell, sizes) = ((t as u8, n as u8), (attempts, parallel, batches));
                let runs =
                    Vec::from_iter((0..repeats).map(|repeat| run(cell, packed, sizes, Seeds::Run(repeat))));
                let setting =
                    Setting::new(t, n, f).with("batch", runs[0].made as usize).with("parallel", parallel);
                let setting = setting.with_text("variant", "full").with_text("key", "fips");
                rows(design, &setting, runs).iter().for_each(Row::print);
            }
        }
    }
}
