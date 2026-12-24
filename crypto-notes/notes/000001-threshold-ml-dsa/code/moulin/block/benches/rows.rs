//! Benchmark rows by the rule of counting: whole runs from fresh keys, one block in each run. A party takes up to 1.5 GB.
//! The row store-pool gives a ready block, were it written out, and table-bytes the memory of a signer's tables.
//! The cells 2-of-3 and 17-of-25 run by default, and 3-of-5 and 7-of-10 when they are named. The word quick runs the
//! small suite of the tests, whose rows are marked and say nothing of the design.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../unaided/tests/common/held.rs"]
mod held;

use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench, stock};
use moulin_block::suite::Ten;
use moulin_block::{Eighteen, Suite};
use moulin_unaided::engine::{Lattice, long};

const DESIGN: &str = "block-sessions-ring";

fn rows<S: Suite>(setting: Setting, (t, n): (usize, usize), repeats: usize) {
    let (setting, mut last) = (setting.with("batch", S::PROFILE.attempts), None);
    let mut meters: Vec<Meter> = (0..repeats).map(|_| Meter::new(n)).collect();
    for (r, meter) in meters.iter_mut().enumerate() {
        let outcome = common::run::<Lattice, long::Lattice, S>(meter, (t, n), 1, Seeds::Run(r as u64));
        last = Some(outcome.expect("a run signs"));
    }
    bench::report(DESIGN, &setting, &meters);
    // The driver's first message is the number 0 in eight bytes.
    let (outcome, message) = (last.expect("one repeat at least"), 0u64.to_le_bytes());
    let (key, signature) = (&outcome.public_key, &outcome.signatures[0]);
    let pool = common::unaided::pool::batch_bytes(S::PROFILE.attempts, t);
    Row::exact(DESIGN, &setting, "store-pool", pool, "B").print();
    let tables = held::by(|| common::tables::<S>(&outcome.committee, &outcome.key, &outcome.signers));
    Row::exact(DESIGN, &setting, "table-bytes", tables, "B").print();
    Row::exact(DESIGN, &setting, "verify-bytes", signature.len(), "B").print();
    Row::time(DESIGN, &setting, "verify-time", || stock::ml_dsa(key, b"", &message, signature)).print();
}

fn main() {
    if bench::quick() {
        return rows::<Ten>(Setting::new(2, 3, 1).with_text("suite", "insecure-test"), (2, 3), 1);
    }
    let named = std::env::args().skip(1).any(|word| word.contains("-of-"));
    let cells = bench::cells(if named { &bench::CELLS[..4] } else { &[(2, 3), (17, 25)] });
    if cells.is_empty() {
        eprintln!("moulin-block has the cells 2-of-3, 3-of-5, 7-of-10 and 17-of-25");
    }
    for (t, n) in cells {
        rows::<Eighteen>(Setting::new(t, n, t - 1), (t, n), 3);
    }
}
