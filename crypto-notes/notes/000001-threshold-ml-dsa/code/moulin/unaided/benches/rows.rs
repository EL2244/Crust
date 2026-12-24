//! Benchmark rows of unaided Moulin by the rules of benchmarks/README.md: whole runs from fresh keys, by cell, for FIPS 204's
//! key, the lopsided key and FIPS 204's key with the narrow dithers. A batch of 4 gives the first signature's costs,
//! and batches of 32 the later ones. Words key=NAME and batch=4|32 select, and 67-of-100 runs one repeat.
//! Under the feature carries the word products=carries runs the engine Carried, and products=lattice the other one.
//! Rows that end in -batch give bytes and time of one batch that was begun, at its busiest party, and cpu-party-string
//! the time that a signer spends once on the reference string for batches.
//! The row void gives the share of prepared attempts that were void, store-pool a ready batch, were it written out,
//! and table-bytes the memory of the reference string that batches read.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/common/held.rs"]
mod held;

use common::Outcome;
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench, stock};
use moulin_unaided::engine::Lattice;

/// The value of each word name=value among the arguments.
fn words(name: &str) -> Vec<String> {
    let prefix = format!("{name}=");
    std::env::args().filter_map(|a| a.strip_prefix(&prefix).map(str::to_string)).collect()
}

/// Rows for one batch that was begun, at its busiest party.
fn for_a_batch(setting: &Setting, meters: &[Meter], outcomes: &[Outcome]) {
    let each = |of: fn(&Tally) -> f64| {
        Vec::from_iter(meters.iter().map(|m| m.of(Phase::Offline)).map(|t| (of(t), t.begun)))
    };
    let sent = each(|t| t.sent.iter().copied().max().unwrap_or(0) as f64);
    let received = each(|t| t.received.iter().copied().max().unwrap_or(0) as f64);
    Row::mean("moulin-unaided", setting, "bytes-batch", "B", &sent).print();
    Row::mean("moulin-unaided", setting, "in-bytes-batch", "B", &received).print();
    let runs = || meters.iter().zip(outcomes);
    let cpu = Vec::from_iter(runs().map(|(m, made)| (made.batch_time(m), m.of(Phase::Offline).begun)));
    Row::median("moulin-unaided", setting, "cpu-party-batch", &cpu).print();
    let string = Vec::from_iter(outcomes.iter().map(|made| (made.expansion, 1)));
    Row::median("moulin-unaided", setting, "cpu-party-string", &string).print();
    Row::median("moulin-unaided", setting, "cpu-coordinator-batch", &each(|t| t.coordinator_cpu)).print();
}

fn main() {
    let quick = bench::quick();
    let cells =
        if quick { vec![(2, 3)] } else { bench::cells(&[(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]) };
    let (keys, batches, products) = (words("key"), words("batch"), words("products"));
    #[cfg(feature = "carries")]
    let run = match products == ["carries"] {
        true => common::run::<moulin_unaided::engine::Carried>,
        false => common::run::<Lattice>,
    };
    #[cfg(not(feature = "carries"))]
    let run = common::run::<Lattice>;
    assert!(cfg!(feature = "carries") || products != ["carries"], "the word needs the feature carries");
    assert!(products.is_empty() || products == ["carries"] || products == ["lattice"], "carries or lattice");
    let all_keys = ["standard", "lopsided", "standard-narrow"];
    for (t, n) in cells {
        let repeats = if quick || n >= 100 { 1 } else { 3 };
        for key in all_keys {
            if (quick && key != "standard") || (!keys.is_empty() && !keys.iter().any(|k| k == key)) {
                continue;
            }
            // The lopsided key has one set up to 32 signers and another above.
            let set = match key {
                "standard" => 0,
                "lopsided" if t <= 32 => 1,
                "lopsided" => 2,
                _ => 3,
            };
            for attempts in [4u8, 32] {
                if (quick && attempts != 4)
                    || (!batches.is_empty() && !batches.iter().any(|b| *b == attempts.to_string()))
                {
                    continue;
                }
                let mut setting =
                    Setting::new(t, n, t - 1).with("batch", attempts as usize).with_text("key", key);
                if products == ["carries"] {
                    setting = setting.with_text("products", "carries");
                }
                let signatures = if attempts == 4 || quick { 1 } else { 32 };
                let mut meters: Vec<Meter> = (0..repeats).map(|_| Meter::new(n)).collect();
                let mut outcomes = Vec::new();
                for (r, meter) in meters.iter_mut().enumerate() {
                    let outcome = run(meter, t, n, set, signatures, attempts, Seeds::Run(r as u64));
                    outcomes.push(outcome.expect("a run signs"));
                }
                bench::report("moulin-unaided", &setting, &meters);
                let void = Vec::from_iter(outcomes.iter().map(Outcome::void_share));
                Row::mean("moulin-unaided", &setting, "void", "count", &void).print();
                for_a_batch(&setting, &meters, &outcomes);
                let outcome = outcomes.last().expect("one repeat at least");
                let pool = common::pool::batch_bytes(attempts as usize, t);
                Row::exact("moulin-unaided", &setting, "store-pool", pool, "B").print();
                let string =
                    held::by(|| common::string(&outcome.committee, &outcome.key, &outcome.signers, attempts));
                Row::exact("moulin-unaided", &setting, "table-bytes", string, "B").print();
                // A signature is a plain ML-DSA-65 signature, so a stock verifier's cost is the cost of verifying.
                let (key, signature) = (&outcome.public_key, &outcome.signatures[0]);
                // The driver signs the count of signatures before it, as eight bytes.
                let message = 0u64.to_le_bytes();
                Row::exact("moulin-unaided", &setting, "verify-bytes", signature.len(), "B").print();
                Row::time("moulin-unaided", &setting, "verify-time", || {
                    stock::ml_dsa(key, b"", &message, signature)
                })
                .print();
            }
        }
    }
}
