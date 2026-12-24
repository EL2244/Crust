//! Benchmark rows: bytes, rounds and processor time of one batch among 2f + 1 parties on dealt keys. The batch gates
//! has 2^20 products of bits in 16 layers. The batch ties has f dealers with 2^15 residues each, their bits, an adder
//! and the link.
//! cargo bench -p seed-engine --bench rows [-- quick | T-of-N ...] [streams=keccak | streams=whitened, under that feature]
#[path = "../tests/common/mod.rs"]
mod common;

use common::programs::{Adder, Products};
use common::{End, Play, dealt, honest, parties, terms};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use seed_engine::keys::{Long, Terms};

const DESIGN: &str = "seed-engine";

fn rows(terms: &Terms, setting: &Setting, program: &dyn Play, check: &dyn Fn(&End)) {
    let mut tallies = Vec::new();
    for run in 0..if bench::quick() { 1 } else { 5 } {
        let (mut m, seeds) = (Meter::new(terms.n), Seeds::Run(run));
        check(&honest(&mut m, &dealt(terms, seeds), program, seeds, 0).expect("a pass"));
        tallies.push(m.of(Phase::Offline).clone());
    }
    let over = |of: &dyn Fn(&Tally) -> f64| tallies.iter().map(|t| (of(t), 1)).collect::<Vec<_>>();
    let most = |counts: &[u64]| counts.iter().copied().max().unwrap() as f64;
    Row::mean(DESIGN, setting, "bytes-batch", "B", &over(&|t| most(&t.sent))).print();
    Row::mean(DESIGN, setting, "in-bytes-batch", "B", &over(&|t| most(&t.received))).print();
    Row::mean(DESIGN, setting, "rounds-batch", "count", &over(&|t| t.rounds as f64)).print();
    Row::median(DESIGN, setting, "cpu-party-batch", &over(&|t| t.cpu.iter().copied().fold(0.0, f64::max)))
        .print();
    Row::median(DESIGN, setting, "cpu-coordinator-batch", &over(&|t| t.coordinator_cpu)).print();
    Row::median(DESIGN, setting, "wall-batch", &over(&|t| t.wall)).print();
}

fn main() {
    let keccak = std::env::args().any(|a| a == "streams=keccak");
    let form = if keccak { (Long::Keccak, "keccak") } else { (Long::Aes, "aes") };
    #[cfg(feature = "whitened")]
    let form =
        if std::env::args().any(|a| a == "streams=whitened") { (Long::Whitened, "whitened") } else { form };
    for (t, n) in bench::cells(&[(2, 3), (3, 5), (5, 9), (7, 13), (9, 17)]) {
        let terms = Terms { long: form.0, ..terms(n, t - 1) };
        let setting = Setting::new(t, n, t - 1).with_text("streams", form.1);
        let gates = Products::new(&terms, parties(t - 1, n, n), 1 << 16, 16).expect("a program");
        let named = setting.clone().with_text("batch", "gates").with("rows", gates.plan.rows().0);
        rows(&terms, &named, &gates, &|end| assert_eq!(gates.wrong(end), 0));
        let ties = Adder::new(&terms, parties(t - 1, n, n), 1 << 15).expect("a program");
        let named = setting.with_text("batch", "ties").with("rows", ties.plan.rows().0);
        rows(&terms, &named, &ties, &|end| ties.check(end));
    }
}
