//! Benchmark rows: bytes, rounds and processor time of one batch with about 2^22 products of bits in 16 layers.
//! cargo bench -p large-engine --bench rows [-- quick | T-of-N ...]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{honest, set_up};
use harness::meter::Tally;
use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use large_engine::base::Ring;
use large_engine::points::Terms;
use large_engine::program::{Form, Program, Shape};

const DESIGN: &str = "seed-engine-large";

fn main() {
    for (t, n) in bench::cells(&[(5, 7), (17, 25), (34, 50), (67, 100)]) {
        let terms = Terms::most(n, (n - 1) / 3);
        let (mut p, count) =
            (Program::new(&terms), (1 << if bench::quick() { 10 } else { 18 }) / (4 * terms.slots));
        let mut x = p.source(Ring::Bit, Shape::Lanes, count);
        let y = p.source(Ring::Bit, Shape::Lanes, count);
        (0..16).for_each(|_| x = p.keep(Form { products: vec![(x, y)], linear: Some(y), star: None }));
        let (plan, mut tallies) = (p.finish().expect("a program"), Vec::new());
        let setting =
            Setting::new(t, n, terms.f).with("slots", terms.slots).with("rows", 64 * terms.slots * count);
        for run in 0..if bench::quick() { 1 } else { 3 } {
            let (mut m, seeds) = (Meter::new(n), Seeds::Run(run));
            let keys = set_up(&mut Meter::new(n), &terms, seeds).expect("pair keys");
            honest(&mut m, &keys, &plan, vec![(Vec::new(), Vec::new()); n], seeds);
            tallies.push(m.of(Phase::Offline).clone());
        }
        let over = |of: &dyn Fn(&Tally) -> f64| tallies.iter().map(|t| (of(t), 1)).collect::<Vec<_>>();
        let most = |counts: &[u64]| counts.iter().copied().max().unwrap() as f64;
        Row::mean(DESIGN, &setting, "bytes-batch", "B", &over(&|t| most(&t.sent))).print();
        Row::mean(DESIGN, &setting, "in-bytes-batch", "B", &over(&|t| most(&t.received))).print();
        Row::mean(DESIGN, &setting, "rounds-batch", "count", &over(&|t| t.rounds as f64)).print();
        let busiest = |t: &Tally| t.cpu.iter().copied().fold(0.0, f64::max);
        Row::median(DESIGN, &setting, "cpu-party-batch", &over(&busiest)).print();
        Row::median(DESIGN, &setting, "cpu-coordinator-batch", &over(&|t| t.coordinator_cpu)).print();
        Row::median(DESIGN, &setting, "wall-batch", &over(&|t| t.wall)).print();
    }
}
