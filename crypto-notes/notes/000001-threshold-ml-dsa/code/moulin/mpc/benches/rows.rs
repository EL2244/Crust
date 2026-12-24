//! The fixed costs of one session on the lattice engine: the smallest layout, one opening and the final check.
#[path = "../tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, Phase, Row, Setting, bench};
use moulin_mpc::engine::Lattice;

fn main() {
    for (t, n) in bench::cells(&bench::CELLS[..4]) {
        let (setting, mut meter) = (Setting::new(t, n, t - 1), Meter::new(t));
        common::run::<Lattice>(&mut meter, t, Seeds::Run(0)).expect("the honest run passes");
        let tally = meter.of(Phase::Offline);
        Row::exact("moulin-mpc", &setting, "bytes-session", tally.sent[0] as usize, "B").print();
        Row::exact("moulin-mpc", &setting, "rounds-session", tally.rounds as usize, "count").print();
        Row::median("moulin-mpc", &setting, "cpu-party-session", &[(tally.cpu[0], 1)]).print();
    }
}
