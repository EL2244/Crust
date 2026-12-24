//! Rows of the stateless signer for four parties (3 of 4, one corrupt), on the schedules of Table 1 of
//! proofs/stateless-four.md: a number of nonces live at once and of attempts a nonce in each session, on plan 1 of
//! the adder (two exchanges before the carry's), and the first schedule also on the serial plan 0. All parties are
//! honest; the coordinator is a process of its own, and rows of bytes count the busiest party. Keys come from a
//! dealer, and for the first schedule also from key generation with no trusted party.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Schedule, World, four_triples};
use harness::seed::Seeds;
use harness::{Meter, Row, Setting, bench};

/// Signs count messages from a fresh key on the seeds of one repeat, which a dealer splits or the parties generate.
fn run(repeat: u64, schedule: Schedule, count: usize, dealt: bool) -> Meter {
    let mut meter = Meter::new(4);
    let seeds = Seeds::Run(repeat);
    let mut world = if dealt { World::generate(seeds) } else { World::keygen(&mut meter, seeds) };
    meter.store(world.stored[0].len());
    for i in 0..count {
        let message = format!("message {i}");
        world.sign(&mut meter, b"", message.as_bytes(), schedule, &four_triples()).expect("a signature");
        meter.attempts(world.tested as u64, 1);
    }
    meter
}

fn main() {
    if cfg!(feature = "cheat") {
        return eprintln!("no row: rows count the library as it ships, without the test hooks");
    }
    let quick = bench::quick();
    let (repeats, count) = if quick { (1, 2) } else { (4, 40) };
    let schedules: &[Schedule] = if quick {
        &[Schedule { plan: 1, nonces: 1, spare: 0, attempts: 2 }]
    } else {
        &[
            Schedule { plan: 1, nonces: 1, spare: 0, attempts: 2 },
            Schedule { plan: 1, nonces: 1, spare: 1, attempts: 4 },
            Schedule { plan: 1, nonces: 2, spare: 0, attempts: 4 },
            Schedule { plan: 1, nonces: 2, spare: 0, attempts: 8 },
            Schedule { plan: 1, nonces: 4, spare: 0, attempts: 12 },
            Schedule { plan: 0, nonces: 1, spare: 0, attempts: 2 },
        ]
    };
    for &s in schedules {
        let plan = if s.plan == 1 { "two-exchanges" } else { "serial" };
        let setting = Setting::new(3, 4, 1)
            .with("nonces", s.nonces)
            .with("spare", s.spare)
            .with("attempts", s.attempts)
            .with_text("plan", plan);
        let meters: Vec<Meter> = (0..repeats).map(|r| run(r, s, count, true)).collect();
        bench::report("stateless-four", &setting, &meters);
        if s.plan == 1 && s.nonces == 1 && s.attempts == 2 {
            let meters: Vec<Meter> = (0..repeats).map(|r| run(r, s, count, false)).collect();
            bench::report("stateless-four", &setting.with_text("keys", "generated"), &meters);
        }
    }
    let setting = Setting::new(3, 4, 1);
    let mut world = World::generate(Seeds::Run(99));
    let mut meter = Meter::new(4);
    let schedule = Schedule { plan: 1, nonces: 1, spare: 0, attempts: 2 };
    let (sig, _) = world.sign(&mut meter, b"", b"verify", schedule, &four_triples()).expect("a signature");
    Row::exact("stateless-four", &setting, "verify-bytes", sig.len(), "B").print();
    Row::time("stateless-four", &setting, "verify-time", || {
        mldsa::verify(mldsa::Set::MlDsa65, &world.pk, b"", b"verify", &sig)
    })
    .print();
}
