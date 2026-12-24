//! The driver books the coordinator's rounds. Parties run on other threads, and a byte that this thread takes
//! costs one second.
#[path = "../../unaided/tests/common/held.rs"]
mod held;
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_lines::batch::Lines;

#[test]
fn a_block_is_booked() {
    let (mut world, mut meter) = (run::majority::World::new(4, Seeds::Fixed("booked")), Meter::new(4));
    let committee = world.committee(3, 0, 4);
    let shared = world.keygen(&mut Meter::new(4), &committee, 0).ok().unwrap();
    let taken = held::priced(|| {
        let set = [1, 2, 3, 4];
        let made = run::prepare::<Lines<run::Small>>(&mut world, &mut meter, &shared, &run::SMALL, &set, 0);
        drop(made.ok().unwrap());
    });
    let apart = taken - meter.of(Phase::Offline).coordinator_cpu;
    assert!(apart < 100e3, "{apart} of {taken}");
}
