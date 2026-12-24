//! The driver books the coordinator's rounds. Parties run on other threads, and a byte that this thread takes
//! costs one second. The task is formed ahead, and it and the driver's lists and copies are not booked.
#![allow(clippy::result_large_err)]
#[path = "../../unaided/tests/common/held.rs"]
mod held;
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_helped::committee::batch;

#[test]
fn a_batch_is_booked() {
    let (mut world, mut meter) = (run::World::new(5, Seeds::Fixed("booked")), Meter::new(5));
    let committee = world.committee(3, 2, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[1, 2, 3], 4, 0, 0).unwrap();
    let taken = held::priced(|| drop(world.prepare(&mut meter, &shared, 0, &task).ok().unwrap()));
    let apart = taken - meter.of(Phase::Offline).coordinator_cpu;
    assert!(apart < 32e3, "{apart} of {taken}");
}
