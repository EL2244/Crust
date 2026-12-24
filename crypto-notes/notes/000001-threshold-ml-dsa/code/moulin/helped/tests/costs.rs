//! The exact bytes that parties send at 3 of 5 with f = 2. With the sealed layer on, calc/moulin/majority-costs.py holds the same
//! lines against a closed count.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_helped::committee::batch;

#[test]
fn each_phase_sends_what_the_count_says() {
    let (mut world, mut meter) = (run::World::unsealed(10, Seeds::Fixed("costs")), Meter::new(10));
    let (committee, next) = (world.committee(3, 2, 0, 5), world.committee(3, 2, 5, 5));
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[1, 2, 3], 4, 0, 0).unwrap();
    let mut ready = world.prepare(&mut meter, &shared, 0, &task).ok().unwrap();
    let number = ready.batch().left()[0];
    world.sign_short(&mut meter, &mut ready, 0, &task, &[number], b"\0\0m").ok().unwrap();
    world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 5).ok().unwrap();
    let keygen = meter.of(Phase::Keygen).sent[0] / meter.of(Phase::Keygen).begun;
    let (batch, online) = (&meter.of(Phase::Offline).sent[..5], meter.of(Phase::Online).sent[0]);
    let reshare = [meter.of(Phase::Reshare).sent[0], meter.of(Phase::Reshare).sent[5]];
    println!(
        "keygen 3 5 0 {keygen}\nhelped signer/helper 3 5 4 {batch:?} {online}\nreshare old/new 3 5 0 {reshare:?}"
    );
    assert_eq!(batch, [2_328_095, 2_328_095, 2_328_095, 2_392_615, 2_392_615]);
    assert_eq!((keygen, online, reshare), (456_441, 11_576, [129_610, 12_624]));
}
