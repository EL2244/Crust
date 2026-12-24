//! The lines of calc/moulin/_majority_meter.txt that begin with helped, against the meter, with the sealed layer on.
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_helped::committee::batch;

/// Prints one line, and tests it against the file.
fn line(what: &str, t: usize, n: usize, attempts: usize, bytes: u64) {
    let found = format!("{what} {t} {n} {attempts} {bytes}");
    println!("{found}");
    assert!(
        include_str!("../../../calc/moulin/_majority_meter.txt").lines().any(|line| line == found),
        "{found}"
    );
}

#[test]
fn three_of_five_send_the_bytes_of_the_file() {
    let (mut world, mut meter) = (run::World::new(10, Seeds::Fixed("costs")), Meter::new(10));
    let (committee, next) = (world.committee(3, 2, 0, 5), world.committee(3, 2, 5, 5));
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    line("helped-keygen", 3, 5, 0, meter.of(Phase::Keygen).sent[0] / meter.of(Phase::Keygen).begun);
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[1, 2, 3], 4, 0, 0).unwrap();
    let mut ready = world.prepare(&mut meter, &shared, 0, &task).ok().unwrap();
    line("helped-signer", 3, 5, 4, meter.of(Phase::Offline).sent[0]);
    line("helped-helper", 3, 5, 4, meter.of(Phase::Offline).sent[4]);
    let number = ready.batch().left()[0];
    world.sign_short(&mut meter, &mut ready, 0, &task, &[number], b"\0\0m").ok().unwrap();
    line("helped-signs", 3, 5, 1, meter.of(Phase::Online).sent[0]);
    world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 5).ok().unwrap();
    line("helped-reshare-old", 3, 5, 0, meter.of(Phase::Reshare).sent[0]);
    line("helped-reshare-new", 3, 5, 0, meter.of(Phase::Reshare).sent[5]);
}

#[test]
#[ignore = "slow"]
fn nine_of_twenty_five_send_the_bytes_of_the_file() {
    let (mut world, mut meter) = (run::World::new(25, Seeds::Fixed("costs")), Meter::new(25));
    let committee = world.committee(9, 8, 0, 25);
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    line("helped-keygen", 9, 25, 0, meter.of(Phase::Keygen).sent[0] / meter.of(Phase::Keygen).begun);
    let mut selector = run::selector(&committee, 8);
    let pick = selector.pick(&Vec::from_iter(1..=25)).unwrap();
    let (set, k, w) = selector.widen(&pick);
    let task = batch(&shared, &set, &Vec::from_iter(1..=9), 8, k, w).unwrap();
    world.prepare(&mut meter, &shared, 0, &task).ok().unwrap();
    line("helped-packed", 9, 25, 8, *meter.of(Phase::Offline).sent.iter().max().unwrap());
}
