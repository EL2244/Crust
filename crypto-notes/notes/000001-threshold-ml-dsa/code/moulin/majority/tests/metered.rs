//! The lines of calc/moulin/_majority_meter.txt that name no other crate, against the meter, with the sealed layer on.
#![allow(clippy::result_large_err)]
mod common;
use common::run;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_majority::committee::Task;
use moulin_majority::select::Selector;

/// Prints one line, and tests it against the file.
fn line(what: &str, t: usize, n: usize, attempts: usize, bytes: u64) {
    let found = format!("{what} {t} {n} {attempts} {bytes}");
    println!("{found}");
    assert!(
        include_str!("../../../calc/moulin/_majority_meter.txt").lines().any(|line| line == found),
        "{found}"
    );
}

fn cell(t: usize, n: usize, signs: bool) {
    let (mut world, mut meter) = (run::World::new(2 * n, Seeds::Fixed("costs")), Meter::new(2 * n));
    let (committee, next) = (world.committee(t, 0, n), world.committee(t, n, n));
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    line("keygen", t, n, 0, meter.of(Phase::Keygen).sent[0] / meter.of(Phase::Keygen).begun);
    let set = Vec::from_iter(1..=t as u8);
    world.reshare(&mut meter, &shared, 0, &set, &next, n).ok().unwrap();
    line("reshare", t, n, 0, meter.of(Phase::Reshare).sent[0]);
    for attempts in [4, 32] {
        let pick = Selector::new(n, t, attempts).pick(&Vec::from_iter(1..=n as u8)).unwrap();
        let (wide, k, w) = Selector::new(n, t, attempts).widen(&pick);
        for (what, set, k, w) in [("plain", &set, 0, 0), ("packed", &wide, k, w)] {
            if what == "packed" && k == 0 {
                continue;
            }
            let (mut meter, task) = (Meter::new(2 * n), Task::batch(&shared, set, attempts, k, w).unwrap());
            let mut batch = world.prepare(&mut meter, &shared, 0, task.clone()).ok().unwrap();
            line(what, t, n, attempts, meter.of(Phase::Offline).sent[0]);
            if signs && what == "plain" && attempts == 32 {
                // An attempt that is accepted sends in all six rounds.
                let signed = batch.left().into_iter().find_map(|number| {
                    let (mut meter, message) = (Meter::new(2 * n), run::framed(b"", b"m"));
                    let found =
                        world.sign(&mut meter, &mut batch, 0, &task, &[number], &message).ok().unwrap();
                    (!found.is_empty()).then(|| meter.of(Phase::Online).sent[0])
                });
                line("signs", t, n, 1, signed.unwrap());
            }
        }
    }
}

#[test]
fn three_of_five_send_the_bytes_of_the_file() {
    cell(3, 5, true);
}

#[test]
#[ignore = "slow"]
fn larger_cells_send_the_bytes_of_the_file() {
    cell(7, 10, true);
    cell(17, 25, false);
}
