//! The exact bytes that party 1 sends in each phase, once, as lines of what, T, N, attempts and bytes. The numbers are
//! those of the closed count behind code/calc/moulin/majority-costs.py (the file _majority_model.py), without the sealed layer.
#![allow(clippy::result_large_err)]
mod common;
#[path = "../../unaided/tests/common/held.rs"]
mod held;
#[path = "../support/void.rs"]
mod void;
use common::run;
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting};
use moulin_majority::committee::Task;
use moulin_majority::select::Selector;

/// The bytes that machine 0 sent in a phase.
fn sent(meter: &Meter, phase: Phase) -> u64 {
    meter.of(phase).sent[0]
}

/// Prints and checks one line.
fn line(what: &str, t: usize, n: usize, attempts: usize, bytes: u64, due: u64) {
    println!("{what} {t} {n} {attempts} {bytes}");
    assert_eq!(bytes, due, "{what} at {t} of {n}");
}

#[test]
fn each_phase_sends_what_the_count_says() {
    for (t, n, due) in
        [(3, 5, [388_813, 59_002, 1_726_401, 10_636]), (7, 10, [531_739, 67_758, 2_612_753, 10_172])]
    {
        let (mut world, mut meter) = (run::World::unsealed(2 * n, Seeds::Fixed("costs")), Meter::new(2 * n));
        let committee = world.committee(t, 0, n);
        let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
        line("keygen", t, n, 0, sent(&meter, Phase::Keygen) / meter.of(Phase::Keygen).begun, due[0]);
        let set = Vec::from_iter(1..=t as u8);
        let next = world.committee(t, n, n);
        world.reshare(&mut meter, &shared, 0, &set, &next, n).ok().unwrap();
        line("reshare", t, n, 0, sent(&meter, Phase::Reshare), due[1]);
        let task = Task::batch(&shared, &set, 4, 0, 0).unwrap();
        let mut batch = world.prepare(&mut meter, &shared, 0, task.clone()).ok().unwrap();
        line("plain", t, n, 4, sent(&meter, Phase::Offline), due[2]);
        // An attempt that is accepted sends in all six rounds.
        let mut signed = None;
        for number in batch.left() {
            let mut meter = Meter::new(2 * n);
            let signatures = world
                .sign(&mut meter, &mut batch, 0, &task, &[number], &run::framed(b"", b"m"))
                .ok()
                .unwrap();
            if !signatures.is_empty() && signed.is_none() {
                signed = Some(sent(&meter, Phase::Online));
            }
        }
        line("signs", t, n, 1, signed.expect("one of four attempts signs"), due[3]);
        let pick = Selector::new(n, t, 4).pick(&Vec::from_iter(1..=n as u8)).unwrap();
        let (set, k, w) = Selector::new(n, t, 4).widen(&pick);
        if k > 0 {
            let mut meter = Meter::new(2 * n);
            world.prepare(&mut meter, &shared, 0, Task::batch(&shared, &set, 4, k, w).unwrap()).ok().unwrap();
            line("packed", t, n, 4, sent(&meter, Phase::Offline), 1_772_545);
        }
    }
}

/// The sealed layer adds a tag for each other party and 48 bytes to each round from the third on, and a hash of each
/// expected tag to a last message.
#[test]
fn the_sealed_layer_adds_what_the_count_says() {
    let (mut world, mut meter) = (run::World::new(10, Seeds::Fixed("costs")), Meter::new(10));
    let (committee, next) = (world.committee(3, 0, 5), world.committee(3, 5, 5));
    let shared = world.keygen(&mut meter, &committee, 0).ok().unwrap();
    let keygen = sent(&meter, Phase::Keygen) / meter.of(Phase::Keygen).begun;
    line("sealed keygen", 3, 5, 0, keygen, 388_813 + 26 * (48 * 4 + 48));
    world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 5).ok().unwrap();
    line("sealed reshare", 3, 5, 0, sent(&meter, Phase::Reshare), 59_002 + 4 * (48 * 7 + 48) + 64 * 7);
    world.prepare(&mut meter, &shared, 0, Task::batch(&shared, &[1, 2, 3], 4, 0, 0).unwrap()).ok().unwrap();
    line("sealed plain", 3, 5, 4, sent(&meter, Phase::Offline), 1_726_401 + 17 * (48 * 2 + 48));
}

#[test]
fn a_refused_key_counts_in_the_cost_of_the_next() {
    let mut world = run::World::unsealed(8, Seeds::Fixed("extra"));
    let (committee, mut meter) = (world.committee(3, 0, 8), Meter::new(8));
    // Run 37 of these seeds refuses its key.
    (world.count, world.one_key) = (36, true);
    world.keygen(&mut meter, &committee, 0).ok().unwrap();
    let tally = meter.of(Phase::Keygen);
    assert_eq!((world.count, tally.begun), (38, 1));
    assert!(tally.rounds > 28);
}

#[test]
fn the_row_void_counts_the_attempts_that_a_batch_drops() {
    let mut world = run::World::unsealed(5, Seeds::Fixed("costs"));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let task = Task::batch(&shared, &[1, 2, 3], 4, 0, 0).unwrap();
    // Run 24 of these seeds has a void attempt, and run 23 has none.
    let runs = [(24, 3), (23, 4)].map(|(run, live)| {
        world.count = run - 1;
        assert_eq!(
            world.prepare(&mut Meter::new(5), &shared, 0, task.clone()).ok().unwrap().left().len(),
            live
        );
        let mut meter = Meter::new(5);
        world.count = run - 1;
        world.serve(&mut meter, &shared, 0, &mut Selector::new(5, 3, 4), false, 1).unwrap();
        meter
    });
    let row = void::row("moulin-majority", &Setting::new(3, 5, 1), 4, &runs);
    assert_eq!((row.what.as_str(), row.unit, row.runs), ("void", "count", 8));
    assert_eq!((row.value, row.low, row.high), (0.125, 0.0, 0.25));
}

#[test]
#[should_panic(expected = "each attempt is noted")]
fn the_row_void_refuses_a_run_that_left_a_void_attempt_out() {
    let mut meter = Meter::new(5);
    meter.begin(Phase::Offline);
    for _ in 0..3 {
        meter.begin(Phase::Online);
        meter.attempts(1, 1);
        meter.signed();
    }
    void::row("moulin-majority", &Setting::new(3, 5, 1), 4, &[meter]);
}

/// Parties run on other threads. Of the bytes that this thread takes, only the driver's lists lie off the meter.
#[test]
fn the_coordinator_forms_the_bytes_of_each_reply() {
    let (mut world, mut meter) = (run::World::new(5, Seeds::Fixed("costs")), Meter::new(5));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let task = Task::batch(&shared, &[1, 2, 3], 4, 0, 0).unwrap();
    let taken = held::priced(|| drop(world.prepare(&mut meter, &shared, 0, task).ok().unwrap()));
    let apart = taken - meter.of(Phase::Offline).coordinator_cpu;
    assert!(apart < 32e3, "{apart} of {taken}");
}
