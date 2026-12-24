//! Whole runs on the meter from key generation on, in both settings: every signature is checked by the stock
//! verifiers inside the run.
#[path = "support/run.rs"]
mod run;

use gyre_helped::store::{helper_len, holder_len};
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, bench};
use run::Cell;

#[test]
fn setting_a_three_of_five_signs_twice_from_generated_keys() {
    let cell = Cell::a(3, 5, 1, 4);
    let mut meter = Meter::new(5);
    let out = run::run(&mut meter, &cell, 2, Seeds::Fixed("whole a")).unwrap();
    assert_eq!(out.signed.len(), 2);
    println!("3 of 5: {} attempts in {} batches", out.attempts, out.batches);
}

#[test]
fn setting_b_with_keyless_helpers_signs_from_generated_keys() {
    // Five holders sign three of five; seven helpers, two of them corrupt at most, prepare two lanes at a time.
    let cell = Cell::b(3, 5, 7, 2, 2, 3);
    let mut meter = Meter::new(12);
    let out = run::run(&mut meter, &cell, 1, Seeds::Fixed("whole b")).unwrap();
    assert_eq!(out.signed.len(), 1);
    println!("setting B: {} attempts in {} batches", out.attempts, out.batches);
}

// A run over whole batches tries what is left of its last batch and prepares no further one, though its last attempt
// fails. The twin stops at its signature. The seeds of run 2 come from a search, as in the next test.
#[test]
fn a_run_over_whole_batches_spends_its_last_batch_and_stops() {
    let cell = Cell::a(2, 3, 1, 3);
    let run = |whole| run::run_with(&mut Meter::new(3), &cell, 1, whole, Seeds::Run(2)).unwrap();
    let (whole, plain) = (run(true), run(false));
    assert_eq!((whole.batches, whole.attempts, whole.signed.len()), (1, 3, 1));
    assert!(plain.batches == 1 && plain.attempts < 3);
}

// A batch whose lanes are all void gives no attempt, and the run prepares another. On the seeds of run 31, found by a
// search from 0 up, the one lane of the first batch is void; a change of the hashes needs a new search. In the twin
// each batch gives its attempt.
#[test]
fn a_run_goes_on_after_a_void_batch() {
    let cell = Cell::a(2, 3, 1, 1);
    for (seeds, counts) in [(31, (2, 1, 1)), (7, (2, 2, 0))] {
        let out = run::run(&mut Meter::new(3), &cell, 1, Seeds::Run(seeds)).unwrap();
        assert_eq!((out.batches, out.attempts, out.void), counts, "run {seeds}");
    }
}

// The pass rate counts each lane of a batch as an attempt. On the seeds of run 20, found by the same search, one of
// four lanes is void, and in the twin none is. Both runs sign twice.
#[test]
fn the_pass_rate_counts_void_lanes() {
    let cell = Cell::b(2, 3, 5, 1, 2, 2);
    for (seeds, void) in [(20, 1), (19, 0)] {
        let mut meters = [Meter::new(8)];
        let out = run::run_with(&mut meters[0], &cell, 1, true, Seeds::Run(seeds)).unwrap();
        assert_eq!((out.batches, out.attempts, out.void), (1, 4 - void, void), "run {seeds}");
        let rows = bench::rows("gyre-helped", &Setting::new(2, 3, 1), &meters);
        let accept = rows.iter().find(|row| row.what == "accept").unwrap();
        assert_eq!((accept.value, accept.runs), (0.5, 4), "run {seeds}");
    }
}

// The row store counts the guard, the list of parties, both strings and the count of nonces, and the pool counts
// each live lane of a batch.
#[test]
fn a_run_notes_its_store_and_its_pool() {
    let (cell, seeds) = (Cell::a(2, 3, 1, 2), Seeds::Run(7));
    let parties = run::keygen(&mut Meter::new(3), &cell.committee().unwrap(), seeds).unwrap();
    let public = parties[0].public().unwrap();
    let mut meters = [Meter::new(3)];
    let out = run::run(&mut meters[0], &cell, 1, seeds).unwrap();
    let rows = bench::rows("gyre-helped", &Setting::new(2, 3, 1), &meters);
    let store = rows.iter().find(|row| row.what == "store").unwrap().value as usize;
    assert_eq!(store, 32 + 3 * 1568 + holder_len(public) + 8 + helper_len(public));
    assert_eq!(out.pool, 2 * (22_488 + 48 * 2));
}

// The meter times each step outside the rounds. A fourth party, which takes no part, hosts the coordinator and so
// counts its calls: the first message and one call for each round of key generation, and ahead of the message the
// geometry and one call for each round of a batch and its hand-off. The clock must resolve short calls.
#[cfg(target_os = "linux")]
#[test]
fn steps_outside_the_rounds_are_timed() {
    let (cell, seeds) = (Cell::a(2, 3, 1, 2), Seeds::Run(7));
    let mut meter = Meter::new(3);
    let mut parties = run::keygen(&mut meter, &cell.committee().unwrap(), seeds).unwrap();
    let before = meter.of(Phase::Keygen).busy.clone();
    run::keys(&mut meter, &cell, &mut parties, seeds).unwrap();
    assert_eq!(meter.of(Phase::Keygen).busy, Vec::from_iter(before.iter().map(|calls| calls + 1)));
    let mut meter = Meter::new(4).hosted_by(3);
    run::run(&mut meter, &cell, 1, seeds).unwrap();
    for phase in [Phase::Keygen, Phase::Offline] {
        let tally = meter.of(phase);
        assert_eq!(tally.busy[3], tally.rounds + 1, "{phase:?}");
    }
}
