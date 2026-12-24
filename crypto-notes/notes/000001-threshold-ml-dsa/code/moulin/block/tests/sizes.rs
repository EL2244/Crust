//! A block and its tables hold the values that the rows on storage count, and the rows on time hold all work of a run.
mod common;
#[path = "../../unaided/tests/common/held.rs"]
mod held;

use common::unaided::counts::{before_messages, late_batches};
use common::unaided::key;
use common::unaided::pool::ATTEMPT;
use common::{block, run, tables};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Eighteen, Suite, Tables};
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;

#[test]
fn an_attempt_holds_the_counted_values() {
    let (mut meter, seeds) = (Meter::new(2), Seeds::Fixed("sizes"));
    let group = key::<Plain>(&mut meter, (2, 2), BLOCKS, seeds).unwrap();
    let small = tables::<Ten>(&group.committee, &group.key, &[1, 2]).unwrap();
    let mut ready = block::<Plain, Ten>(&mut meter, &small, &group, &[1, 2], seeds, 0).unwrap();
    let number = ready.coordinator.left()[0] as usize;
    let attempt = held::freed(ready.signers[0].attempts_mut()[number].take().map(|attempt| *attempt));
    assert_eq!(attempt, 8 * ATTEMPT[0] + 4 * ATTEMPT[1]);
    // A ready block keeps 52 MB, and the tables of two signers take 0.4 GB.
    assert_eq!(Eighteen::PROFILE.attempts * attempt / 1_000_000, 52);
    let whole = held::by(|| tables::<Eighteen>(&group.committee, &group.key, &[1, 2]));
    assert_eq!(whole / 100_000_000, 4);
}

/// Parties run on other threads, so the bytes that this thread takes show which work the coordinator's time holds.
#[test]
fn the_meter_holds_the_tables_and_the_opening_of_the_coordinator() {
    let (mut meter, seeds) = (Meter::new(2), Seeds::Fixed("sizes"));
    let group = key::<Plain>(&mut Meter::new(2), (2, 2), BLOCKS, seeds).unwrap();
    let tables = tables::<Ten>(&group.committee, &group.key, &[1, 2]).unwrap();
    let one = |meter: &mut Meter| block::<Plain, Ten>(meter, &tables, &group, &[1, 2], seeds, 0);
    let taken = held::priced(|| drop(one(&mut meter).unwrap()));
    let apart = taken - meter.of(Phase::Offline).coordinator_cpu;
    assert!(apart < 32e3, "{apart} of {taken}");
    let mut spent = [0.0; 2];
    held::priced(|| {
        let whole = |meter: &mut Meter| run::<Plain, Plain, Ten>(meter, (2, 2), 1, seeds);
        spent = [before_messages(Phase::Offline, one), before_messages(Phase::Offline, whole)]
            .map(|t| t.coordinator_cpu);
    });
    assert!(spent[1] - spent[0] >= held::by(|| Tables::<Ten>::new(Crs::new())) as f64);
}

#[test]
fn each_block_counts_ahead_of_the_message() {
    let mut meter = Meter::new(2);
    let outcome = run::<Plain, Plain, Ten>(&mut meter, (2, 2), 2, Seeds::Fixed("late")).unwrap();
    assert_eq!(late_batches(&meter, &outcome, 4), 0);
}
