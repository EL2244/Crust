//! The length of a helper's term.
#[path = "../support/run.rs"]
mod run;

use std::cell::Cell;
use std::rc::Rc;

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::pack::Vector;
use moulin_helped::committee::batch;
use moulin_helped::deposit::term_counts;
use run::World;

/// A ready batch of twelve attempts at 2 of 3, where party 1 helps parties 2 and 3.
fn ready_on(meter: &mut Meter) {
    let mut world = World::unsealed(3, Seeds::Fixed("term"));
    let committee = world.committee(2, 1, 0, 3);
    let shared = world.keygen(&mut Meter::new(3), &committee, 0).ok().unwrap();
    let task = batch(&shared, &[1, 2, 3], &[2, 3], 12, 0, 0).unwrap();
    world.prepare(meter, &shared, 0, &task).ok().unwrap();
}

#[test]
fn the_term_of_a_helper_has_the_counted_values() {
    let (mut meter, last) = (Meter::new(3), Rc::new(Cell::new(0)));
    let keep = last.clone();
    meter.tamper(move |hop, message| {
        if hop.from_party && hop.party == 0 {
            keep.set(message.len());
        }
        Some(message)
    });
    ready_on(&mut meter);
    let [p, q] = term_counts(12, 2);
    assert_eq!(last.get(), Vector::values(p).len() + Vector::values_q(q).len());
}
