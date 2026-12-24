//! Altered messages cause no panic, no second root and no second seed.
mod common;
use common::*;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;

#[global_allocator]
static WATCH: Watch = Watch;

/// A run counts as refused if a member stops. All members that end must hold one table on which all can vote.
fn play(meter: &mut Meter, seeds: Seeds, late: &[u16]) -> Result<(), usize> {
    let world = World::new(4, SMALL, seeds);
    let done = session(meter, &world, late, &mut Calm);
    let ended = done.iter().flatten().count();
    if ended > 0 {
        one_table(&world, done, &[], &all_but(4, &[]));
    }
    if ended + late.len() == 4 { Ok(()) } else { Err(ended) }
}

#[test]
fn a_calm_session_refuses_or_bears_each_change() {
    campaign(|| Meter::new(4), |meter, seeds| play(meter, seeds, &[])).assert_clean();
}

#[test]
fn a_session_with_a_late_party_refuses_or_bears_each_change() {
    campaign(|| Meter::new(4), |meter, seeds| play(meter, seeds, &[4])).assert_clean();
}
