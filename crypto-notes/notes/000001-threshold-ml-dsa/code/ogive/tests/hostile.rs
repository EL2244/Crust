//! Altered messages cause no panic and no false signature.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use ogive::Form::{Pairs, Slots, Three};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn three_signers_refuse_or_bear_each_change() {
    campaign(|| Meter::new(3), |meter, seeds| common::once(meter, Three, 1, seeds, false)).assert_clean();
}

#[test]
fn three_signers_on_a_grid_refuse_or_bear_each_change() {
    campaign(|| Meter::new(3), |meter, seeds| common::once(meter, Three, 10, seeds, false)).assert_clean();
}

#[test]
fn two_pairs_refuse_or_bear_each_change() {
    campaign(|| Meter::new(4), |meter, seeds| common::once(meter, Pairs, 15, seeds, false)).assert_clean();
}

#[test]
fn two_pairs_with_slots_refuse_or_bear_each_change() {
    campaign(|| Meter::new(4), |meter, seeds| common::once(meter, Slots, 14, seeds, false)).assert_clean();
}
