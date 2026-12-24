//! An altered message causes no panic, stops no quorum and changes no payload of another party.
mod common;

use harness::Meter;
use harness::hostile::{Watch, campaign};
use quorum_lock::Abort;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_borne_or_costs_one_payload() {
    campaign(
        || Meter::new(4),
        |meter, seeds| {
            let w = common::World::new(4, seeds, 0);
            let opened = w.run(meter, b"message", |_| ())?;
            // The run itself panics on a fault. This only sorts the changes that cost a payload from those borne.
            let whole = opened.payloads.into_iter().eq(w.payloads.into_iter().map(Some));
            if whole { Ok(()) } else { Err(Abort::Malformed) }
        },
    )
    .assert_clean();
}
