//! An altered table, vote, notarization, card or finalization causes no panic and stops no quorum.
mod common;

use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_in_a_view_is_borne_or_costs_one_vote() {
    for n in [4, 7] {
        campaign(
            || Meter::new(n),
            |meter, seeds| {
                let c = common::committee(n, seeds);
                let dealer = common::dealer(&c, 1);
                let view = dealer.view(0, 16);
                let (table, holdings) = dealer.close(&[view])?;
                common::run::view(meter, &c, &table, &holdings)
            },
        )
        .assert_clean();
    }
}
