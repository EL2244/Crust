//! Two quantities of the three-party protocol that the concrete bounds use.

mod common;

use common::{REP3, presign};
use mqom::{FAST, SHORT};
use mqom_threshold::RoundPrice;
use tf_core::tally;
use tf_mpc::Abb;
use tf_net::memory;

/// At each party, the blocks read from the longest stream and the number of product checks.
fn counts(protocol: impl Fn(&mut dyn Abb) + Sync) -> Vec<(u64, usize)> {
    memory::run(3, |net| {
        let mut abb = REP3.start(net, [0; 32]).unwrap();
        protocol(&mut *abb);
        let costs = abb.net().meter().take();
        // A stream records its length when it is dropped.
        drop(abb);
        (
            tally::take()["stream blocks"],
            costs.iter().filter(|cost| cost.activity == "check" && cost.sent > 0).count(),
        )
    })
}

/// A presignature reads fewer than 2^21 (fast) or 2^22 (short) blocks of a stream, and key generation
/// fewer than 2^11. One check covers all products, unless the batch is large.
#[test]
fn blocks_of_a_stream_and_checks() {
    for (params, bound) in [(&FAST, 1 << 21), (&SHORT, 1 << 22)] {
        let generation = counts(|abb| drop(mqom_threshold::generate(abb, params, 2).unwrap()));
        assert!(generation.iter().all(|&(blocks, checks)| blocks < 1 << 11 && checks == 1));
        let keys = REP3.generate(params);
        let prices = [RoundPrice::ZERO, RoundPrice::LOW, RoundPrice::HIGH, RoundPrice::MAX];
        for (price, count) in prices.into_iter().flat_map(|price| [(price, 1), (price, 4)]) {
            let expected = if (params, count) == (&SHORT, 4) { 2 } else { 1 };
            for (blocks, checks) in
                counts(|abb| drop(presign(abb, &keys, &REP3.request(count, price)).unwrap()))
            {
                assert!((bound / 8..bound).contains(&(blocks / count as u64)) && checks == expected);
            }
        }
    }
}
