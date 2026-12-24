//! A restart inside an epoch, on the journal of the node's own votes.

use crate::common::*;
use chain_seeded::Pair;
use commonware_runtime::{Runner, deterministic};
use commonware_utils::test_rng;

/// Whether validator 1, on the given scheme, sees this view become final.
async fn follows(context: deterministic::Context, scheme: fn(&Keys) -> Marked, view: u64) -> bool {
    let keys = Keys::new(&mut test_rng(), 4);
    let (oracle, relay) = (network_for::<Marked>(&context, &keys.ids).await, relay());
    let mut reporters = Vec::new();
    for (i, id) in keys.ids.iter().enumerate() {
        let scheme = if i == 1 { scheme(&keys) } else { keys.marked(i) };
        reporters.push(validator(&context, &oracle, &relay, id, scheme, InTurn::default()).await);
    }
    reaches(&context, &reporters[1], view, 60).await
}

fn restarts(scheme: fn(&Keys) -> Marked) -> bool {
    let first = deterministic::Runner::timed(LIMIT);
    let (voted, checkpoint) = first.start_and_recover(|context| follows(context, |keys| keys.marked(1), 5));
    voted && deterministic::Runner::from(checkpoint).start(|context| follows(context, scheme, 12))
}

#[test]
fn a_voter_that_lost_a_key_keeps_its_role_and_follows() {
    assert!(restarts(|keys| keys.marked(1)));
    assert!(restarts(|keys| Pair::new(keys.lists(1), keys.toy_member(1)).unwrap().keeping_role()));
    assert!(restarts(|keys| Pair::new(keys.lists_member(1), keys.toy(1)).unwrap().keeping_role()));
}

#[test]
#[should_panic]
fn without_the_role_the_engine_stops_on_its_journal() {
    restarts(|keys| Pair::new(keys.lists(1), keys.toy_member(1)).unwrap());
}
