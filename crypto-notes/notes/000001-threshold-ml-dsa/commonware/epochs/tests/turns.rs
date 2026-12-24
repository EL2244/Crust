//! Turns with honest, silent, slow and restarted validators.

mod testnet;

use bytes::Bytes;
use chain_core::{header::Header, vote};
use chain_epochs::{
    Block, Change, Params,
    elector::InTurn,
    form::{Form, Held},
    rules::{Item, State},
    store::{Seed, install},
    wire::Message,
};
use chain_scheme::{List, Party, RustCrypto, VoteSecret, Voters, simplex::Scheme};
use commonware_codec::{Decode, Encode};
use commonware_consensus::types::Epoch;
use commonware_cryptography::Crc32;
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Runner as _, Spawner as _, Storage as _, Supervisor as _, deterministic::Runner};
use commonware_utils::ordered::Map;
use futures::{
    FutureExt,
    future::{BoxFuture, ready},
};
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicUsize, Ordering::SeqCst},
};
use testnet::{CERTIFICATES, GOSSIP, Id, Options, Testnet, genesis_seed, key, params};

#[test]
fn epochs_pass_with_no_turn() {
    Runner::seeded(1).start(|context| async move {
        let mut net = Testnet::new(context, params(5, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[0, 1, 2, 3], 23).await;
        assert_eq!(net.status(0).await.origin.height, 0);
        assert!(net.assert_one_chain(&[0, 1, 2, 3]).await >= 3 * 23);
        assert_eq!(net.blocked().await, []);
    });
}

#[test]
fn a_forced_turn_gives_each_member_a_fresh_key() {
    Runner::seeded(2).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 2), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        let mut before = net.status(0).await;
        for turn in [11, 23, 35] {
            net.pass_turn(&[0, 1, 2, 3], turn - 1).await;
            let after = net.status(0).await;
            assert_eq!(after.origin.height, turn);
            assert_eq!(after.members.keys(), before.members.keys());
            assert!(after.members.values().iter().all(|key| !before.members.values().contains(key)));
            before = after;
        }
        net.reach(&[0, 1, 2, 3], 40).await;
        assert!(net.assert_one_chain(&[0, 1, 2, 3]).await >= 3 * 40);
        assert_eq!(net.blocked().await, []);
    });
}

#[test]
fn newcomers_join_from_genesis_or_by_a_walk_and_members_leave() {
    Runner::seeded(3).start(|context| async move {
        let mut net = Testnet::new(context, params(8, 0), 6, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[0], 20).await;

        // Node 4 fetches each block from genesis on.
        net.start(4).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(!net.submit(&change, &[0, 1]).await);
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.pass_turn(&[0, 1, 2, 3, 4], 0).await;
        let first = net.status(4).await;
        assert!(first.signer && first.members.len() == 5);
        assert!(net.node(4).block(1).await.is_some());

        // Node 5 walks to the turn and holds no block below it. Nodes 0 and 1 leave.
        net.reach(&[0], first.origin.height + 12).await;
        net.start_with(5, Options { walk: true, ..net.options }).await;
        let change = net.change(1, &[2, 3, 4, 5], &[5]).await;
        assert!(net.submit(&change, &[4, 3, 2, 1]).await);
        net.pass_turn(&[0, 1, 2, 3, 4, 5], first.origin.height).await;
        assert!(net.node(5).block(first.origin.height - 1).await.is_none());
        assert!(net.status(5).await.signer && !net.status(0).await.signer);

        // A quorum of the last committee needs one of the newcomers, and runs with either.
        let height = net.status(5).await.tip.height;
        net.stop(0).await;
        net.stop(1).await;
        net.stop(4).await;
        net.reach(&[2, 3, 5], height + 12).await;
        assert!(net.assert_one_chain(&[2, 3, 5]).await > 0);
        assert_eq!(net.blocked().await, []);
    });
}

#[test]
fn a_committee_hands_over_to_a_disjoint_one() {
    for tracks in [false, true] {
        Runner::seeded(4).start(|context| async move {
            let options = Options { tracks, ..Options::default() };
            let mut net = Testnet::new(context, params(6, 0), 11, 4, options).await;
            net.start_all(0..11).await;
            net.reach(&[0], 9).await;
            // A network that follows the chain admits newcomers once a final change names them.
            assert_eq!(net.within(5, &[4], |s| s.tip.height > 0).await, !tracks);
            let new: Vec<usize> = (4..11).collect();
            let change = net.change(1, &new, &new).await;
            assert!(net.submit(&change, &[0, 1, 2]).await);
            net.pass_turn(&new, 0).await;
            for old in 0..4 {
                net.stop(old).await;
            }
            let height = net.status(4).await.tip.height;
            net.reach(&new, height + 15).await;
            assert!(net.assert_one_chain(&new).await > 0);
            assert_eq!(net.blocked().await, []);
        });
    }
}

#[test]
fn a_change_waits_for_a_newcomer_that_does_not_follow_the_chain() {
    Runner::seeded(5).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        net.stop(4).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[0, 1, 2, 3], 30).await;
        assert_eq!(net.status(0).await.origin.height, 0);
        net.start(4).await;
        net.pass_turn(&[0, 1, 2, 3, 4], 0).await;
        assert!(net.status(4).await.signer);
    });
}

#[test]
fn silent_members_carry_their_keys_and_vote_when_they_return() {
    Runner::seeded(6).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 1), 7, 7, Options::default()).await;
        net.start_all(0..5).await;
        net.pass_turn(&[0, 1, 2, 3, 4], 20).await;
        let status = net.status(0).await;
        let genesis = net.genesis.named().unwrap().values();
        let carried: Vec<usize> = (0..7).filter(|i| status.members.values()[*i] == genesis[*i]).collect();
        assert_eq!(carried, [5, 6]);

        // With two others gone the chain stands still, until the two return.
        net.stop(0).await;
        net.stop(1).await;
        net.sleep(2000).await;
        let height = net.status(2).await.tip.height;
        assert!(!net.within(10, &[2], |s| s.tip.height > height).await);
        net.start_all(5..7).await;
        net.pass_turn(&[2, 3, 4, 5, 6], height).await;
        let status = net.status(5).await;
        assert!(status.signer && status.members.values()[5] != net.genesis.named().unwrap().values()[5]);
        assert!(net.assert_one_chain(&[2, 3, 4, 5, 6]).await > 0);
        assert_eq!(net.blocked().await, []);
    });
}

/// With its record of votes gone, a member must not vote under the running key, even if it kept it.
#[test]
fn a_member_that_lost_its_stores_returns_under_a_new_key() {
    for keeps_keys in [false, true] {
        Runner::seeded(7).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 0), 4, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.reach(&[0, 1, 2, 3], 8).await;
            net.stop(3).await;
            net.wipe(3, keeps_keys);
            net.start(3).await;
            net.reach(&[3], 14).await;
            assert!(!net.status(3).await.signer);
            let change = net.change(1, &[0, 1, 2, 3], &[3]).await;
            assert!(net.submit(&change, &[0, 1, 2]).await);
            net.pass_turn(&[0, 1, 2, 3], 0).await;
            assert!(net.status(3).await.signer);
            net.stop(0).await;
            let height = net.status(3).await.tip.height;
            net.reach(&[1, 2, 3], height + 8).await;
            assert_eq!(net.blocked().await, []);
        });
    }
}

/// One member is down for good, so each step needs the member that restarts.
#[test]
fn a_needed_member_restarts_at_each_moment_around_a_turn() {
    for delay in (0..260).step_by(13) {
        Runner::seeded(delay).start(|context| async move {
            let mut net = Testnet::new(context, params(5, 1), 4, 4, Options::default()).await;
            net.start_all(0..3).await;
            net.reach(&[2], 3).await;
            net.sleep(delay).await;
            net.stop(2).await;
            net.sleep(100).await;
            net.start(2).await;
            net.pass_turn(&[0, 1, 2], 9).await;
            assert!(net.status(2).await.signer);
            assert!(net.assert_one_chain(&[0, 1, 2]).await > 0);
            assert_eq!(net.blocked().await, []);
        });
    }
}

/// All nodes lose power at once, and with it each write that was not synced.
#[test]
fn all_nodes_crash_and_resume() {
    let all = [0, 1, 2, 3];
    let mut runner = Runner::seeded(8);
    let mut height = 0;
    for life in 0..12 {
        let (reached, checkpoint) = runner.start_and_recover(|context| async move {
            let mut net = Testnet::new(context, params(5, 1), 4, 4, Options::default()).await;
            net.start_all(all).await;
            net.reach(&all, height + 2).await;
            assert!(net.assert_one_chain(&all).await > 0);
            assert_eq!(net.blocked().await, []);
            net.sleep(17 * life).await;
            net.status(0).await.tip.height
        });
        height = reached;
        runner = Runner::from(checkpoint);
    }
    runner.start(|context| async move {
        let mut net = Testnet::new(context, params(5, 1), 4, 4, Options::default()).await;
        net.start_all(all).await;
        net.pass_turn(&all, height).await;
        for i in all {
            assert!(net.status(i).await.signer);
        }
    });
}

#[test]
fn a_partition_at_a_turn_heals() {
    for delay in [0, 40, 80, 120, 160] {
        Runner::seeded(9).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 7, 7, Options::default()).await;
            net.start_all(0..7).await;
            net.reach(&[0], 4).await;
            net.sleep(delay).await;
            let (left, right) = ([0, 1, 2, 3], [4, 5, 6]);
            net.cut(&left, &right).await;
            net.cut(&right, &left).await;
            net.sleep(5000).await;
            net.link(&left, &right).await;
            net.link(&right, &left).await;
            net.pass_turn(&[0, 1, 2, 3, 4, 5, 6], 12).await;
            assert!(net.assert_one_chain(&[0, 1, 2, 3, 4, 5, 6]).await > 0);
            assert_eq!(net.blocked().await, []);
        });
    }
}

#[test]
fn turns_and_changes_pass_above_the_relay_on_fewer_bytes() {
    let bytes = [false, true].map(|relay| {
        Runner::seeded(10).start(|context| async move {
            let options = Options { relay, ..Options::default() };
            let mut net = Testnet::new(context, params(6, 3), 8, 7, options).await;
            net.start_all(0..8).await;
            net.pass_turn(&[0, 1, 2, 3, 4, 5, 6, 7], 0).await;
            let change = net.change(1, &[1, 2, 3, 4, 5, 6, 7], &[7]).await;
            assert!(net.submit(&change, &[0, 1, 2, 3, 4]).await);
            net.stop(6).await;
            net.pass_turn(&[7], 17).await;
            assert!(net.status(7).await.signer);
            net.start(6).await;
            net.reach(&[1, 2, 3, 4, 5, 6, 7], 60).await;
            assert!(net.assert_one_chain(&[1, 6, 7]).await > 0);
            assert_eq!(net.blocked().await, []);
            net.received(1, CERTIFICATES)
        })
    });
    assert!(10 * bytes[1] < bytes[0], "{bytes:?}");
}

#[test]
fn a_ready_mark_that_was_lost_is_sent_again() {
    Runner::seeded(11).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        net.reach(&[4], 2).await;
        net.cut(&[4], &[0, 1, 2, 3]).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[0, 4], 20).await;
        assert_eq!(net.status(0).await.origin.height, 0);
        net.link(&[4], &[0, 1, 2, 3]).await;
        net.pass_turn(&[0, 1, 2, 3, 4], 0).await;
    });
}

#[test]
fn a_member_that_is_given_an_older_record_of_votes_stops_voting() {
    for restored in [false, true] {
        Runner::seeded(12).start(|context| async move {
            let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.reach(&[3], 5).await;
            let backup = net.copy(&net.named(3, "counter"));
            net.reach(&[3], 30).await;
            net.stop(3).await;
            if restored {
                net.restore(&net.named(3, "counter"), backup).await;
            }
            net.start(3).await;
            net.reach(&[3], 40).await;
            assert_eq!(net.status(3).await.signer, !restored);
        });
    }
}

/// The member's post was final, so the next turn gives it back its place with no change: after a
/// replay from genesis, after a walk, and behind a peer that hides all turns.
#[test]
fn a_member_that_lost_its_blocks_after_its_post_returns_at_the_next_turn() {
    for (walk, only) in [(false, None), (true, None), (true, Some(&[4][..]))] {
        Runner::seeded(13).start(|context| async move {
            let mut net = Testnet::new(context, params(30, 1), 5, 4, Options::default()).await;
            let (mut sender, mut receiver) = net.channel(4, GOSSIP).await;
            net.context.child("hider").spawn(move |_| async move {
                while let Ok((from, _)) = receiver.recv().await {
                    sender.send(Recipients::One(from), Message::<Id>::Nothing(0).encode(), false);
                }
            });
            net.start_all(0..4).await;
            net.reach(&[3], 36).await;
            net.stop(3).await;
            net.wipe(3, true);
            net.start_with(3, Options { walk, only, ..net.options }).await;
            assert!(!net.status(3).await.signer);
            assert!(net.within(20, &[3], |s| s.origin.height >= 59 && s.signer).await);
        });
    }
}

#[test]
fn a_member_that_lost_its_keys_follows_the_chain_and_returns_under_a_new_key() {
    Runner::seeded(14).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[0, 1, 2, 3], 5).await;
        net.stop(3).await;
        net.wipe_keys(3);
        net.start(3).await;
        net.reach(&[3], 10).await;
        assert!(!net.status(3).await.signer);
        let change = net.change(1, &[0, 1, 2, 3], &[3]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        assert!(net.within(20, &[3], |s| s.signer).await);
    });
}

/// The quorum that passes a turn is that of the old committee.
#[test]
fn a_member_that_was_down_while_the_committee_grew_passes_the_turn() {
    Runner::seeded(15).start(|context| async move {
        let mut net = Testnet::new(context, params(8, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        net.reach(&[0, 1, 2, 3, 4], 1).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[3], 4).await;
        net.stop(3).await;
        net.pass_turn(&[0, 1, 2, 4], 0).await;
        net.start(3).await;
        net.pass_turn(&[3], 0).await;
        assert_eq!(net.blocked().await, []);
    });
}

#[test]
fn a_walk_starts_from_a_trusted_turn() {
    Runner::seeded(16).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 2), 5, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.pass_turn(&[0], 11).await;
        let status = net.status(0).await;
        net.trusted = Some((status.genesis, status.origin.clone(), status.members));
        net.start_with(4, Options { walk: true, ..net.options }).await;
        net.reach(&[4], status.origin.height + 15).await;
        let first = net.node(4).turn_above(0).await.unwrap();
        assert_eq!(first.header.domain, status.origin.digest());
        assert!(net.assert_one_chain(&[0, 4]).await > 0);
    });
}

#[test]
#[should_panic(expected = "genesis holds other constants")]
fn a_node_refuses_constants_that_genesis_does_not_hold() {
    Runner::seeded(17).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 2), 4, 4, Options::default()).await;
        net.params.refresh = 3;
        net.start(0).await;
        net.sleep(100).await;
    });
}

#[test]
#[should_panic(expected = "genesis names another form")]
fn a_node_refuses_a_chain_of_another_form() {
    Runner::seeded(17).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 2), 4, 4, Options::default()).await;
        net.params.form = 1;
        let members = net.genesis.named().unwrap().clone();
        net.genesis = chain_epochs::Block::genesis(&net.params, members, &[0; 32]).unwrap();
        net.start(0).await;
        net.sleep(100).await;
    });
}

/// One member is down, and another misses the end of an epoch at some moment. The others cannot go
/// on without it, and it must fetch the last finalization by itself.
#[test]
fn a_needed_member_that_missed_the_end_of_an_epoch_fetches_it() {
    for delay in (0..130).step_by(10) {
        Runner::seeded(delay).start(|context| async move {
            let mut net = Testnet::new(context, params(5, 0), 4, 4, Options::default()).await;
            net.start_all(0..3).await;
            net.reach(&[2], 2).await;
            net.sleep(delay).await;
            net.cut(&[0, 1], &[2]).await;
            net.sleep(300).await;
            net.link(&[0, 1], &[2]).await;
            net.reach(&[0, 1, 2], 8).await;
        });
    }
}

/// The counters are raised before the first vote, and not only at the first interval.
#[test]
fn a_member_that_loses_its_votes_at_once_stops_voting() {
    Runner::seeded(18).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        let state = net.named(3, "state");
        net.reach(&[3], 2).await;
        net.stop(3).await;
        let kept = net.copy(&state);
        net.wipe(3, true);
        net.restore(&net.named(3, "state"), kept).await;
        net.start(3).await;
        assert!(!net.status(3).await.signer);
    });
}

#[test]
fn no_key_is_posted_far_from_a_turn_and_old_votes_are_dropped() {
    Runner::seeded(19).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 4), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[0], 22).await;
        for height in 1..=22 {
            let items = net.node(0).block(height).await.unwrap().inner().items().len();
            assert!(items == 0 || height >= 18);
        }
        assert!(net.context.scan(&net.named(0, "votes-1")).await.is_err());
        assert!(net.context.scan(&net.named(0, "votes-3")).await.is_ok());
    });
}

#[test]
fn an_offer_stands_while_a_change_lists_it() {
    Runner::seeded(20).start(|context| async move {
        let mut net = Testnet::new(context, params(30, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        assert!(net.node(4).offer().await.is_some());
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[4], 10).await;
        assert!(net.node(4).offer().await.is_none());
        assert!(net.within(20, &[4], |s| s.signer).await);
        assert!(net.node(4).offer().await.is_some());
    });
}

fn start_one(options: Options, trusts: bool) {
    Runner::seeded(21).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 2), 4, 4, options).await;
        let (header, members) = (net.genesis.header(), net.genesis.named().unwrap());
        net.trusted = trusts.then(|| (header.digest(), header.clone(), members.clone()));
        net.start(0).await;
        net.sleep(100).await;
    });
}

#[test]
#[should_panic(expected = "exceeds the bound")]
fn a_node_refuses_filler_above_the_bound() {
    start_one(Options { payload: Some(1025), ..Options::default() }, false);
}

#[test]
#[should_panic(expected = "serves a walk")]
fn a_node_refuses_a_trusted_turn_without_a_walk() {
    start_one(Options::default(), true);
}

#[test]
#[should_panic(expected = "needs a peer")]
fn a_node_refuses_a_trusted_turn_without_a_peer() {
    start_one(Options { walk: true, ..Options::default() }, true);
}

#[test]
#[should_panic(expected = "of their own")]
fn a_node_refuses_keys_among_its_blocks() {
    start_one(Options { shared: true, ..Options::default() }, false);
}

/// The chain store of another node has a higher counter and no votes of this one.
#[test]
fn a_member_that_is_given_the_counter_of_another_stops_voting() {
    Runner::seeded(22).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[3], 5).await;
        net.stop(3).await;
        net.reach(&[0], 60).await;
        net.restore(&net.named(3, "counter"), net.copy(&net.named(0, "counter"))).await;
        net.start(3).await;
        assert!(!net.status(3).await.signer);
    });
}

/// The keys of member 3 are started under the name of node 4, or on another chain with an empty chain store.
#[test]
fn keys_serve_one_name_and_one_chain() {
    for other_chain in [false, true] {
        Runner::seeded(22).start(|context| async move {
            let mut net = Testnet::new(context, params(1000, 0), 5, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.reach(&[3], 5).await;
            net.stop(3).await;
            let (kept, wrong) = (net.copy(&net.named(3, "keys")), if other_chain { 3 } else { 4 });
            if other_chain {
                net.genesis =
                    Block::genesis(&net.params, net.genesis.named().unwrap().clone(), &[9; 32]).unwrap();
                net.wipe(3, true);
            } else {
                net.restore(&net.named(4, "keys"), kept.clone()).await;
            }
            net.start(wrong).await;
            assert!(net.node(wrong).status().await.is_none());
            assert_eq!(net.copy(&net.named(wrong, "keys")), kept);
            assert!(net.context.scan(&net.named(wrong, "counter")).await.is_err());
        });
    }
}

/// Node 4 holds a first key for a second launch, and meets a turn of the first launch that its operator trusts, or
/// the chain store that it filled on the first launch.
fn two_launches(trusts: bool) {
    Runner::seeded(22).start(|context| async move {
        let mut net = Testnet::new(context, params(6, u64::from(trusts)), 6, 4, Options::default()).await;
        install(net.context.child("install"), net.named(4, "keys"), &genesis_seed(4), &[0; 32]).await;
        net.start_all(0..4).await;
        if trusts {
            net.pass_turn(&[0], 0).await;
        } else {
            net.start(4).await;
            net.reach(&[4], 8).await;
            net.stop(4).await;
        }
        let status = net.status(0).await;
        let entry = |id: &Id| (id.clone(), key(&genesis_seed(4)));
        let members = Map::from_iter_dedup(net.ids[1..5].iter().map(entry));
        net.genesis = Block::genesis(&net.params, members, &[9; 32]).unwrap();
        net.trusted = trusts.then_some((status.genesis, status.origin, status.members));
        net.start_with(4, Options { walk: trusts, ..net.options }).await;
        assert!(net.node(4).status().await.is_none());
        net.stop(4).await;
        net.wipe(4, true);
        net.start(4).await;
        assert!(net.status(4).await.signer);
    });
}

#[test]
#[should_panic(expected = "of another chain")]
fn a_node_refuses_a_trusted_turn_of_another_launch() {
    two_launches(true);
}

#[test]
fn a_node_refuses_the_chain_store_of_another_launch() {
    two_launches(false);
}

/// A thief who has held the machine leaves files where the node would keep records of later epochs, and no engine
/// can start on them. The member heals on an empty key store, and reads none of them.
#[test]
fn a_new_key_store_reads_nothing_that_was_left_on_the_disk() {
    Runner::seeded(22).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.reach(&[3], 3).await;
        net.stop(3).await;
        for part in (1..9).flat_map(|epoch| [format!("votes-{epoch}"), format!("heard-{epoch}")]) {
            net.context.open(&net.named(3, &part), b"planted").await.unwrap();
        }
        net.wipe_keys(3);
        net.start(3).await;
        let change = net.change(1, &[0, 1, 2, 3], &[3]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        assert!(net.within(20, &[3], |s| s.signer).await);
        net.stop(0).await;
        net.reach(&[3], 60).await;
    });
}

/// A first key that has not run still serves its holder after a start under another name, up to a turn that carries it.
#[test]
fn a_first_start_under_another_name_costs_no_key() {
    Runner::seeded(22).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 1), 5, 4, Options::default()).await;
        install(net.context.child("install"), net.named(4, "keys"), &genesis_seed(3), &[0; 32]).await;
        net.start_all([0, 1, 2, 4]).await;
        net.pass_turn(&[4], 0).await;
        net.stop(4).await;
        net.restore(&net.named(3, "keys"), net.copy(&net.named(4, "keys"))).await;
        net.start(3).await;
        assert!(net.within(20, &[3], |s| s.signer).await);
    });
}

/// A writer that cannot read puts a seed into the empty slot of offers in one file, with four bytes chosen so that a
/// linear check over the file would not change. The node does not take this key for its own.
#[test]
fn a_blind_write_plants_no_key() {
    for file in 0..2 {
        Runner::seeded(22).start(|context| async move {
            let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.reach(&[3], 5).await;
            net.stop(3).await;
            let mut planted = [1; 33];
            let check = Crc32::checksum(&planted[..29]) ^ Crc32::checksum(&[0; 29]);
            planted[29..].copy_from_slice(&check.to_le_bytes());
            let mut files = net.copy(&net.named(3, "keys"));
            let running = files[file].windows(32).position(|seed| seed == genesis_seed(3)).unwrap() - 1;
            files[file][running + 130..][..33].copy_from_slice(&planted);
            net.restore(&net.named(3, "keys"), files).await;
            net.start(3).await;
            let mut change = net.change(1, &[0, 1, 2, 3], &[]).await;
            assert!(net.node(3).approve(change.clone()).await.is_some());
            let listed = key(planted[1..].try_into().unwrap());
            change.names = change.names.map_values(|id, _| (*id == net.ids[3]).then(|| listed.clone()));
            assert!(net.node(3).approve(change).await.is_none());
        });
    }
}

#[test]
fn an_offer_that_signed_its_mark_stands_during_a_replay() {
    Runner::seeded(23).start(|context| async move {
        let mut net = Testnet::new(context, params(40, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[4], 12).await;
        net.stop(4).await;
        net.wipe(4, true);
        net.start(4).await;
        assert!(net.node(4).offer().await.is_none());
        assert!(net.within(20, &[4], |s| s.signer).await);
    });
}

/// Two bytes go with each key, and the first must be 1. A corrupt node breaks this rule.
#[derive(Clone)]
struct Marked(bool);

impl Form<Id, RustCrypto> for Marked {
    const NAME: u32 = 100;

    type Scheme = Scheme<Id, RustCrypto>;
    type Elector = InTurn;

    fn scheme(&self, _: Epoch, party: Party<Id, RustCrypto>) -> Self::Scheme {
        Scheme::new(party)
    }

    fn elector(&self, _: Epoch) -> InTurn {
        InTurn::default()
    }

    fn list(certificate: &List) -> Option<Bytes> {
        Some(certificate.bytes().clone())
    }

    fn extra(&self, service: &Seed) -> Bytes {
        vec![u8::from(self.0), service[0]].into()
    }

    fn extra_valid(&self, extra: &[u8]) -> bool {
        extra[0] == 1 || !self.0
    }
}

/// Member 3 posts malformed bytes, in messages and in its own blocks, so its key is carried.
#[test]
fn malformed_extra_bytes_enter_no_block() {
    for honest in [4, 3] {
        Runner::seeded(24).start(|context| async move {
            let params = Params { extra: 2, ..params(12, 1) };
            let options = Options { hear_blocked: true, ..Options::default() };
            let form = Box::new(move |i| Marked(i < honest));
            let mut net = Testnet::formed(context, params, 4, 4, options, form).await;
            let (members, extras) =
                (net.genesis.named().unwrap().clone(), vec![Bytes::from_static(&[1, 0]); 4]);
            net.genesis = Block::genesis_with(&net.params, members, extras, &[0; 32]).unwrap();
            net.start_all(0..4).await;
            net.pass_turn(&[0, 1, 2], 0).await;
            let carried = net.status(0).await.members.values()[3] == net.genesis.named().unwrap().values()[3];
            assert_eq!((carried, net.blocked().await.contains(&(0, 3))), (honest == 3, honest == 3));
        });
    }
}

/// Genesis lists malformed bytes for member 3. The test above starts on a genesis that lists none.
#[test]
#[should_panic(expected = "malformed extra bytes")]
fn a_node_refuses_a_genesis_with_malformed_extra_bytes() {
    Runner::seeded(24).start(|context| async move {
        let params = Params { extra: 2, ..params(12, 1) };
        let form = Box::new(|i| Marked(i < 3));
        let mut net = Testnet::formed(context, params, 4, 4, Options::default(), form).await;
        net.start(0).await;
        net.sleep(100).await;
    });
}

#[test]
fn a_member_that_lost_only_its_record_of_votes_stops_voting() {
    for lost in [false, true] {
        Runner::seeded(25).start(|context| async move {
            let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.reach(&[3], 30).await;
            net.stop(3).await;
            if lost {
                net.context.remove(&net.named(3, "votes-0"), None).await.unwrap();
            }
            net.start(3).await;
            net.reach(&[3], 40).await;
            assert_eq!(net.status(3).await.signer, !lost);
        });
    }
}

/// The first votes come before the first interval, so only the raise at the start of the engine can note them.
#[test]
fn the_record_of_votes_is_noted_before_the_first_vote() {
    for lost in [false, true] {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
            net.start_all(0..4).await;
            net.sleep(300).await;
            net.stop(3).await;
            if lost {
                net.context.remove(&net.named(3, "votes-0"), None).await.unwrap();
            }
            net.start(3).await;
            assert_eq!(net.status(3).await.signer, !lost);
        });
    }
}

/// Member 3 is corrupt, and copies the extra bytes of member 0's post into a post that lands first.
/// Member 0 keeps the one key that it posted, since a leader may enter that post later in the term.
#[test]
fn a_copy_of_extra_bytes_costs_no_key() {
    for distinct in [false, true] {
        Runner::seeded(26).start(|context| async move {
            let params = Params { extra: 2, distinct, ..params(30, 1) };
            let form = Box::new(|_| Marked(true));
            let mut net = Testnet::formed(context, params, 7, 7, Options::default(), form).await;
            let (mut sender, mut receiver) = net.channel(3, GOSSIP).await;
            let others = [1, 2, 4, 5, 6];
            net.cut(&[0], &others).await;
            net.start_all([0, 1, 2, 4, 5, 6]).await;
            let domain = net.genesis.header().digest();
            let posted = |bytes| match Message::<Id>::decode_cfg(bytes, &params) {
                Ok(Message::Item(scope, Item::Post { index: 0, key, extra, .. })) if scope == domain => {
                    Some((key, extra))
                }
                _ => None,
            };
            let (first, taken) = loop {
                if let Some(post) = posted(receiver.recv().await.unwrap().1) {
                    break post;
                }
            };
            let next = key(&[9; 32]);
            let body = [&vote::post(next.bytes()), &taken[..]].concat();
            let sign = |members, seed| {
                let voters = Voters::<Id, RustCrypto>::new(domain, members).unwrap();
                let signer = Party::signer(voters, &net.ids[3], VoteSecret::from_seed(seed)).unwrap();
                signer.sign(&body).unwrap().1
            };
            let members = net.genesis.named().unwrap();
            let places = members.map_values(|_, _| next.clone());
            let (signature, own) = (sign(members, &genesis_seed(3)), Some(sign(&places, &[9; 32])));
            let copy = Item::<Id>::Post { index: 3, key: next.clone(), extra: taken, signature, own };
            sender.send(Recipients::All, Message::Item(domain, copy).encode(), false);
            net.reach(&[0], 8).await;
            net.link(&[0], &others).await;
            net.pass_turn(&[0], 0).await;
            while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
                assert!(posted(bytes).is_none_or(|(key, _)| key == first), "a second key is posted");
            }
            let now = net.status(0).await;
            assert_eq!(now.members.values()[3], next);
            assert_eq!(now.members.values()[0], if distinct { members.values()[0].clone() } else { first });
            assert!(now.signer);
        });
    }
}

/// Counts the calls for extra bytes, one before each signing of a post or mark, and notes at each
/// start whether the form was given the secret beside a key of the running term.
#[derive(Clone, Default)]
struct Watch(Arc<AtomicUsize>, Arc<Mutex<Vec<bool>>>);

impl Form<Id, RustCrypto> for Watch {
    const NAME: u32 = 101;

    type Scheme = Scheme<Id, RustCrypto>;
    type Elector = InTurn;

    fn scheme(&self, _: Epoch, party: Party<Id, RustCrypto>) -> Self::Scheme {
        Scheme::new(party)
    }

    fn elector(&self, _: Epoch) -> InTurn {
        InTurn::default()
    }

    fn list(certificate: &List) -> Option<Bytes> {
        Some(certificate.bytes().clone())
    }

    fn extra(&self, service: &Seed) -> Bytes {
        self.0.fetch_add(1, SeqCst);
        service[..2].to_vec().into()
    }

    fn resume(&self, _: &Header, state: &State<Id>, _: &Bytes, held: Held) -> BoxFuture<'static, ()> {
        let given = state.term.members.values().iter().any(|key| held(key).is_some());
        self.1.lock().unwrap().push(given);
        ready(()).boxed()
    }
}

fn watched(at: usize) -> (Watch, Box<dyn Fn(usize) -> Watch + Send + Sync>) {
    let watch = Watch::default();
    let kept = watch.clone();
    (watch, Box::new(move |i| if i == at { kept.clone() } else { Watch::default() }))
}

#[test]
fn the_form_is_given_no_key_that_a_restart_erases() {
    for lost in [None, Some("counter"), Some("votes-0")] {
        Runner::seeded(27).start(|context| async move {
            let (watch, form) = watched(3);
            let params = Params { extra: 2, ..params(1000, 0) };
            let mut net = Testnet::formed(context, params, 4, 4, Options::default(), form).await;
            net.start_all(0..4).await;
            net.reach(&[3], 30).await;
            net.stop(3).await;
            if let Some(lost) = lost {
                net.context.remove(&net.named(3, lost), None).await.unwrap();
            }
            net.start(3).await;
            net.reach(&[3], 40).await;
            assert_eq!(net.status(3).await.signer, lost.is_none());
            assert_eq!(*watch.1.lock().unwrap(), [true, lost.is_none()]);
        });
    }
}

/// Newcomer 5 is corrupt, and copies the extra bytes of newcomer 4's mark into a mark that lands first.
#[test]
fn a_barred_mark_is_signed_once() {
    for copies in [false, true] {
        Runner::seeded(28).start(|context| async move {
            let (watch, form) = watched(4);
            let params = Params { extra: 2, distinct: true, ..params(1000, 0) };
            let mut net = Testnet::formed(context, params, 6, 4, Options::default(), form).await;
            let (mut sender, mut receiver) = net.channel(5, GOSSIP).await;
            net.start_all(0..5).await;
            net.reach(&[4], 3).await;
            let mut names = net
                .change(1, &[0, 1, 2, 3, 4], &[4])
                .await
                .names
                .iter_pairs()
                .map(|(id, key)| (id.clone(), key.clone()))
                .collect::<Vec<_>>();
            names.push((net.ids[5].clone(), Some(key(&[9; 32]))));
            let change = Change { sequence: 1, names: Map::from_iter_dedup(names) };
            net.cut(&[4], &[0, 1, 2, 3]).await;
            assert!(net.submit(&change, &[0, 1, 2]).await);
            let (scope, taken) = loop {
                let bytes = receiver.recv().await.unwrap().1;
                if let Ok(Message::Item(scope, Item::Ready { extra, .. })) =
                    Message::<Id>::decode_cfg(bytes, &params)
                {
                    break (scope, extra);
                }
            };
            let extra = if copies { taken } else { Bytes::from_static(&[0, 0]) };
            let places = change.names.map_values(|_, _| key(&[9; 32]));
            let voters = Voters::<Id, RustCrypto>::new(net.genesis.header().digest(), &places).unwrap();
            let signer = Party::signer(voters, &net.ids[5], VoteSecret::from_seed(&[9; 32])).unwrap();
            let signature = signer.sign(&[&vote::ready(&change.digest()), &extra[..]].concat()).unwrap().1;
            let mark = Item::<Id>::Ready { position: 5, extra, signature };
            sender.send(Recipients::All, Message::Item(scope, mark).encode(), false);
            net.sleep(1000).await;
            net.link(&[4], &[0, 1, 2, 3]).await;
            net.sleep(10_000).await;
            assert_eq!(watch.0.load(SeqCst), 1);
        });
    }
}
