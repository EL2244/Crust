//! The tests that a node makes before it approves a change. Each refusal has a twin that passes.

mod testnet;

use chain_epochs::{Change, rules::Item};
use chain_scheme::VoteKey;
use commonware_runtime::{Runner as _, deterministic::Runner};
use commonware_utils::ordered::Map;
use testnet::{Id, Options, Testnet, genesis_seed, key, params};

const ALL: [usize; 4] = [0, 1, 2, 3];

/// The change to `names`, with these keys listed.
fn listing(net: &Testnet, sequence: u64, names: &[usize], keys: &[(usize, VoteKey)]) -> Change<Id> {
    let listed = |i: &usize| keys.iter().find(|(at, _)| at == i).map(|(_, key)| key.clone());
    Change { sequence, names: Map::from_iter_dedup(names.iter().map(|i| (net.ids[*i].clone(), listed(i)))) }
}

async fn approves(net: &Testnet, i: usize, change: Change<Id>) -> bool {
    net.node(i).approve(change).await.is_some()
}

#[test]
fn a_number_lies_at_most_one_above_the_newest_final_height() {
    Runner::seeded(1).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
        net.start(0).await;
        for (sequence, signed) in [(0, true), (1, true), (2, false), (u64::MAX, false)] {
            assert_eq!(approves(&net, 0, listing(&net, sequence, &ALL, &[])).await, signed, "{sequence}");
        }
        // Two members stop, so the chain stands still.
        net.start_all(1..4).await;
        net.reach(&ALL, 9).await;
        net.stop(2).await;
        net.stop(3).await;
        net.sleep(2000).await;
        let height = net.status(0).await.tip.height;
        for (sequence, signed) in [(height, true), (height + 1, true), (height + 2, false), (u64::MAX, false)]
        {
            assert_eq!(approves(&net, 0, listing(&net, sequence, &ALL, &[])).await, signed, "{sequence}");
        }
    });
}

/// Newcomer 4 sends no ready mark, and no turn is forced. The members go on with a change that leaves it out.
#[test]
fn a_change_that_is_held_back_leaves_room_for_a_later_one() {
    Runner::seeded(2).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 0), 5, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 2).await;
        let silent = |sequence| listing(&net, sequence, &[0, 1, 2, 3, 4], &[(4, key(&[9; 32]))]);
        let largest = net.submit(&silent(u64::MAX), &ALL).await;
        assert!(largest || net.submit(&silent(3), &ALL).await);
        net.reach(&ALL, 45).await;
        assert_eq!(net.status(0).await.origin.height, 0);
        assert!(!net.submit(&listing(&net, 3, &ALL, &[]), &ALL).await);
        assert!(net.submit(&listing(&net, 4, &ALL, &[]), &ALL).await);
        net.pass_turn(&ALL, 0).await;
    });
}

#[test]
fn a_running_key_moves_to_no_other_name() {
    Runner::seeded(3).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 5, 4, Options::default()).await;
        net.start(0).await;
        let (running, fresh) = (|i| key(&genesis_seed(i)), key(&[9; 32]));
        let cases = [
            (&[0, 1, 2, 4][..], 4, fresh.clone(), true),
            (&[0, 1, 2, 4][..], 4, running(3), false),
            (&[0, 1, 2, 3, 4][..], 4, running(0), false),
            (&ALL[..], 1, fresh.clone(), true),
            (&ALL[..], 1, running(1), true),
            (&ALL[..], 1, running(2), false),
            (&ALL[..], 3, running(0), false),
        ];
        for (case, (names, at, listed, signed)) in cases.into_iter().enumerate() {
            assert_eq!(
                approves(&net, 0, listing(&net, 1, names, &[(at, listed)])).await,
                signed,
                "case {case}"
            );
        }
        let last = listing(&net, 1, &[0, 1, 2, 4], &[(1, running(3)), (4, fresh)]);
        assert!(!approves(&net, 0, last).await, "a fresh key after a moved one");
    });
}

#[test]
fn the_own_entry_holds_the_offered_key_or_none() {
    Runner::seeded(4).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
        net.start_all(0..2).await;
        let own = |listed: &VoteKey| listing(&net, 1, &ALL, &[(0, listed.clone())]);
        let (foreign, running) = (key(&[9; 32]), key(&genesis_seed(0)));
        assert!(!approves(&net, 0, own(&foreign)).await, "no offer");
        assert!(approves(&net, 1, own(&foreign)).await, "the entry of another member");
        let first = net.node(0).offer().await.unwrap();
        assert!(approves(&net, 0, own(&first)).await);
        assert!(approves(&net, 0, listing(&net, 1, &ALL, &[])).await, "no key is listed");
        assert!(!approves(&net, 0, own(&foreign)).await, "another key");
        assert!(!approves(&net, 0, own(&running)).await, "the running key signs no ready mark");
        let second = net.node(0).offer().await.unwrap();
        assert!(!approves(&net, 0, own(&first)).await, "an offer that was replaced");
        assert!(approves(&net, 0, own(&second)).await);
        net.stop(0).await;
        net.start(0).await;
        assert!(approves(&net, 0, listing(&net, 1, &ALL, &[(0, second)])).await, "after a restart");
    });
}

/// The key that a member has posted for the next term lies in its store too, and signs no ready mark.
#[test]
fn the_own_entry_does_not_hold_the_posted_key() {
    Runner::seeded(5).start(|context| async move {
        let mut net = Testnet::new(context, params(12, 0), 4, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&[0], 2).await;
        assert!(net.submit(&listing(&net, 1, &ALL, &[]), &ALL).await);
        net.reach(&[0], 10).await;
        // Two members stop, so the chain stands still below the turn.
        net.stop(2).await;
        net.stop(3).await;
        let mut posted = Vec::new();
        for height in 1..=10 {
            for item in net.node(0).block(height).await.unwrap().inner().items() {
                if let Item::Post { index: 0, key, .. } = item {
                    posted.push(key.clone());
                }
            }
        }
        assert_eq!(posted.len(), 1);
        let offered = net.node(0).offer().await.unwrap();
        assert_eq!(net.status(0).await.origin.height, 0);
        assert!(approves(&net, 0, listing(&net, 2, &ALL, &[(0, offered)])).await);
        assert!(!approves(&net, 0, listing(&net, 2, &ALL, &[(0, posted.remove(0))])).await);
    });
}
