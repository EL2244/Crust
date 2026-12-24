//! Beside cheaters that use all their means at once, each honest post must count in each round.

use crate::testnet::*;
use crate::worst::*;
use bytes::Bytes;
use chain_epochs::Block;
use chain_prepared::{
    board::{Parties, Record},
    mocks::Cheat,
    posts::store,
    streams::{HEAD, Message, Name, SHARD, TABLE, fragment},
};
use commonware_codec::Encode;
use commonware_consensus::types::{Epoch, Round, View};
use commonware_cryptography::Digestible;
use commonware_p2p::{Recipients, Sender as _, simulated::Link};
use commonware_runtime::{Clock, Runner, deterministic};
use commonware_utils::probability;
use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst},
    },
    time::Duration,
};
use varve::Plan;

/// The counted senders of each round, whether table and keys were made, and whether a peer was blocked.
fn worst<const H: usize>(
    n: usize,
    shape: Shape,
    serves: Serves,
    rate: Option<usize>,
) -> (Vec<Parties>, bool, bool) {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<H>::new(context, Shape { hears_blocked: true, ..shape }, n, n).await;
        let t = first_setup(&net).t;
        net.oracle.limit_bandwidth(net.ids[t - 1].clone(), rate, rate).await.unwrap();
        net.start(0..t).await;
        for i in t..n {
            let cheat = Worst { setup: first_setup(&net), me: i as u16 + 1, serves };
            net.start_with(i, false, Some(Arc::new(cheat))).await;
        }
        net.reach(&[0], shape.length + 2).await;
        let key = net.form(0).key(Round::new(Epoch::new(1), View::new(40)));
        let made = net.dealers(0, 1).is_some() && (shape.plan.count == 0 || key.is_some());
        let blocked = net.oracle.blocked().await.unwrap();
        assert!(blocked.iter().all(|(_, peer)| net.ids[t..].contains(peer)));
        (counted(&net).await, made, !blocked.is_empty())
    })
}

#[test]
fn all_posts_count_beside_the_worst_cheaters() {
    for serves in [Serves::Nothing, Serves::Spoiled, Serves::AnotherPiece] {
        let (rounds, made, blocked) = worst::<3>(7, Shape::long(), serves, None);
        assert!(made && rounds.iter().all(|set| *set == 127), "{serves:?} {rounds:?}");
        assert_eq!(blocked, serves == Serves::Spoiled);
    }
}

#[test]
fn no_honest_member_is_left_out_of_the_keys() {
    let shape = Shape { length: 570, quiet: 560, ..Shape::keyed() };
    let (rounds, made, _) = worst::<3>(7, shape, Serves::Nothing, None);
    assert!(made && rounds.len() > 14 && rounds.iter().all(|set| *set == 127), "{rounds:?}");
}

#[test]
fn ten_members_bear_three_such_cheaters() {
    let shape = Shape { length: 320, quiet: 310, window: 14, ..Shape::long() };
    let (rounds, made, _) = worst::<4>(10, shape, Serves::AnotherPiece, None);
    assert!(made && rounds.iter().all(|set| *set == 1023), "{rounds:?}");
}

/// One honest member sends and receives 1.3 MB in a second, and blocks come without it. Half a window
/// covers its streams only at a pace.
#[test]
fn a_slow_member_needs_a_pace() {
    for (pace, timely) in [(300, true), (0, false)] {
        let shape =
            Shape { pace, length: 370, quiet: 360, window: 16, plan: Plan::plain(4000), ..Shape::long() };
        let (rounds, made, _) = worst::<3>(7, shape, Serves::Nothing, Some(1_300_000));
        assert_eq!(made && rounds.iter().all(|set| set & 31 == 31), timely, "{rounds:?}");
    }
}

#[test]
fn a_session_ends_on_links_that_lose_messages() {
    deterministic::Runner::default().start(|context| async move {
        let shape = Shape { length: 400, quiet: 390, window: 30, plan: Plan::plain(2000), ..Shape::long() };
        let mut net = Testnet::<3>::new(context, shape, 7, 7).await;
        let (latency, jitter) = (Duration::from_millis(20), Duration::from_millis(2));
        let link = Link { latency, jitter, success_rate: probability!(0.95) };
        for (a, b) in net.ids.iter().flat_map(|a| net.ids.iter().map(move |b| (a, b))).filter(|(a, b)| a != b)
        {
            net.oracle.remove_link(a.clone(), b.clone()).await.unwrap();
            net.oracle.add_link(a.clone(), b.clone(), link.clone()).await.unwrap();
        }
        net.start(0..7).await;
        net.reach(&[0], 402).await;
        assert!(counted(&net).await.iter().all(|set| *set == 127) && net.dealers(0, 1).is_some());
        net.assert_none_blocked().await;
    });
}

/// All voters leave. One of them leads blocks with no honest entry, and one newcomer cheats.
#[test]
fn a_wholly_new_committee_bears_its_cheater() {
    deterministic::Runner::default().start(|context| async move {
        let shape = Shape { length: 300, ..Shape::long() };
        let mut net = Testnet::<2>::new(context, shape, 8, 4).await;
        net.start([0, 1, 2, 4, 5, 6]).await;
        for i in [3, 7] {
            let cheat = Worst { setup: first_setup(&net), me: 4, serves: Serves::AnotherPiece };
            net.start_with(i, false, Some(Arc::new(cheat))).await;
        }
        net.reach(&[0, 4, 5, 6, 7], 1).await;
        net.change(&[4, 5, 6, 7], &[4, 5, 6, 7], &[0, 1, 2]).await;
        net.reach(&[4, 5, 6], 310).await;
        assert_eq!(net.dealers(4, 1), Some(vec![1, 2, 3, 4]));
        assert_eq!(net.dialed.0.load(SeqCst), 8);
        net.assert_none_blocked().await;
    });
}

/// Keeps its signature on the root of the keys to itself, and serves no fragment.
struct Keeps;
impl Cheat for Keeps {
    fn keeps(&self, step: u8) -> bool {
        step == varve_keys::Step::Show as u8
    }

    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        (name.0 & SHARD == 0).then_some(bytes)
    }
}

/// Takes no step after its signature on the root of the keys, like a signer that restarts.
struct Rests;
impl Cheat for Rests {
    fn stalls(&self, step: u8) -> bool {
        step == varve_keys::Step::Show as u8
    }
}

#[test]
fn signers_store_the_keys_before_they_sign() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape::keyed(), 4, 4).await;
        net.start_with(0, false, Some(Arc::new(Keeps))).await;
        for i in [1, 2] {
            net.start_with(i, false, Some(Arc::new(Rests))).await;
        }
        let key = |net: &Testnet<2>, i| net.form(i).key(Round::new(Epoch::new(1), View::new(60))).is_some();
        while !key(&net, 0) {
            net.reach(&[0], net.status(0).await.tip.height + 1).await;
        }
        net.start([3]).await;
        net.reach(&[3], 412).await;
        assert!(key(&net, 3));
    });
}

/// Serves a fragment of other bytes for the table, or none.
struct Forges(Arc<Mutex<Option<Bytes>>>);
impl Cheat for Forges {
    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        if name.0 == TABLE | SHARD { self.0.lock().unwrap().clone() } else { Some(bytes) }
    }
}

#[test]
fn a_table_is_taken_only_with_the_joins_of_its_run() {
    for forged in [true, false] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Testnet::<2>::new(context, Shape::long(), 4, 4).await;
            let served: [Arc<Mutex<Option<Bytes>>>; 3] = Default::default();
            for i in 0..3 {
                let cheat = forged.then(|| Arc::new(Forges(served[i].clone())) as _);
                net.start_with(i, false, cheat).await;
            }
            net.reach(&[0], 200).await;
            let other = store(b"other joins", &net.form(0).table(1).unwrap().table.to_bytes());
            for (k, slot) in (1..).zip(&served) {
                *slot.lock().unwrap() = Some(fragment(4, k, &other));
            }
            net.start([3]).await;
            net.reach(&[3], 260).await;
            assert_eq!(net.form(3).table(1).is_none(), forged);
        });
    }
}

/// Announces no block.
struct Hoards;
impl Cheat for Hoards {
    fn hoards(&self) -> bool {
        true
    }
}

/// One leader gives its blocks to two voters alone, and no answer of the chain's own fetch comes.
#[test]
fn newcomers_get_a_block_that_its_leader_gave_to_few() {
    for announced in [true, false] {
        deterministic::Runner::default().start(|context| async move {
            let shape = Shape { length: 300, ..Shape::long() };
            let mut net = Testnet::<2>::new(context, shape, 8, 4).await;
            for to in [2, 4, 5, 6, 7] {
                net.unheard.push((to, 3, BLOCKS[0]));
                net.unheard.extend((0..8).map(|from| (to, from, BLOCKS[1])));
            }
            for i in [4, 5, 6, 7, 2, 0, 1, 3] {
                net.start_with(i, false, (!announced || i == 3).then(|| Arc::new(Hoards) as _)).await;
            }
            net.reach(&[0, 4, 5, 6, 7], 1).await;
            net.change(&[4, 5, 6, 7], &[4, 5, 6, 7], &[0, 1, 2]).await;
            let mut lag = 0;
            for height in 10..250 {
                net.reach(&[0], height).await;
                for i in 4..8 {
                    lag = lag.max(height.saturating_sub(net.status(i).await.tip.height));
                }
            }
            assert_eq!(lag <= 3, announced, "{lag}");
            assert_eq!(net.dealers(4, 1).is_some_and(|dealers| dealers.len() == 4), announced);
        });
    }
}

/// The leader sends its block to a follower too, and then pushes it out of the buffer with four others.
#[test]
fn a_block_that_was_held_at_its_announcement_is_kept() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape::long(), 5, 4).await;
        net.unheard = (0..4).map(|from| (4, from, BLOCKS[1])).collect();
        net.start([4, 0, 1, 2]).await;
        net.reach(&[0, 4], 20).await;
        net.stop(2).await;
        let tip = net.node(0).finalized().await.unwrap().header;
        let block = |k: u8| {
            let payload = Record { view: 900, parent: k.into(), ..Record::default() }.to_bytes().into();
            Block::<Id>::new(&net.params, 200, tip.digest(), tip.domain, Vec::new(), None, payload).unwrap()
        };
        let (mut blocks, _) = net.register(3, BLOCKS[0]).await;
        blocks.send(Recipients::All, block(0).encode(), false);
        net.context.sleep(Duration::from_millis(50)).await;
        for i in [2, 3] {
            let have = Message::Have(200, 900, block(0).digest().0, 99);
            net.channel(i).await.0.send(Recipients::All, have.encode(), false);
        }
        net.context.sleep(Duration::from_millis(50)).await;
        (1..5).for_each(|k| drop(blocks.send(Recipients::All, block(k).encode(), false)));
        net.context.sleep(Duration::from_millis(50)).await;
        assert!(net.form(4).holds_block(block(0).digest()).await);
    });
}

/// Proposes no block once the flag is set.
struct Until(AtomicBool);
impl Cheat for Until {
    fn mute(&self) -> bool {
        self.0.load(SeqCst)
    }
}

/// The last block is final before a follower has drawn it.
#[test]
fn a_block_that_comes_after_its_finalization_is_taken() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape::long(), 5, 4).await;
        net.unheard = (0..4).map(|from| (4, from, BLOCKS[1])).chain([(4, 3, BLOCKS[0])]).collect();
        let cheat = Arc::new(Until(AtomicBool::new(false)));
        net.start([4]).await;
        for i in 0..4 {
            net.start_with(i, false, Some(cheat.clone())).await;
        }
        while net.node(0).finalized().await.is_none_or(|tip| tip.view < 30 || tip.view % 4 != 2) {
            net.context.sleep(Duration::from_millis(1)).await;
        }
        cheat.0.store(true, SeqCst);
        net.context.sleep(Duration::from_millis(300)).await;
        assert_eq!(net.node(0).finalized().await.unwrap().view % 4, 3);
        assert_eq!(net.status(4).await.tip.height, net.status(0).await.tip.height);
    });
}

/// Hides its dealing of keys from member 4, serves no fragment of a head, and never ends the batch.
struct Starves(AtomicUsize);
impl Cheat for Starves {
    fn hides(&self, kind: u8, step: u8) -> Parties {
        if kind == HEAD && step == varve_keys::Step::Deal as u8 { 0b1000 } else { 0 }
    }

    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        (name.0 != HEAD | SHARD).then_some(bytes)
    }

    fn stalls(&self, step: u8) -> bool {
        step == varve_keys::Step::GatherKeys as u8
    }

    fn asked(&self) {
        self.0.fetch_add(1, SeqCst);
    }
}

#[test]
fn a_member_without_the_data_of_an_old_round_leaves() {
    deterministic::Runner::default().start(|context| async move {
        let shape = Shape { length: 1510, quiet: 1500, ..Shape::keyed() };
        let mut net = Testnet::<2>::new(context, shape, 4, 4).await;
        let cheat = Arc::new(Starves(AtomicUsize::new(0)));
        for i in 0..3 {
            net.start_with(i, false, Some(cheat.clone())).await;
        }
        net.start([3]).await;
        net.reach(&[0], 900).await;
        let before = cheat.0.load(SeqCst);
        net.reach(&[0], 1500).await;
        assert_eq!(cheat.0.load(SeqCst), before);
    });
}

/// The root of the keys is final before two honest signers have heard a quorum. The signature of the
/// third comes late, or not at all.
#[test]
fn signers_store_the_keys_that_a_block_names_early() {
    for lost in [false, true] {
        deterministic::Runner::default().start(|context| async move {
            let shape = Shape { length: 310, quiet: 300, window: 40, ..Shape::keyed() };
            let mut net = Testnet::<3>::new(context, shape, 4, 4).await;
            let (latency, jitter) = (Duration::from_millis(300), Duration::from_millis(2));
            for to in 0..3 {
                net.oracle.remove_link(net.ids[3].clone(), net.ids[to].clone()).await.unwrap();
                let link = Link { latency, jitter, success_rate: probability!(1.0) };
                net.oracle.add_link(net.ids[3].clone(), net.ids[to].clone(), link).await.unwrap();
            }
            net.start_with(0, false, Some(Arc::new(Keeps))).await;
            net.start(1..3).await;
            net.start_with(3, false, lost.then(|| Arc::new(Keeps) as _)).await;
            net.reach(&[1, 2, 3], 312).await;
            assert!((1..4).all(|i| net.form(i).key(Round::new(Epoch::new(1), View::new(60))).is_some()));
        });
    }
}

/// Two of four voters name one held block as it is, at another height, or under 50 views that its record does not name.
#[test]
fn a_held_block_is_stored_only_under_its_own_view() {
    use commonware_runtime::Metrics as _;
    for (height, views, kept) in [(200, 900..901, true), (201, 900..901, false), (200, 5000..5050, false)] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Testnet::<2>::new(context, Shape::long(), 5, 4).await;
            net.start([4, 0, 1, 2]).await;
            net.reach(&[0, 4], 20).await;
            net.stop(2).await;
            net.context.sleep(Duration::from_secs(2)).await;
            let tip = net.node(0).finalized().await.unwrap().header;
            let payload = Record { view: 900, ..Record::default() }.to_bytes().into();
            let block =
                Block::<Id>::new(&net.params, 200, tip.digest(), tip.domain, Vec::new(), None, payload);
            let block = block.unwrap();
            net.register(3, BLOCKS[0]).await.0.send(Recipients::All, block.encode(), false);
            net.context.sleep(Duration::from_millis(50)).await;
            let stored = |net: &Testnet<2>| -> Vec<String> {
                let all = net.context.encode();
                let lines =
                    all.lines().filter(|line| line.contains("verified") && line.contains("items_tracked"));
                lines.filter(|line| !line.starts_with('#')).map(String::from).collect()
            };
            let before = stored(&net);
            let (mut two, mut three) = (net.channel(2).await.0, net.channel(3).await.0);
            for view in views {
                let have = Message::Have(height, view, block.digest().0, 99).encode();
                two.send(Recipients::All, have.clone(), false);
                three.send(Recipients::All, have, false);
                net.context.sleep(Duration::from_millis(30)).await;
            }
            net.context.sleep(Duration::from_secs(1)).await;
            assert_eq!(before != stored(&net), kept, "at height {height}");
        });
    }
}
