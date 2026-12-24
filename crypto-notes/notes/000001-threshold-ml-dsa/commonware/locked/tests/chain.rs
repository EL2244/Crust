//! Sessions on a chain of terms.

mod testnet;

use bytes::Bytes;
use chain_core::vote;
use chain_epochs::{
    Block,
    rules::Item,
    wire::{Message, Turn},
};
use chain_scheme::{Backend, Party, Plain, Signature, VoteKey, VoteSecret, Voters};
use commonware_codec::Encode;
use commonware_p2p::{Recipients, Sender};
use commonware_runtime::{Blob, Clock, Quota, Runner, Storage, deterministic};
use commonware_utils::{NZU32, ordered::Map};
use std::time::Duration;
use testnet::*;

fn run<F: Future<Output = ()>>(refresh: u64, all: usize, first: usize, test: impl FnOnce(Testnet) -> F) {
    deterministic::Runner::default().start(|context| async move {
        test(Testnet::new(context, refresh, all, first).await).await;
    });
}

fn within(heights: &[u64], epoch: u64) -> usize {
    heights.iter().filter(|height| **height / L == epoch).count()
}

#[test]
fn epochs_after_the_first_are_signed_but_for_their_last_block() {
    run(0, 4, 4, |mut net| async move {
        net.start(0..4).await;
        let (signed, listed) = net.watch(0, 3 * L + 1).await;
        assert_eq!([0, 1, 2].map(|epoch| within(&signed, epoch)), [0, L as usize - 1, L as usize - 1]);
        assert!(
            listed.iter().all(|height| *height < L || height % L == L - 1) && listed.contains(&(2 * L - 1))
        );
        net.assert_none_blocked().await;
    });
}

#[test]
fn a_turn_drops_the_card_and_the_new_term_makes_its_own() {
    run(0, 5, 4, |mut net| async move {
        net.start(0..4).await;
        net.start_with(4, false, true).await;
        net.reach(&[0, 4], L + 3).await;
        net.change(&[0, 1, 2, 4], &[4], &[0, 1, 2]).await;
        let (signed, _) = net.watch(4, 4 * L).await;
        assert_eq!(net.status(4).await.origin.height, 2 * L - 1);
        assert_eq!([2, 3].map(|epoch| within(&signed, epoch)), [0, L as usize - 1]);
        net.assert_none_blocked().await;
    });
}

#[test]
fn a_newcomer_that_walks_to_a_turn_follows_signed_epochs() {
    run(2, 5, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[0], 3 * L + 10).await;
        net.start_with(4, true, true).await;
        net.reach(&[4], 3 * L + 10).await;
        let (signed, _) = net.watch(4, 4 * L - 1).await;
        assert!(within(&signed, 3) > 0);
        net.assert_none_blocked().await;
    });
}

#[test]
fn a_copied_post_does_not_cost_the_next_term_its_session() {
    post_from_outside(true);
}

#[test]
fn a_fresh_post_on_the_same_path_is_seated() {
    post_from_outside(false);
}

/// Member 3 runs no node, and posts a key that another member has posted, or a fresh one.
fn post_from_outside(copied: bool) {
    run(2, 4, 4, move |mut net| async move {
        net.start(0..3).await;
        net.reach(&[0], L + 5).await;
        let mut posts = Vec::new();
        for height in L..L + 5 {
            posts.extend(net.node(0).block(height).await.unwrap().inner().items().to_vec());
        }
        let Some(Item::Post { key, .. }) = posts.pop() else { panic!("a post") };
        let (secret, fresh) = Plain::generate(&[9; 32]);
        let key = if copied { key } else { VoteKey::new(fresh) };
        let domain = net.genesis.header().digest();
        let signed = vote::message(&domain, 3, &vote::post(key.bytes()));
        let sign = |secret| Signature::new(Plain::sign(secret, &signed).to_vec().into()).unwrap();
        let running = Plain::generate(&genesis_seed(3)).0;
        let (signature, own) = (sign(&running), net.params.owned().then(|| sign(&secret)));
        let post = Item::<Id>::Post { index: 3, key, extra: Bytes::new(), signature, own };
        let quota = Quota::per_second(NZU32!(16));
        let (mut gossip, _) = net.oracle.control(net.ids[3].clone()).register(5, quota).await.unwrap();
        gossip.send(Recipients::All, Message::Item(domain, post).encode(), false);
        let (signed, _) = net.watch(0, 3 * L + 10).await;
        let now = net.status(0).await;
        assert_eq!(now.origin.height, 2 * L - 1);
        let carried = net.genesis.named().unwrap().values()[3].clone();
        assert!(now.members.values()[3] == if copied { carried } else { VoteKey::new(fresh) });
        assert!(within(&signed, 3) > 0);
    });
}

#[test]
#[should_panic(expected = "the form needs distinct addresses")]
fn a_chain_that_admits_equal_keys_is_refused() {
    run(0, 4, 4, |mut net| async move {
        net.params.addressed = false;
        net.genesis = Block::genesis(&net.params, net.genesis.named().unwrap().clone(), &[0; 32]).unwrap();
        net.start([0]).await;
        net.reach(&[0], 0).await;
    });
}

/// One member never holds a session. With a second one down, the holders are no quorum.
#[test]
fn too_few_holders_retire_the_session() {
    run(0, 4, 4, |mut net| async move {
        net.start(0..3).await;
        net.start_with(3, false, false).await;
        let (signed, _) = net.watch(0, L + 10).await;
        assert!(within(&signed, 1) >= 9 && net.records(0, 1).await.values().all(|record| record[0] == 1));
        net.stop(2).await;
        let (signed, listed) = net.watch(0, 2 * L).await;
        let records = net.records(0, 1).await;
        let retired = *records.iter().find(|(_, record)| record[0] == 2).expect("a retirement").0;
        assert!(signed.iter().all(|height| *height < retired) && listed.contains(&(retired + 1)));
        let before = net.context.current();
        net.reach(&[0], 2 * L + 5).await;
        assert!(net.context.current() < before + Duration::from_secs(5));
        net.assert_none_blocked().await;
    });
}

#[test]
fn restarts_keep_the_session_unless_the_disk_is_lost() {
    for lost in [false, true] {
        run(0, 4, 4, move |mut net| async move {
            net.start(0..4).await;
            net.reach(&[0, 1, 2, 3], L + 2).await;
            net.stop(3).await;
            for height in [L + 4, L + 7, L + 10] {
                net.reach(&[0, 1, 2], height).await;
                net.stop(2).await;
                if lost {
                    net.bank.wipe(2);
                }
                net.start([2]).await;
            }
            let (signed, _) = net.watch(2, 2 * L).await;
            let retired = net.records(0, 1).await.values().any(|record| record[0] == 2);
            assert_eq!((retired, within(&signed, 1) > 10), (lost, !lost));
            net.assert_none_blocked().await;
        });
    }
}

#[test]
fn members_prepare_their_own_sessions_across_restarts_and_a_turn() {
    run(3, 7, 7, |mut net| async move {
        net.real = true;
        net.start(0..7).await;
        let (signed, _) = net.watch(0, L + 10).await;
        assert_eq!(within(&signed, 1), 10);
        net.stop(5).await;
        net.stop(6).await;
        net.start([6]).await;
        let (signed, _) = net.watch(6, 5 * L).await;
        assert_eq!([2, 3, 4].map(|epoch| within(&signed, epoch) > 20), [true, false, true]);
        net.assert_none_blocked().await;
    });
}

#[test]
fn members_retire_a_session_that_too_few_hold() {
    run(0, 4, 4, |mut net| async move {
        net.real = true;
        net.start(0..3).await;
        net.reach(&[0], L + 3).await;
        net.start([3]).await;
        net.reach(&[3], L + 3).await;
        net.stop(2).await;
        let (_, listed) = net.watch(0, 2 * L).await;
        assert!(net.records(0, 1).await.values().any(|record| record[0] == 2) && within(&listed, 1) > 5);
        net.assert_none_blocked().await;
    });
}

#[test]
fn a_turn_erases_both_sessions_and_a_walker_follows() {
    run(0, 7, 4, |mut net| async move {
        net.real = true;
        net.start(0..6).await;
        net.reach(&[0, 4, 5], L + 3).await;
        net.change(&[0, 1, 4, 5], &[4, 5], &[0, 1, 2]).await;
        net.reach(&[0, 1, 2, 3], 2 * L - 5).await;
        let files = async |i| net.context.scan(&format!("sessions-{i}")).await.unwrap().len();
        assert!(files(2).await == 2 && files(3).await > 0);
        net.reach(&[0, 1, 2, 3], 2 * L + 12).await;
        assert!(files(2).await == 0 && files(3).await == 0 && net.form(0).card(2).is_none());
        assert!(net.records(0, 2).await.values().all(|record| record[0] == 1));
        net.start_with(6, true, true).await;
        net.reach(&[6], 2 * L + 12).await;
        net.assert_none_blocked().await;
    });
}

/// Member 3 loses the counter of its chain store, whose name holds 16 bytes of its key store.
async fn lose_counter(net: &Testnet) {
    let life = harness::hex(&net.context.logical_blob("keys-3", b"left").unwrap()[8..24]);
    net.context.remove(&format!("node-3-{life}-counter"), None).await.unwrap();
}

#[test]
fn a_member_whose_vote_key_is_erased_keeps_no_session() {
    run(0, 4, 4, |mut net| async move {
        net.real = true;
        net.start(0..4).await;
        net.reach(&[0, 1, 2, 3], L + 20).await;
        net.stop(3).await;
        assert!(!net.context.scan("sessions-3").await.unwrap().is_empty());
        lose_counter(&net).await;
        net.start([3]).await;
        net.reach(&[3], L + 25).await;
        assert!(!net.status(3).await.signer && net.context.scan("sessions-3").await.unwrap().is_empty());
        net.reach(&[3], 2 * L + 5).await;
        net.assert_none_blocked().await;
    });
}

/// The epochs that the files of node 3 name.
async fn named(net: &Testnet) -> Vec<u64> {
    let files = net.context.scan("sessions-3").await.unwrap_or_default();
    let mut epochs: Vec<_> =
        files.iter().map(|file| u64::from_be_bytes(*file.first_chunk().unwrap())).collect();
    epochs.sort();
    epochs
}

/// Old keys attest a turn that the chain of node 3 lacks. With a quorum of them it halts.
#[test]
fn a_node_that_halts_erases_its_sessions_also_at_a_later_start() {
    for keys in [2, 3] {
        run(0, 5, 4, move |mut net| async move {
            net.real = true;
            net.start(0..4).await;
            net.reach(&[3], 2 * L + 10).await;
            assert_eq!(named(&net).await, [2, 3]);
            let domain = net.genesis.header().digest();
            let fresh = |i: usize| (net.ids[i].clone(), VoteKey::new(Plain::generate(&[i as u8; 32]).1));
            let members = Map::from_iter_dedup((1..5).map(fresh));
            let forged =
                Block::new(&net.params, 1, [7; 48], domain, vec![], Some(members.clone()), Bytes::new());
            let header = forged.unwrap().header().clone();
            let voters = Voters::<Id, Plain>::new(domain, net.genesis.named().unwrap()).unwrap();
            let body = vote::attestation(1, &header.digest());
            let signed = (0..keys).map(|i| {
                let secret = VoteSecret::from_seed(&genesis_seed(i));
                Party::signer(voters.clone(), &net.ids[i], secret).unwrap().sign(&body).unwrap()
            });
            let attestations = voters.assemble(keys, signed).unwrap();
            let turn = Message::Turn(Turn { header, attestations, members }, Bytes::new(), Bytes::new());
            let quota = Quota::per_second(NZU32!(16));
            let (mut gossip, _) = net.oracle.control(net.ids[4].clone()).register(5, quota).await.unwrap();
            gossip.send(Recipients::One(net.ids[3].clone()), turn.encode(), false);
            net.context.sleep(Duration::from_millis(200)).await;
            let halts = keys == 3;
            assert_eq!(net.node(3).status().await.is_none(), halts);
            assert_eq!(named(&net).await, if halts { &[][..] } else { &[2, 3] });
            if halts {
                // A file that a crash left behind goes at a start on the dead store.
                net.stop(3).await;
                let blob = net.context.open("sessions-3", &u64::MAX.to_be_bytes()).await.unwrap().0;
                blob.sync().await.unwrap();
                drop(blob);
                assert_eq!(named(&net).await, [u64::MAX]);
                net.start([3]).await;
                net.context.sleep(Duration::from_millis(200)).await;
                assert!(named(&net).await.is_empty());
            }
        });
    }
}

/// Node 3 stops with both sessions on disk, gets a whole file of node 2 under the names of later epochs, as from a
/// chain that is further on, and starts again within its epoch.
#[test]
fn files_that_name_a_later_epoch_go_at_the_next_entry() {
    for signs in [true, false] {
        run(0, 4, 4, move |mut net| async move {
            net.real = true;
            net.start(0..4).await;
            net.reach(&[3], 2 * L + 10).await;
            net.stop(3).await;
            assert_eq!(named(&net).await, [2, 3]);
            let file = net.context.scan("sessions-2").await.unwrap().remove(0);
            let (blob, len) = net.context.open("sessions-2", &file).await.unwrap();
            let bytes = blob.read_at(0, len as usize, Default::default()).await.unwrap().coalesce();
            drop(blob);
            for epoch in [4, 1000, u64::MAX] {
                let name = [&epoch.to_be_bytes()[..], &file[8..]].concat();
                let blob = net.context.open("sessions-3", &name).await.unwrap().0;
                blob.write_at(0, bytes.as_ref().to_vec(), Default::default()).await.unwrap();
                blob.sync().await.unwrap();
            }
            if !signs {
                lose_counter(&net).await;
            }
            net.start([3]).await;
            assert_eq!(net.status(3).await.signer, signs);
            net.context.sleep(Duration::from_millis(50)).await;
            assert!(net.status(3).await.tip.height < 3 * L - 1);
            assert_eq!(named(&net).await, if signs { &[2, 3][..] } else { &[] });
            if signs {
                // The own session of the next epoch still serves, with no holder to spare.
                net.stop(0).await;
                assert!(within(&net.watch(3, 4 * L).await.0, 3) > 10);
            }
            net.assert_none_blocked().await;
        });
    }
}

#[test]
fn a_restart_with_a_gap_and_a_slow_disk_blocks_nobody() {
    for after in [160, 200, 240] {
        run(0, 4, 4, move |mut net| async move {
            net.start(0..4).await;
            net.reach(&[0, 1, 2, 3], L + 2).await;
            net.stop(3).await;
            net.reach(&[0], L + 20).await;
            net.start([3]).await;
            net.context.sleep(Duration::from_millis(after)).await;
            net.stop(3).await;
            net.load = Duration::from_millis(100);
            net.start([3]).await;
            net.reach(&[3], 2 * L + 2).await;
            net.assert_none_blocked().await;
        });
    }
}

#[test]
fn the_loss_of_a_file_brings_back_no_older_board() {
    run(0, 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[2], 2 * L - 8).await;
        net.stop(3).await;
        for _ in 0..2 {
            net.stop(2).await;
            let version =
                |name: &[u8]| net.context.logical_blob("board-2", name).unwrap().get(..8).map(Vec::from);
            let newer: &[u8] = if version(b"left") > version(b"right") { b"left" } else { b"right" };
            net.context.remove("board-2", Some(newer)).await.unwrap();
            net.start([2]).await;
        }
        let (signed, _) = net.watch(2, 2 * L + 10).await;
        assert!(within(&signed, 2) > 5);
        net.assert_none_blocked().await;
    });
}

#[test]
#[should_panic(expected = "the board does not fit")]
fn a_node_that_lost_its_board_does_not_start() {
    run(0, 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[2], L + 8).await;
        net.stop(2).await;
        net.context.remove("board-2", None).await.unwrap();
        net.start([2]).await;
        net.reach(&[2], L + 20).await;
    });
}
