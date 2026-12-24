//! Each party passes a turn only on a quorum of attestations: nodes that wait, walk or have stopped.

mod forge;
mod testnet;

use bytes::Bytes;
use chain_core::{header::Header, list::shorten, vote};
use chain_epochs::{
    Block, Form, Members,
    directory::{Addressed, Directory},
    elector::InTurn,
    observer::Observer,
    rules::Item,
    wire::{Attestation, Message, Turn},
};
use chain_scheme::{List, Party, RustCrypto, Signature, simplex::Scheme};
use commonware_codec::{Decode, Encode};
use commonware_consensus::types::Epoch;
use commonware_macros::select;
use commonware_p2p::{Address, Provider as _, Receiver as _, Recipients, Sender as _};
use commonware_runtime::{
    Blob as _, Clock as _, Runner as _, Spawner as _, Storage as _, Supervisor as _, WriteOptions,
    deterministic::Runner,
};
use commonware_utils::ordered::{Map, Set};
use forge::{finalize_in, first_term, list, serve, show_final};
use futures::{FutureExt as _, future::BoxFuture};
use std::{
    net::SocketAddr,
    sync::{Arc, Mutex},
    time::Duration,
};
use testnet::{GOSSIP, Id, Options, Testnet, find_seed, genesis_seed, key, params};

const ALL: [usize; 4] = [0, 1, 2, 3];

/// A turn to other keys at the end of the first epoch, attested by the first `keys` members.
fn false_turn<F>(net: &Testnet<F>, keys: usize) -> Turn<Id> {
    let members: Members<Id> = net.genesis.named().unwrap().map_values(|_, _| key(&[3; 32]));
    let (height, genesis) = (net.params.length - 1, net.genesis.header().digest());
    let block =
        Block::new(&net.params, height, [7; 48], genesis, vec![], Some(members.clone()), Bytes::new());
    let header = block.unwrap().header().clone();
    let signers: Vec<_> = (0..keys).map(|i| first_term(net, i, &genesis_seed(i)).unwrap()).collect();
    Turn { attestations: list(&signers, &vote::attestation(height, &header.digest())), header, members }
}

/// The same bytes with one bit of the last signature changed.
fn spoiled(list: &[u8]) -> Bytes {
    let mut bytes = list.to_vec();
    bytes[list.len() - 3000] ^= 1;
    bytes.into()
}

/// Member 3 is down and member 2 shows no attestation, so members 0 and 1 wait at the first turn.
async fn stuck_at_a_turn(net: &mut Testnet) -> Header {
    net.start_all(0..2).await;
    net.start_with(2, Options { mute: true, ..net.options }).await;
    net.reach(&[0, 1, 2], 9).await;
    assert!(!net.within(3, &[0], |s| s.entered).await);
    net.status(0).await.tip
}

#[test]
fn a_node_that_waits_at_a_turn_waits_on_after_a_restart() {
    Runner::seeded(25).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
        stuck_at_a_turn(&mut net).await;
        net.stop(0).await;
        net.start(0).await;
        assert!(!net.within(3, &[0], |s| s.entered).await);
        assert!(find_seed(&net.read_disk(0), &key(&genesis_seed(0))).is_some());
        net.stop(2).await;
        net.start(2).await;
        net.pass_turn(&[0, 1, 2], 9).await;
        assert!(find_seed(&net.read_disk(0), &key(&genesis_seed(0))).is_none());
    });
}

/// The third attestation counts only if it is valid and on the node's own header. One on another
/// header draws no blame, since its signer may have been misled.
#[test]
fn only_a_valid_attestation_of_the_same_header_counts() {
    for (signed, named, enters, blocks) in [(0, 0, true, false), (1, 0, false, true), (1, 1, false, false)] {
        Runner::seeded(26).start(|context| async move {
            let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
            let digests = [stuck_at_a_turn(&mut net).await.digest(), [5; 48]];
            let signer = first_term(&net, 3, &genesis_seed(3)).unwrap();
            let (_, signature) = signer.sign(&vote::attestation(9, &digests[signed])).unwrap();
            let attestation = Attestation { height: 9, digest: digests[named], index: 3, signature };
            let message = Message::<Id>::Attest(attestation).encode();
            net.channel(3, GOSSIP).await.0.send(Recipients::All, message, false);
            assert_eq!(net.within(3, &[0], |s| s.entered).await, enters);
            assert_eq!(net.blocked().await.contains(&(0, 3)), blocks);
        });
    }
}

/// Keys of the first term attest a turn of their own to a small committee. Below the quorum of the
/// old committee the sender is blocked. At the quorum the nodes see a turn that their chain lacks.
#[test]
fn a_false_turn_needs_the_quorum_of_the_old_committee() {
    for (keys, halts) in [(3, false), (6, false), (7, true)] {
        Runner::seeded(27).start(|context| async move {
            let mut net = Testnet::new(context, params(50, 0), 10, 10, Options::default()).await;
            let service = Service::default();
            net.start_observed(0, net.options, Box::new(service.clone())).await;
            net.start_all(1..7).await;
            net.reach(&[0], 3).await;
            let own: Members<Id> =
                Map::from_iter_dedup((6..10).map(|i| (net.ids[i].clone(), key(&[i as u8; 32]))));
            let genesis = net.genesis.header().digest();
            let forged =
                Block::new(&net.params, 1, [7; 48], genesis, vec![], Some(own.clone()), Bytes::new())
                    .unwrap();
            let signers: Vec<_> =
                (10 - keys..10).map(|i| first_term(&net, i, &genesis_seed(i)).unwrap()).collect();
            let attestations = list(&signers, &vote::attestation(1, &forged.header().digest()));
            let turn = Turn { header: forged.header().clone(), attestations, members: own };
            let message = Message::Turn(turn, Bytes::new(), Bytes::new()).encode();
            net.channel(9, GOSSIP).await.0.send(Recipients::All, message, false);
            net.sleep(2000).await;
            assert_eq!(net.node(0).status().await.is_none(), halts);
            assert_eq!(service.0.lock().unwrap().1.contains(&"left"), halts);
            assert_eq!(net.blocked().await.contains(&(0, 9)), !halts);
            assert_eq!(find_seed(&net.read_disk(0), &key(&genesis_seed(0))).is_none(), halts);
        });
    }
}

/// A quorum of keys attests a header at the height of its own term's turn, which lists the keys of this term. Member 0
/// has voted, runs or waits at the next turn, and stops. On an empty chain store it must not vote in this term again.
#[test]
fn a_false_turn_gives_no_second_vote() {
    for waits in [false, true] {
        Runner::seeded(27).start(|context| async move {
            let mut net = Testnet::new(context, params(10, u64::from(waits)), 5, 4, Options::default()).await;
            if waits {
                stuck_at_a_turn(&mut net).await;
            } else {
                net.start_all(ALL).await;
                net.reach(&[0], 3).await;
            }
            let header = Header { domain: net.genesis.header().digest(), ..net.genesis.header().clone() };
            let signers: Vec<_> = (1..4).map(|i| first_term(&net, i, &genesis_seed(i)).unwrap()).collect();
            let attestations = list(&signers, &vote::attestation(0, &header.digest()));
            let turn = Turn { header, attestations, members: net.genesis.named().unwrap().clone() };
            let message = Message::Turn(turn, Bytes::new(), Bytes::new()).encode();
            net.channel(4, GOSSIP).await.0.send(Recipients::One(net.ids[0].clone()), message, false);
            net.sleep(1000).await;
            assert!(net.node(0).status().await.is_none());
            net.stop(0).await;
            net.wipe(0, true);
            net.start(0).await;
            let status = net.status(0).await;
            assert_eq!((status.origin.height, status.signer), (0, false), "{waits}");
        });
    }
}

/// A member is shown a finalization of a block that breaks the rules. It stops at once, and erases
/// its key when the true turn is attested, also if it was restarted in between. A corrupt member has
/// posted a copy of that key as its own, which must not keep it alive.
#[test]
fn a_member_that_stops_inside_a_term_erases_its_key_at_the_turn() {
    for restarts in [false, true] {
        Runner::seeded(28).start(|context| async move {
            let mut net = Testnet::new(context, params(40, 1), 7, 7, Options::default()).await;
            let (others, victim, old) = ([1, 2, 3, 4, 5], 6, key(&genesis_seed(6)));
            net.start_all(1..7).await;
            let corrupt = first_term(&net, 0, &genesis_seed(0)).unwrap();
            let (_, signature) = corrupt.sign(&vote::post(old.bytes())).unwrap();
            let copy =
                Item::<Id>::Post { index: 0, key: old.clone(), extra: Bytes::new(), signature, own: None };
            let message = Message::Item(*corrupt.voters().domain(), copy).encode();
            net.channel(0, GOSSIP).await.0.send(Recipients::All, message, false);
            net.reach(&[victim], 4).await;
            net.cut(&others, &[victim]).await;
            net.cut(&[victim], &others).await;
            let tip = net.status(victim).await.tip;
            let (height, wrong_domain) = (tip.height + 1, [9; 48]);
            let block =
                Block::new(&net.params, height, tip.digest(), wrong_domain, vec![], None, Bytes::new());
            show_final(&net, &block.unwrap(), 5, (0, victim)).await;
            net.sleep(1000).await;
            assert!(net.node(victim).status().await.is_none());
            assert!(find_seed(&net.read_disk(victim), &old).is_some());
            if restarts {
                net.stop(victim).await;
                net.start(victim).await;
            }
            // A turn that lacks one attestation moves no key.
            let forged = false_turn(&net, 4);
            serve(&net, 0, move |_, _| Message::Turn(forged.clone(), Bytes::new(), Bytes::new())).await;
            net.sleep(8000).await;
            assert!(find_seed(&net.read_disk(victim), &old).is_some());
            net.link(&others, &[victim]).await;
            net.link(&[victim], &others).await;
            net.pass_turn(&others, 0).await;
            let next = net.node(1).turn_above(0).await.unwrap().members;
            assert_eq!(next.values()[0], old);
            net.sleep(8000).await;
            assert!(find_seed(&net.read_disk(victim), &old).is_none());
            assert!(find_seed(&net.read_disk(victim), &next.values()[victim]).is_some());
        });
    }
}

/// A node that waits at a turn is shown this turn with a quorum of attestations, and with the
/// committee that it names or another one.
#[test]
fn a_turn_counts_only_with_the_committee_that_it_names() {
    for true_members in [true, false] {
        Runner::seeded(35).start(|context| async move {
            let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
            let header = stuck_at_a_turn(&mut net).await;
            let signers = [0, 1, 3].map(|i| first_term(&net, i, &genesis_seed(i)).unwrap());
            let attestations = list(&signers, &vote::attestation(9, &header.digest()));
            let named = net.status(0).await.members;
            let members = if true_members { named } else { named.map_values(|_, _| key(&[3; 32])) };
            let message = Message::Turn(Turn { header, attestations, members }, Bytes::new(), Bytes::new());
            net.channel(3, GOSSIP).await.0.send(Recipients::All, message.encode(), false);
            assert_eq!(net.within(3, &[0], |s| s.entered).await, true_members);
            assert_eq!(net.blocked().await.contains(&(0, 3)), !true_members);
        });
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Served {
    Truth,
    ShortList,
    SpoiledList,
    OtherMembers,
    SiblingBlock,
    SiblingFinalization,
    SpoiledFinalization,
    FinalizationOfAnotherEpoch,
}

/// The only peer that a newcomer reaches serves the first turn, or something near it. A false turn leaves the
/// newcomer at genesis, and a false block or finalization keeps it from starting.
#[test]
fn a_walk_takes_only_what_was_attested() {
    use Served::*;
    let turns = [(Truth, Some(5)), (ShortList, Some(0)), (SpoiledList, Some(0)), (OtherMembers, Some(0))];
    let floors = [SiblingBlock, SiblingFinalization, SpoiledFinalization, FinalizationOfAnotherEpoch];
    for (served, origin) in turns.into_iter().chain(floors.map(|served| (served, None))) {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 6, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 0).await;
            let mut turn = net.node(0).turn_above(0).await.unwrap();
            let block = net.node(0).block(5).await.unwrap().inner().clone();
            let (parent, domain, named) = (turn.header.parent, turn.header.domain, block.named().cloned());
            let sibling = Block::new(&net.params, 5, parent, domain, vec![], named, "other".into()).unwrap();
            let pick = |false_one| if served == false_one { &sibling } else { &block };
            let epoch = u64::from(served == FinalizationOfAnotherEpoch);
            let mut finalization = finalize_in(&net, epoch, pick(SiblingFinalization), 3);
            match served {
                ShortList => turn.attestations = shorten(4, 3, 2, &turn.attestations).unwrap().into(),
                SpoiledList => turn.attestations = spoiled(&turn.attestations),
                OtherMembers => turn.members = turn.members.map_values(|_, _| key(&[3; 32])),
                SpoiledFinalization => {
                    finalization.certificate = List::new(spoiled(finalization.certificate.bytes())).unwrap()
                }
                _ => {}
            }
            let answer = Message::Turn(turn, finalization.encode(), pick(SiblingBlock).encode());
            let mut first = true;
            serve(&net, 5, move |above, flag| {
                if flag || std::mem::take(&mut first) { answer.clone() } else { Message::Nothing(above) }
            })
            .await;
            net.cut(&ALL, &[4]).await;
            net.start_with(4, Options { walk: true, only: Some(&[5]), ..net.options }).await;
            let started = select! {
                status = net.node(4).status() => status.map(|status| status.origin.height),
                _ = net.sleep(20_000) => None,
            };
            assert_eq!(started, origin, "{served:?}");
        });
    }
}

/// The only peer answers each request for the block late: once, or each time.
#[test]
fn a_late_answer_does_not_hold_a_walk_up() {
    for always in [false, true] {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 6, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 0).await;
            let turn = net.node(0).turn_above(0).await.unwrap();
            let block = net.node(0).block(5).await.unwrap().inner().clone();
            let whole = Message::Turn(turn.clone(), finalize_in(&net, 0, &block, 3).encode(), block.encode());
            let (mut sender, mut receiver) = net.channel(5, GOSSIP).await;
            let params = net.params;
            net.context.child("server").spawn(move |context| async move {
                let mut first = true;
                while let Ok((from, bytes)) = receiver.recv().await {
                    let Ok(Message::Want(above, floor)) = Message::<Id>::decode_cfg(bytes, &params) else {
                        continue;
                    };
                    let answer = match (above, floor) {
                        (_, true) => whole.clone(),
                        (0, _) => Message::Turn(turn.clone(), Bytes::new(), Bytes::new()),
                        _ => Message::Nothing(above),
                    };
                    if floor && (always || std::mem::take(&mut first)) {
                        context.sleep(Duration::from_millis(700)).await;
                    }
                    sender.send(Recipients::One(from), answer.encode(), false);
                }
            });
            net.cut(&ALL, &[4]).await;
            net.start_with(4, Options { walk: true, only: Some(&[5]), ..net.options }).await;
            let started = select! {
                status = net.node(4).status() => status.map(|status| status.origin.height),
                _ = net.sleep(10_000) => None,
            };
            assert_eq!(started, Some(5));
        });
    }
}

/// Both peers answer each request for the block late, or peer 5 sends a false block in place of each answer.
#[test]
fn late_and_planted_blocks_do_not_hold_a_walk_up() {
    for plants in [false, true] {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 0).await;
            let turn = net.node(0).turn_above(0).await.unwrap();
            let block = net.node(0).block(5).await.unwrap().inner().clone();
            let whole = Message::Turn(turn.clone(), finalize_in(&net, 0, &block, 3).encode(), block.encode());
            let junk = Message::Turn(turn.clone(), Bytes::new(), net.genesis.encode());
            for peer in [5, 6] {
                let (mut sender, mut receiver) = net.channel(peer, GOSSIP).await;
                let (params, turn, whole, junk) = (net.params, turn.clone(), whole.clone(), junk.clone());
                net.context.child("server").with_attribute("peer", peer).spawn(move |context| async move {
                    while let Ok((from, bytes)) = receiver.recv().await {
                        let Ok(Message::Want(above, floor)) = Message::<Id>::decode_cfg(bytes, &params)
                        else {
                            continue;
                        };
                        let answer = match (above, floor) {
                            (1.., _) if plants && peer == 5 => junk.clone(),
                            (_, true) => whole.clone(),
                            (0, _) => Message::Turn(turn.clone(), Bytes::new(), Bytes::new()),
                            _ => Message::Nothing(above),
                        };
                        if floor && !plants {
                            context.sleep(Duration::from_millis(700)).await;
                        }
                        sender.send(Recipients::One(from), answer.encode(), false);
                    }
                });
            }
            let only: &[usize] = if plants { &[6, 5] } else { &[5, 6] };
            net.cut(&ALL, &[4]).await;
            net.start_with(4, Options { walk: true, only: Some(only), ..net.options }).await;
            let started = select! {
                status = net.node(4).status() => status.map(|status| status.origin.height),
                _ = net.sleep(20_000) => None,
            };
            assert_eq!(started, Some(5), "{plants}");
        });
    }
}

/// Peer 5 shows an old turn and nothing above it. Peer 4 joined by a walk, so it lacks the block of
/// that turn, and it is silent at first.
#[test]
fn a_walk_goes_on_if_no_peer_holds_the_block_of_its_turn() {
    for late in [false, true] {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 16).await;
            net.start_with(4, Options { walk: true, ..net.options }).await;
            assert!(net.status(4).await.origin.height >= 17 && net.node(4).block(5).await.is_none());
            let turn = net.node(0).turn_above(0).await.unwrap();
            serve(&net, 5, move |above, _| match above {
                0 => Message::Turn(turn.clone(), Bytes::new(), Bytes::new()),
                _ => Message::Nothing(above),
            })
            .await;
            if late {
                net.cut(&[4], &[6]).await;
            }
            net.cut(&ALL, &[6]).await;
            net.start_with(6, Options { walk: true, only: Some(&[5, 4]), ..net.options }).await;
            if late {
                net.sleep(1500).await;
                net.link(&[4], &[6]).await;
            }
            let started = select! {
                status = net.node(6).status() => status.map(|status| status.origin.height),
                _ = net.sleep(60_000) => None,
            };
            assert!(started.is_some_and(|height| height >= 17));
        });
    }
}

/// The only bootstrap peer shows the turn that takes member 3 out and seats newcomer 4, and holds its block back. The
/// walker then asks the members on both sides of this turn, of which it hears one, on time or late. The peer may
/// never say that it has no later turn.
#[test]
fn the_members_end_a_walk_whose_block_is_held_back() {
    for (reached, delay, says) in
        [(0, 20, true), (3, 20, true), (4, 20, true), (3, 700, true), (0, 20, false)]
    {
        Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(10, 0), 7, 4, Options::default()).await;
            let all = [0, 1, 2, 3, 4];
            net.start_all(all).await;
            net.reach(&all, 2).await;
            assert!(net.submit(&net.change(1, &[0, 1, 2, 4], &[4]).await, &ALL).await);
            net.pass_turn(&all, 0).await;
            let turn = net.node(0).turn_above(0).await.unwrap();
            let height = turn.header.height;
            serve(&net, 5, move |above, _| match above < height || !says {
                true => Message::Turn(turn.clone(), Bytes::new(), Bytes::new()),
                false => Message::Nothing(above),
            })
            .await;
            net.cut(&all, &[6]).await;
            net.link_slowly(&[reached], &[6], delay).await;
            net.start_with(6, Options { walk: true, only: Some(&[5]), ..net.options }).await;
            let started = select! {
                status = net.node(6).status() => status.map(|status| status.origin.height),
                _ = net.sleep(30_000) => None,
            };
            assert_eq!(started, Some(height), "{reached} {delay} {says}");
            // The network was told of them before the start too, in the sets that a member gave for this turn.
            let tracked = net.tracked.lock().unwrap();
            let told = |i| tracked.iter().filter(move |told| (told.0, told.1) == (i, height));
            let sets = |i| told(i).map(|told| (&told.2, &told.3)).collect::<Vec<_>>();
            assert!(sets(6).len() > 1 && sets(6).iter().all(|told| *told == sets(0)[0]));
        });
    }
}

/// The only peer is honest. It has used up its answers after the first turn, and would give the block of this turn.
#[test]
fn silence_ends_no_walk() {
    Runner::seeded(29).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.pass_turn(&ALL, 5).await;
        let (mut ask, mut hear) = net.channel(6, GOSSIP).await;
        let mut whole = Vec::new();
        for above in [4, 10] {
            ask.send(Recipients::One(net.ids[0].clone()), Message::<Id>::Want(above, true).encode(), false);
            while whole.len() < above as usize / 5 + usize::from(above == 4) {
                let answer = Message::<Id>::decode_cfg(hear.recv().await.unwrap().1, &net.params);
                whole.extend(answer.ok().filter(|answer| matches!(answer, Message::Turn(..))));
            }
        }
        let mut silent = 6;
        serve(&net, 5, move |above, flag| match above {
            0..5 => whole[0].clone(),
            5 if !flag && silent > 0 => {
                silent -= 1;
                Message::Want(0, false)
            }
            5..11 => whole[1].clone(),
            _ => Message::Nothing(above),
        })
        .await;
        assert_eq!(walks(&mut net, &[5]).await, Some(11));
    });
}

/// Member 3 loses its chain store after its post, and member 2 withholds its attestation of the second turn. The
/// others wait for member 3, which starts by a walk.
#[test]
fn a_member_walks_while_the_others_wait_on_a_turn() {
    Runner::seeded(29).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 6).await;
        net.stop(3).await;
        net.wipe(3, true);
        net.reach(&[0, 1, 2], 15).await;
        net.stop(2).await;
        net.start_with(2, Options { mute: true, ..net.options }).await;
        net.reach(&[0, 1], 19).await;
        assert!(!net.within(3, &[0], |s| s.entered).await);
        net.start_with(3, Options { walk: true, only: Some(&[0, 1]), ..net.options }).await;
        assert!(net.within(20, &[0, 1], |s| s.entered).await);
    });
}

/// Members 4 and 5 show no attestation, so the first turn waits for the one of member 6. It reaches
/// node 0 before this node has taken the turn.
#[test]
fn an_early_attestation_counts_from_its_signer_among_the_newest_four() {
    for (sender, later, enters) in [(6, 3, true), (7, 0, false), (6, 4, false)] {
        Runner::seeded(36).start(|context| async move {
            let mut net = Testnet::new(context, params(12, 1), 8, 7, Options::default()).await;
            for i in 0..6 {
                net.start_with(i, Options { mute: i > 3, ..net.options }).await;
            }
            net.reach(&[0], 9).await;
            let others = [1, 2, 3, 4, 5];
            net.cut(&others, &[0]).await;
            net.reach(&others, 11).await;
            let digest = net.status(1).await.tip.digest();
            let signer = first_term(&net, 6, &genesis_seed(6)).unwrap();
            let (_, signature) = signer.sign(&vote::attestation(11, &digest)).unwrap();
            let mut gossip = net.channel(sender, GOSSIP).await.0;
            for height in 11..=11 + later {
                let junk = Signature::new(vec![0; 3309].into()).unwrap();
                let signature = if height == 11 { signature.clone() } else { junk };
                let message = Message::<Id>::Attest(Attestation { height, digest, index: 6, signature });
                gossip.send(Recipients::One(net.ids[0].clone()), message.encode(), false);
                net.sleep(50).await;
            }
            net.link(&others, &[0]).await;
            net.reach(&[0], 11).await;
            assert_eq!(net.within(5, &[0], |s| s.entered).await, enters);
        });
    }
}

#[derive(Clone, Default)]
struct Service(Arc<Mutex<Kept>>);
type Kept = (Vec<Party<Id, RustCrypto>>, Vec<&'static str>);

impl Observer<Id, RustCrypto> for Service {
    fn entered(&mut self, place: Party<Id, RustCrypto>, _: &Header, _: &Header) {
        let mut kept = self.0.lock().unwrap();
        kept.0.push(place);
        kept.1.push("entered");
    }

    fn left(&mut self) {
        self.0.lock().unwrap().1.push("left");
    }
}

/// A service beside consensus holds the node's place, and can sign only while the term runs.
#[test]
fn the_key_ends_in_memory_when_the_turn_is_taken() {
    Runner::seeded(37).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
        let service = Service::default();
        net.start_observed(0, net.options, Box::new(service.clone())).await;
        net.start(1).await;
        net.start_with(2, Options { mute: true, ..net.options }).await;
        let signs = || service.0.lock().unwrap().0[0].sign(&vote::item(1, &[0; 48])).is_some();
        net.reach(&[0], 3).await;
        assert!(signs());
        net.reach(&[0], 9).await;
        assert!(!net.status(0).await.entered && !signs());
        assert_eq!(service.0.lock().unwrap().1, ["entered", "left"]);
    });
}

#[test]
fn a_turn_that_was_passed_is_dropped_with_no_blame() {
    Runner::seeded(38).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 5), 5, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.pass_turn(&ALL, 0).await;
        let turn = net.node(0).turn_above(0).await.unwrap();
        let message = Message::Turn(turn, Bytes::new(), Bytes::new()).encode();
        net.channel(4, GOSSIP).await.0.send(Recipients::All, message, false);
        net.reach(&ALL, 35).await;
        assert_eq!(net.blocked().await, []);
    });
}

/// A copy of the chain store from just before the turn is put back while the node waits there.
#[test]
fn an_old_copy_gives_no_vote_in_a_term_that_has_ended() {
    Runner::seeded(39).start(|context| async move {
        let mut net = Testnet::new(context, params(10, 1), 4, 4, Options::default()).await;
        net.start_all(0..2).await;
        net.start_with(2, Options { mute: true, ..net.options }).await;
        net.reach(&[0], 8).await;
        // The copy is the last one before the turn and holds the votes, so only the raise at the turn shows it.
        let copy = || ["state", "counter"].map(|part| (part, net.copy(&net.named(0, part))));
        let mut copies = copy();
        while net.status(0).await.tip.height < 9 {
            copies = copy();
            net.context.sleep(Duration::from_millis(1)).await;
        }
        net.stop(0).await;
        let old = net.named(0, "votes-0");
        net.wipe(0, true);
        for (part, copy) in copies {
            net.restore(&net.named(0, part), copy).await;
        }
        for name in net.context.scan(&old).await.unwrap() {
            let (blob, _) = net.context.open(&net.named(0, "votes-0"), &name).await.unwrap();
            let bytes = net.context.logical_blob(&old, &name).unwrap();
            blob.write_at(0, bytes, WriteOptions::SYNC).await.unwrap();
        }
        net.start(0).await;
        let status = net.status(0).await;
        assert_eq!((status.origin.height, status.signer), (0, false));
    });
}

/// A member of genesis starts late by a walk, after a change has dropped it.
#[test]
fn a_walk_erases_a_first_key_that_never_ran() {
    Runner::seeded(40).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 0), 5, 5, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&[0], 2).await;
        assert!(net.submit(&net.change(1, &ALL, &[]).await, &ALL).await);
        net.pass_turn(&ALL, 0).await;
        net.start_with(4, Options { walk: true, ..net.options }).await;
        net.pass_turn(&[4], 0).await;
        assert!(find_seed(&net.read_disk(4), &key(&genesis_seed(4))).is_none());
    });
}

#[test]
fn a_walk_from_a_trusted_turn_erases_a_first_key_that_never_ran() {
    Runner::seeded(42).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 1), 5, 5, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&[0], 2).await;
        assert!(net.submit(&net.change(1, &ALL, &[]).await, &ALL).await);
        net.pass_turn(&ALL, 0).await;
        let status = net.status(0).await;
        net.trusted = Some((status.genesis, status.origin.clone(), status.members));
        net.start_with(4, Options { walk: true, ..net.options }).await;
        net.pass_turn(&[4], status.origin.height).await;
        assert!(find_seed(&net.read_disk(4), &key(&genesis_seed(4))).is_none());
    });
}

#[test]
fn the_key_ends_in_memory_at_a_halt() {
    Runner::seeded(41).start(|context| async move {
        let mut net = Testnet::new(context, params(50, 0), 4, 4, Options::default()).await;
        let service = Service::default();
        net.start_observed(3, net.options, Box::new(service.clone())).await;
        let signs = || service.0.lock().unwrap().0[0].sign(&vote::item(1, &[0; 48])).is_some();
        net.sleep(100).await;
        assert!(signs());
        let genesis = net.genesis.header().digest();
        let block = Block::new(&net.params, 1, genesis, [9; 48], vec![], None, Bytes::new()).unwrap();
        show_final(&net, &block, 3, (0, 3)).await;
        net.sleep(1000).await;
        assert!(net.node(3).status().await.is_none() && !signs());
        assert_eq!(service.0.lock().unwrap().1, ["entered", "left"]);
    });
}

/// Lists, with a count of the halts for which the node has waited, a call at each, which may hold it for good, and a
/// count of the starts on an empty chain store.
#[derive(Clone, Default)]
struct Told(Arc<Mutex<usize>>, Option<Arc<dyn Fn() -> bool + Send + Sync>>, Arc<Mutex<usize>>);

impl Form<Id, RustCrypto> for Told {
    const NAME: u32 = 102;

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

    fn fresh(&self) {
        *self.2.lock().unwrap() += 1
    }

    fn halts(&self) -> BoxFuture<'static, ()> {
        let Told(count, call, _) = self.clone();
        async move {
            *count.lock().unwrap() += 1;
            if call.is_some_and(|hangs| hangs()) {
                futures::future::pending().await
            }
        }
        .boxed()
    }
}

#[test]
fn the_form_is_told_of_an_empty_store_a_halt_and_a_dead_store() {
    Runner::seeded(43).start(|context| async move {
        let told = Told::default();
        let form = told.clone();
        let form = Box::new(move |_| form.clone());
        let mut net = Testnet::formed(context, params(50, 0), 4, 4, Options::default(), form).await;
        let mut counts = Vec::new();
        for breaks in [false, true, false] {
            net.start(3).await;
            net.sleep(100).await;
            counts.push(*told.0.lock().unwrap());
            if breaks {
                let genesis = net.genesis.header().digest();
                let block = Block::new(&net.params, 1, genesis, [9; 48], vec![], None, Bytes::new()).unwrap();
                show_final(&net, &block, 3, (0, 3)).await;
                net.sleep(1000).await;
            }
            net.stop(3).await;
        }
        assert_eq!((counts, *told.0.lock().unwrap(), *told.2.lock().unwrap()), (vec![0, 0, 2], 2, 1));
    });
}

/// A quorum attests a turn that the chain of member 3 lacks. What the form holds ends before the slot of the key.
#[test]
fn the_form_halts_before_the_keys_settle() {
    Runner::seeded(43).start(|context| async move {
        let disk = context.child("disk");
        let holds =
            move || find_seed(&disk.logical_blob("keys-3-0", b"left").unwrap(), &key(&genesis_seed(3)));
        let told = Told(
            Arc::default(),
            Some(Arc::new(move || holds().is_none() && panic!("the key has gone"))),
            Arc::default(),
        );
        let form = told.clone();
        let form = Box::new(move |_| form.clone());
        let mut net = Testnet::formed(context, params(6, 0), 5, 4, Options::default(), form).await;
        net.start_all(ALL).await;
        net.reach(&[3], 7).await;
        let message = Message::Turn(false_turn(&net, 3), Bytes::new(), Bytes::new()).encode();
        net.channel(4, GOSSIP).await.0.send(Recipients::One(net.ids[3].clone()), message, false);
        net.sleep(1000).await;
        assert!(
            *told.0.lock().unwrap() == 1 && find_seed(&net.read_disk(3), &key(&genesis_seed(3))).is_none()
        );
    });
}

/// Member 3 is led onto a false branch, on which it runs or waits, meets the true turn, and crashes while its form
/// halts. After the restart the honest members show the turn again, and it erases its key.
#[test]
fn a_crash_in_a_halt_still_ends_the_key() {
    for waits in [false, true] {
        Runner::seeded(43).start(|context| async move {
            let first = std::sync::atomic::AtomicBool::new(true);
            let hangs = move || first.swap(false, std::sync::atomic::Ordering::SeqCst);
            let told = Told(Arc::default(), Some(Arc::new(hangs)), Arc::default());
            let form = told.clone();
            let mut net = Testnet::formed(
                context,
                params(20, 1),
                5,
                4,
                Options::default(),
                Box::new(move |_| form.clone()),
            )
            .await;
            let (others, domain) = ([0, 1, 2], net.genesis.header().digest());
            net.start_all(ALL).await;
            if waits {
                net.reach(&[3], 10).await;
            }
            net.cut(&others, &[3]).await;
            net.pass_turn(&others, 0).await;
            let (turn, mut tip) = (net.node(0).turn_above(0).await.unwrap(), net.status(3).await.tip);
            while tip.height < turn.header.height {
                let truth = net.node(0).block(tip.height + 1).await.unwrap().inner().clone();
                let named = truth.named().cloned().filter(|_| waits);
                let other =
                    Block::new(&net.params, tip.height + 1, tip.digest(), domain, vec![], named, "a".into());
                let follows = waits && tip.height + 1 < turn.header.height;
                show_final(&net, &if follows { truth } else { other.unwrap() }, 3, (4, 3)).await;
                net.sleep(100).await;
                tip = net.status(3).await.tip;
            }
            let message = Message::Turn(turn, Bytes::new(), Bytes::new()).encode();
            net.channel(4, GOSSIP).await.0.send(Recipients::One(net.ids[3].clone()), message, false);
            net.sleep(500).await;
            assert_eq!(*told.0.lock().unwrap(), 1);
            net.stop(3).await;
            net.link(&others, &[3]).await;
            net.start(3).await;
            net.sleep(10_000).await;
            assert!(find_seed(&net.read_disk(3), &key(&genesis_seed(3))).is_none(), "{waits}");
        });
    }
}

/// Member 6 hears nothing of the first epoch but single final blocks, which cheater 5 shows it in each interval.
/// Four members then wait for it in the second epoch.
#[test]
fn a_member_that_is_fed_single_blocks_catches_up() {
    Runner::seeded(44).start(|context| async move {
        let mut net = Testnet::new(context, params(60, 0), 7, 7, Options::default()).await;
        let (others, mut waited) = ([0, 1, 2, 3, 4], 0);
        net.cut(&others, &[6]).await;
        net.start_all(others).await;
        net.reach(&[0], 9).await;
        net.start(6).await;
        for height in 1.. {
            show_final(&net, net.node(0).block(height).await.unwrap().inner(), 5, (5, 6)).await;
            net.sleep(300).await;
            if waited == 0 && net.status(0).await.tip.height > 61 {
                net.stop(4).await;
                net.link(&others, &[6]).await;
            }
            waited += usize::from(net.status(0).await.tip.height > 61);
            if waited == 6 {
                break;
            }
        }
        assert!(net.status(6).await.tip.height > 61);
    });
}

/// A network that is given addresses dials only its first set of peers.
#[test]
fn a_bootstrap_peer_can_be_dialed() {
    Runner::seeded(30).start(|context| async move {
        let net = Testnet::new(context, params(6, 1), 6, 4, Options::default()).await;
        let address = |port| Address::from(SocketAddr::from(([10, 0, 0, 1], port)));
        let book = Map::from_iter_dedup(net.ids.iter().cloned().zip((1..).map(address)));
        let members = net.genesis.named().unwrap().keys();
        let followers = Set::from_iter_dedup([net.ids[4].clone()]);
        Addressed(net.oracle.socket_manager(), book).track(9, members, followers, &net.ids[5..]);
        let tracked = net.oracle.manager().peer_set(9).await.unwrap();
        let dialed = |i: usize| tracked.primary.position(&net.ids[i]).is_some();
        assert_eq!([3, 4, 5].map(dialed), [true, false, true]);
    });
}

/// A stopped member hears the true turn from peer 0 alone, after a delay.
#[test]
fn a_stopped_member_takes_a_late_turn() {
    let mut seen = Vec::new();
    for delay in [300u64, 700] {
        let erased = Runner::seeded(28).start(|context| async move {
            let mut net = Testnet::new(context, params(40, 1), 7, 7, Options::default()).await;
            let (others, victim, old) = ([1, 2, 3, 4, 5], 6, key(&genesis_seed(6)));
            net.start_all(1..7).await;
            net.reach(&[victim], 4).await;
            net.cut(&others, &[victim]).await;
            net.cut(&[victim], &others).await;
            let tip = net.status(victim).await.tip;
            let block =
                Block::new(&net.params, tip.height + 1, tip.digest(), [9; 48], vec![], None, Bytes::new());
            show_final(&net, &block.unwrap(), 5, (0, victim)).await;
            net.pass_turn(&others, 0).await;
            assert!(net.node(victim).status().await.is_none());
            let turn = net.node(1).turn_above(0).await.unwrap();
            for i in others {
                net.stop(i).await;
            }
            let (mut sender, mut receiver) = net.channel(0, GOSSIP).await;
            net.context.child("server").spawn(move |context| async move {
                while let Ok((from, _)) = receiver.recv().await {
                    if from == turn.members.keys()[victim] {
                        context.sleep(Duration::from_millis(delay)).await;
                        sender.send(
                            Recipients::One(from),
                            Message::Turn(turn.clone(), Bytes::new(), Bytes::new()).encode(),
                            false,
                        );
                    }
                }
            });
            net.sleep(60_000).await;
            find_seed(&net.read_disk(victim), &old).is_none()
        });
        seen.push((delay, erased));
    }
    assert!(seen.iter().all(|one| one.1), "{seen:?}");
}

/// Both peers answer each request more than two ticks late.
#[test]
fn slow_peers_do_not_hold_a_walk_up() {
    Runner::seeded(29).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.pass_turn(&ALL, 0).await;
        let turn = net.node(0).turn_above(0).await.unwrap();
        let block = net.node(0).block(5).await.unwrap().inner().clone();
        let whole = Message::Turn(turn.clone(), finalize_in(&net, 0, &block, 3).encode(), block.encode());
        for i in [5, 6] {
            let (sender, mut receiver) = net.channel(i, GOSSIP).await;
            let (params, turn, whole) = (net.params, turn.clone(), whole.clone());
            net.context.child("server").spawn(move |context| async move {
                while let Ok((from, bytes)) = receiver.recv().await {
                    let answer = match Message::<Id>::decode_cfg(bytes, &params) {
                        Ok(Message::Want(_, true)) => whole.clone(),
                        Ok(Message::Want(0, _)) => Message::Turn(turn.clone(), Bytes::new(), Bytes::new()),
                        Ok(Message::Want(above, _)) => Message::Nothing(above),
                        _ => continue,
                    };
                    let mut sender = sender.clone();
                    context.child("late").spawn(move |context| async move {
                        context.sleep(Duration::from_millis(1200)).await;
                        sender.send(Recipients::One(from), answer.encode(), false);
                    });
                }
            });
        }
        net.cut(&ALL, &[4]).await;
        net.start_with(4, Options { walk: true, only: Some(&[5, 6]), ..net.options }).await;
        let started = select! {
            status = net.node(4).status() => status.map(|status| status.origin.height),
            _ = net.sleep(60_000) => None,
        };
        assert_eq!(started, Some(5));
    });
}

/// Peer i answers each request by `answer`, after a delay.
async fn serve_late(
    net: &Testnet,
    i: usize,
    delay: u64,
    answer: impl Fn(u64, bool) -> Option<Message<Id>> + Send + 'static,
) {
    let ((sender, mut receiver), params) = (net.channel(i, GOSSIP).await, net.params);
    net.context.child("server").with_attribute("peer", i).spawn(move |context| async move {
        while let Ok((from, bytes)) = receiver.recv().await {
            if let Ok(Message::Want(above, flag)) = Message::<Id>::decode_cfg(bytes, &params)
                && let Some(answer) = answer(above, flag)
            {
                let mut sender = sender.clone();
                context.child("late").spawn(move |context| async move {
                    context.sleep(Duration::from_millis(delay)).await;
                    sender.send(Recipients::One(from), answer.encode(), false);
                });
            }
        }
    });
}

/// The height of the turn at which node 4 starts after a walk among these peers. It hears no member.
async fn walks(net: &mut Testnet, only: &'static [usize]) -> Option<u64> {
    net.cut(&ALL, &[4]).await;
    net.start_with(4, Options { walk: true, only: Some(only), ..net.options }).await;
    select! {
        status = net.node(4).status() => status.map(|status| status.origin.height),
        _ = net.sleep(120_000) => None,
    }
}

/// Both peers are equally slow. One lags and says that it has nothing, and the other holds the turn.
#[test]
fn a_late_word_of_the_peer_that_is_asked_waits_for_the_second_round() {
    for (delay, lags) in [(300, 5), (1200, 5), (1750, 5), (1750, 6), (2250, 5), (2750, 5), (2750, 6)] {
        let started = Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 0).await;
            let turn = net.node(0).turn_above(0).await.unwrap();
            let block = net.node(0).block(5).await.unwrap().inner().clone();
            let whole = Message::Turn(turn.clone(), finalize_in(&net, 0, &block, 3).encode(), block.encode());
            for i in [5, 6] {
                let (bare, whole) = (Message::Turn(turn.clone(), Bytes::new(), Bytes::new()), whole.clone());
                serve_late(&net, i, delay, move |above, flag| match (above, flag) {
                    _ if i == lags => Some(Message::Nothing(above)),
                    (_, true) => Some(whole.clone()),
                    (0, _) => Some(bare.clone()),
                    _ => Some(Message::Nothing(above)),
                })
                .await;
            }
            walks(&mut net, &[5, 6]).await
        });
        assert_eq!(started, Some(5), "{delay} ms, peer {lags} lags");
    }
}

/// Peer 6 answers at once and gives no block. Peer 5 is slow, holds a later turn and lacks the block of the first.
#[test]
fn a_late_turn_that_was_taken_does_not_replace_a_later_one() {
    for (only, bare) in [(&[5, 6], false), (&[5, 6], true), (&[6, 5], true)] {
        let started = Runner::seeded(29).start(|context| async move {
            let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
            net.start_all(ALL).await;
            net.pass_turn(&ALL, 5).await;
            let plain = |turn| Message::Turn(turn, Bytes::new(), Bytes::new());
            let one = plain(net.node(0).turn_above(0).await.unwrap());
            let two = plain(net.node(0).turn_above(5).await.unwrap());
            let (mut ask, mut hear) = net.channel(6, GOSSIP).await;
            ask.send(Recipients::One(net.ids[0].clone()), Message::<Id>::Want(10, true).encode(), false);
            let whole = loop {
                let answer = Message::<Id>::decode_cfg(hear.recv().await.unwrap().1, &net.params);
                if let Ok(answer @ Message::Turn(..)) = answer {
                    break answer;
                }
            };
            for i in ALL {
                net.stop(i).await;
            }
            for (i, delay) in [(5, 1200), (6, 0)] {
                let (one, two, whole) = (one.clone(), two.clone(), whole.clone());
                serve_late(&net, i, delay, move |above, flag| match (above, flag) {
                    (0, _) => Some(one.clone()),
                    (4, true) if i == 5 && bare => Some(one.clone()),
                    (5, false) if i == 5 => Some(two.clone()),
                    (10, true) if i == 5 => Some(whole.clone()),
                    (_, false) => Some(Message::Nothing(above)),
                    _ => None,
                })
                .await;
            }
            walks(&mut net, only).await
        });
        assert_eq!(started, Some(11), "{only:?}, {bare}");
    }
}
