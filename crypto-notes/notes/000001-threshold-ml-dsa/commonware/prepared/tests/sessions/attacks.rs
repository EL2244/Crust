//! Attacks by one crafted member.

use crate::testnet::*;
use bytes::Bytes;
use chain_prepared::{
    board::{Entry, Post},
    posts::digest,
    service::{identity, record, setup},
    streams::{HEAD, KEYS, Message, SHARD, TABLE, fragment},
};
use commonware_codec::{Decode, Encode};
use commonware_cryptography::Digestible;
use commonware_macros::select;
use commonware_p2p::{Receiver as _, Recipients, Sender as _, simulated::Link};
use commonware_runtime::{Clock, Runner, Spawner, Supervisor, deterministic};
use commonware_utils::probability;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex},
    time::Duration,
};
use varve::{Identity, Member, Plan, Setup, Step, wire::Digest};

type Net = Testnet<2>;

fn session<const H: usize>(net: &Testnet<H>, i: usize) -> (Setup, Identity) {
    let setup = setup(net.shape.plan, &net.genesis.digest().0, 1, net.genesis.extras()).unwrap();
    (setup, identity(&genesis_service(i)).0)
}

fn signed(setup: &Setup, me: &Identity, entry: Entry) -> Bytes {
    Message::Entry(entry.sign(setup, me, &[0; 32]).unwrap()).encode()
}

fn posted(setup: &Setup, me: &Identity, round: u16, head: &[u8]) -> Bytes {
    let post = Post { step: head[4], size: head.len() as u32, digest: digest(head) };
    signed(setup, me, Entry::Post { round, sender: 4, post, signature: Bytes::new() })
}

fn lacks(setup: &Setup, me: &Identity) -> Bytes {
    signed(setup, me, Entry::Heads { round: 2, reader: 4, heads: 0, parts: 0, signature: Bytes::new() })
}

/// The views that failed under an honest leader, where member 4 of four cheats.
async fn lost(net: &Net, upto: u64) -> usize {
    let mut lost = 0;
    for height in 10..upto {
        let record = record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap();
        lost += (record.parent + 1..record.view).filter(|view| view % 4 != 3).count();
    }
    lost
}

/// Member 4 joins and reads the dealings. Its post for `round` names, as the readers' parts, the
/// honest dealers' parts for itself, or a root. It gives the root and the nodes that serve the table.
fn naming(round: u16, root: Option<Digest>) -> (Digest, usize) {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::long(), 4, 4).await;
        let (mut sender, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        net.reach(&[0, 1, 2], 9).await;
        let (setup, me) = session(&net, 3);
        let join = Member::at(&setup, &me, 4, &[1; 32]).unwrap().round(&setup, &me, &[]).unwrap();
        sender.send(Recipients::All, posted(&setup, &me, 1, &join), false);
        let (mut asker, served) = (sender.clone(), Arc::new(Mutex::new(BTreeSet::new())));
        let (ids, seen) = (net.ids.clone(), served.clone());
        net.context.child("cheater").spawn(move |_| async move {
            let mut pieces = BTreeMap::from([(digest(&join), Bytes::from(join))]);
            let (mut deals, mut heads, mut claim) = (BTreeMap::new(), BTreeMap::new(), None);
            while let Ok((from, bytes)) = receiver.recv().await {
                for entry in claim.iter().flatten() {
                    sender.send(Recipients::One(from.clone()), Bytes::clone(entry), false);
                }
                match Message::decode_cfg(bytes, &()) {
                    Ok(Message::Want(name @ (HEAD, wanted), 0, ..)) if pieces.contains_key(&wanted) => {
                        let chunk =
                            Message::Chunk(name, pieces[&wanted].len() as u32, 0, pieces[&wanted].clone());
                        sender.send(Recipients::One(from), chunk.encode(), false);
                    }
                    Ok(Message::Entry(Entry::Post { sender: j, post, .. }))
                        if post.step == Step::Deal as u8 =>
                    {
                        deals.insert(post.digest, j);
                        let maker = Recipients::One(ids[usize::from(j) - 1].clone());
                        sender.send(maker, Message::Want((HEAD, post.digest), 0, 4, 4).encode(), false);
                    }
                    Ok(Message::Chunk((kind, _), ..)) if kind == TABLE | SHARD => {
                        seen.lock().unwrap().insert(from);
                    }
                    Ok(Message::Chunk((_, name), _, _, data)) if deals.contains_key(&name) => {
                        if heads.insert(deals[&name], data).is_none() && heads.len() == 3 {
                            let part =
                                |j: u16| root.unwrap_or(heads[&j][6 + 144..6 + 192].try_into().unwrap());
                            let head = [&[round as u8, 4][..], &[2, 3, 1, 1].map(part).concat()].concat();
                            let head = [&(head.len() as u32).to_le_bytes()[..], &head, &[0; 4]].concat();
                            let post = posted(&setup, &me, round, &head);
                            sender.send(Recipients::All, post.clone(), false);
                            pieces.insert(digest(&head), head.into());
                            claim = Some([post, lacks(&setup, &me)]);
                        }
                    }
                    _ => {}
                }
            }
        });
        net.reach(&[0, 1, 2], 277).await;
        assert_eq!((net.dealers(0, 1), lost(&net, 277).await), (Some(vec![1, 2, 3]), 0));
        let root = net.form(0).table(1).unwrap().table.root();
        asker.send(Recipients::All, Message::Want((TABLE | SHARD, root), 0, 4, 4).encode(), false);
        net.context.sleep(Duration::from_millis(60)).await;
        let count = served.lock().unwrap().len();
        (root, count)
    })
}

#[test]
fn a_post_that_names_the_data_of_others_bars_nothing() {
    for round in [2, 3] {
        let (root, _) = naming(round, None);
        assert_eq!(naming(round, Some(root)), (root, 3));
    }
}

async fn link<const H: usize>(net: &Testnet<H>, a: usize, b: usize, ms: u64) {
    let (a, b, latency, jitter) =
        (&net.ids[a], &net.ids[b], Duration::from_millis(ms), Duration::from_millis(1));
    net.oracle.remove_link(a.clone(), b.clone()).await.unwrap();
    let link = Link { latency, jitter, success_rate: probability!(1.0) };
    net.oracle.add_link(a.clone(), b.clone(), link).await.unwrap();
}

async fn links(net: &Net, ms: u64) {
    for (a, b) in (0..3).flat_map(|a| (0..3).map(move |b| (a, b))).filter(|(a, b)| a != b) {
        link(net, a, b, ms).await;
    }
}

/// Member 4 sits near member 1. It reads that member's slices first, and gives member 2 a post that
/// names member 1's part for member 2 as its own.
#[test]
fn a_reader_asks_each_maker_that_names_its_part() {
    for near in [5, 10] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Net::new(context, Shape::long(), 4, 4).await;
            link(&net, 0, 3, near).await;
            link(&net, 3, 0, near).await;
            let (mut sender, mut receiver) = net.channel(3).await;
            net.start(0..3).await;
            net.reach(&[0, 1, 2], 9).await;
            let (setup, me) = session(&net, 3);
            let join = Member::at(&setup, &me, 4, &[1; 32]).unwrap().round(&setup, &me, &[]).unwrap();
            sender.send(Recipients::All, posted(&setup, &me, 1, &join), false);
            let (ids, clock) = (net.ids.clone(), net.context.child("clock"));
            net.context.child("cheater").spawn(move |_| async move {
                let (mut wanted, step) = (None, Step::Spread as u8);
                let chunk = |head: &[u8]| {
                    Message::Chunk((HEAD, digest(head)), head.len() as u32, 0, head.to_vec().into()).encode()
                };
                while let Ok((from, bytes)) = receiver.recv().await {
                    match Message::decode_cfg(bytes, &()) {
                        Ok(Message::Want(name, 0, ..)) if name == (HEAD, digest(&join)) => {
                            sender.send(Recipients::One(from), chunk(&join), false);
                        }
                        Ok(Message::Entry(Entry::Post { sender: 1, round, post, .. }))
                            if post.step == step =>
                        {
                            wanted = Some((post.digest, round));
                            sender.send(
                                Recipients::One(from),
                                Message::Want((HEAD, post.digest), 0, 4, 4).encode(),
                                false,
                            );
                        }
                        Ok(Message::Chunk((_, name), _, 0, data))
                            if wanted.is_some_and(|(w, _)| w == name) =>
                        {
                            let head = [&[step, 4][..], &data[6 + 48..6 + 96].repeat(4)].concat();
                            let head = [&(head.len() as u32).to_le_bytes()[..], &head, &[0; 4]].concat();
                            let to = || Recipients::One(ids[1].clone());
                            sender.send(to(), posted(&setup, &me, wanted.unwrap().1, &head), false);
                            for _ in 0..3 {
                                clock.sleep(Duration::from_millis(2)).await;
                                sender.send(to(), chunk(&head), false);
                            }
                        }
                        _ => {}
                    }
                }
            });
            net.reach(&[0, 1, 2], 282).await;
            assert_eq!(net.dealers(0, 1), Some(vec![1, 2, 3]));
        });
    }
}

/// Links are slow for a minute in the round of dealings, and member 4 claims all parts during it.
#[test]
fn dealers_show_their_parts_after_a_slow_spell() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::long(), 4, 4).await;
        let (mut sender, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        net.reach(&[0, 1, 2], 9).await;
        let (setup, me) = session(&net, 3);
        let join = Member::at(&setup, &me, 4, &[1; 32]).unwrap().round(&setup, &me, &[]).unwrap();
        sender.send(Recipients::All, posted(&setup, &me, 1, &join), false);
        let mut server = sender.clone();
        net.context.child("server").spawn(move |_| async move {
            while let Ok((from, bytes)) = receiver.recv().await {
                if let Ok(Message::Want(name, 0, ..)) = Message::decode_cfg(bytes, &())
                    && name == (HEAD, digest(&join))
                {
                    let chunk = Message::Chunk(name, join.len() as u32, 0, join.clone().into());
                    server.send(Recipients::One(from), chunk.encode(), false);
                }
            }
        });
        let (mut joins, mut height) = (0, 9);
        while joins < 4 {
            height += 1;
            net.reach(&[0], height).await;
            joins +=
                record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries.len();
        }
        net.reach(&[0, 1, 2], height + 12).await;
        links(&net, 600).await;
        net.context.sleep(Duration::from_secs(3)).await;
        sender.send(Recipients::All, lacks(&setup, &me), false);
        net.context.sleep(Duration::from_secs(60)).await;
        links(&net, 20).await;
        net.reach(&[0, 1, 2], 282).await;
        assert_eq!(net.dealers(0, 1), Some(vec![1, 2, 3]));
    });
}

/// Member 7 wakes late. Member 1 gives it the root of the keys, a fragment of another table and a
/// spoiled fragment of keys.
#[test]
fn a_node_that_lacks_the_table_survives_false_keys() {
    deterministic::Runner::default().start(|context| async move {
        let shape =
            Shape { plan: Plan { views: 200, ..Shape::keyed().plan }, hears_blocked: true, ..Shape::keyed() };
        let mut net = Testnet::<3>::new(context, shape, 7, 7).await;
        let (mut sender, mut receiver) = net.channel(0).await;
        net.start(1..6).await;
        let (mut roots, mut height) = (Vec::new(), 9);
        while roots.len() < 2 {
            height += 1;
            assert!(height < 409);
            net.reach(&[1], height).await;
            let entries = record(net.node(1).block(height).await.unwrap().inner().payload()).unwrap().entries;
            roots.extend(entries.into_iter().filter(|entry| matches!(entry, Entry::Root { .. })));
        }
        let other = fragment(session(&net, 0).0.n, 1, b"other data");
        let victim = net.ids[6].clone();
        net.context.child("cheater").spawn(move |_| async move {
            while let Ok((from, bytes)) = receiver.recv().await {
                let mut send = |message: Message| {
                    sender.send(Recipients::One(victim.clone()), message.encode(), false);
                };

                match Message::decode_cfg(bytes, &()) {
                    Ok(Message::Want(name, ..)) if from == victim && name.0 == TABLE | SHARD => {
                        send(Message::Entry(roots[1].clone()));
                        send(Message::Chunk(name, other.len() as u32, 0, other.clone()));
                    }
                    Ok(Message::Want(name, ..)) if from == victim && name.0 == KEYS | SHARD => {
                        send(Message::Chunk(name, other.len() as u32 - 1, 0, other.slice(1..)))
                    }
                    _ => {}
                }
            }
        });
        net.start([6]).await;
        net.reach(&[6], height + 10).await;
        select! {
            _ = async {
                while net.form(6).key(round(40)).is_none() {
                    net.context.sleep(Duration::from_millis(50)).await;
                }
            } => {},
            _ = net.context.sleep(Duration::from_secs(5)) => unreachable!(),
        }
        assert_eq!(net.oracle.blocked().await.unwrap(), [(net.ids[6].clone(), net.ids[0].clone())]);
    });
}

fn round(view: u64) -> commonware_consensus::types::Round {
    use commonware_consensus::types::{Epoch, Round, View};
    Round::new(Epoch::new(1), View::new(view))
}

/// A member of the next committee builds the root's proof from the signatures that it hears, and sends
/// the root first under a false cover. All voters leave, so only they can name the table.
#[test]
fn a_root_under_a_false_cover_is_dropped() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<4>::new(context, Shape { length: L + 20, ..Shape::small() }, 8, 4).await;
        net.start(0..8).await;
        net.reach(&[0, 4, 5, 6, 7], 1).await;
        net.change(&[4, 5, 6, 7], &[4, 5, 6, 7], &[0, 1, 2]).await;
        net.reach(&[0], 24).await;
        net.stop(7).await;
        let (mut sender, mut receiver) = net.channel(7).await;
        for peer in 0..7 {
            link(&net, peer, 7, 2).await;
            link(&net, 7, peer, 2).await;
        }
        let ids = net.ids.clone();
        net.context.child("cheater").spawn(move |_| async move {
            let mut shows = BTreeMap::new();
            while let Ok((from, bytes)) = receiver.recv().await {
                let Ok(Message::Vouch(show)) = Message::decode_cfg(bytes, &()) else { continue };
                shows.insert(ids.iter().position(|id| *id == from).unwrap() as u8 - 3, show.clone());
                let proof =
                    shows.iter().take(3).flat_map(|(j, s)| [&[*j][..], &s[s.len() - 3309..]].concat());
                let (root, proof) = (show[6..54].try_into().unwrap(), proof.collect());
                let entry = Entry::Root { root, cover: vec![0; 99].into(), proof };
                if shows.len() == 3 {
                    sender.send(Recipients::Some(ids[..4].to_vec()), Message::Entry(entry).encode(), false);
                }
            }
        });
        net.reach(&[4, 5, 6], L + 25).await;
        assert_eq!(net.dealers(4, 1), Some(vec![1, 2, 3]));
    });
}

/// Member 4 plants a head three rounds ahead under a post that it does not fit, names it again when
/// it fits, and serves it no more.
#[test]
fn a_planted_head_is_kept_once_it_counts() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::long(), 4, 4).await;
        let (mut sender, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        net.reach(&[0, 1, 2], 9).await;
        let (setup, me) = session(&net, 3);
        let join = Member::at(&setup, &me, 4, &[1; 32]).unwrap().round(&setup, &me, &[]).unwrap();
        sender.send(Recipients::All, posted(&setup, &me, 1, &join), false);
        let named = Arc::new(Mutex::new(false));
        let done = named.clone();
        net.context.child("cheater").spawn(move |_| async move {
            let planted = vec![2, 0, 0, 0, Step::Spread as u8, 0, 0, 0, 0, 0];
            while let Ok((from, bytes)) = receiver.recv().await {
                match Message::decode_cfg(bytes, &()) {
                    Ok(Message::Want(name, ..)) if !*done.lock().unwrap() => {
                        for head in [&join, &planted].into_iter().filter(|head| digest(head) == name.1) {
                            let chunk = Message::Chunk(name, head.len() as u32, 0, head.clone().into());
                            sender.send(Recipients::One(from.clone()), chunk.encode(), false);
                        }
                    }
                    Ok(Message::Entry(Entry::Post { round: round @ (3 | 6), .. })) => {
                        let step = if round == 3 { 3 } else { planted[4] };
                        let post = Post { step, size: planted.len() as u32, digest: digest(&planted) };
                        let entry = Entry::Post { round, sender: 4, post, signature: Bytes::new() };
                        sender.send(Recipients::All, signed(&setup, &me, entry), false);
                        *done.lock().unwrap() = round == 6;
                    }
                    _ => {}
                }
            }
        });
        net.reach(&[0, 1, 2], 282).await;
        assert!(*named.lock().unwrap());
        assert_eq!(net.dealers(0, 1), Some(vec![1, 2, 3]));
    });
}
