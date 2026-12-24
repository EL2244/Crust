//! Corrupt members that replay and alter messages, and that sign entries of their own making.

mod testnet;

use bytes::Bytes;
use chain_prepared::{
    board::{Entry, Post},
    service::{identity, record, setup},
    streams::{HEAD, Message, SHARD},
};
use commonware_codec::{Decode, Encode};
use commonware_consensus::types::{Epoch, Round, View};
use commonware_cryptography::Digestible;
use commonware_macros::select;
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Clock as _, Runner as _, Spawner as _, Supervisor as _, deterministic::Runner};
use harness::seed::fixed;
use std::{collections::BTreeMap, time::Duration};
use testnet::*;
use varve::{Identity, Member, Setup, hash, log, wire::Digest};

/// One change of a message, chosen by `n`.
fn alter(message: &[u8], n: u64) -> Vec<u8> {
    let coins = fixed::<16>("chain-prepared/alter", n);
    let pick = |bound: usize| u32::from_be_bytes(coins[..4].try_into().unwrap()) as usize % bound;
    let mut out = message.to_vec();
    // Tags, rounds, parties and lengths lie near the start.
    let place = pick(if coins[8] < 160 { out.len().min(64) } else { out.len() });
    match coins[9] % 6 {
        0 => {}
        1 => out[place] ^= 1 << (coins[10] % 8),
        2 => out[place] = coins[10] % 6,
        3 => out.truncate(place),
        4 => out.extend_from_slice(&coins[..4]),
        _ => out[place..].iter_mut().take(8).for_each(|byte| *byte = 0xff),
    }
    out
}

#[test]
fn replayed_and_altered_messages_stop_no_session() {
    Runner::seeded(1).start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape { hears_blocked: true, ..Shape::long() }, 4, 4).await;
        let (mut sender, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        let signature = Bytes::from(vec![0; 3309]);
        let show =
            |sender| Entry::Show { round: 2, sender, size: 9, digest: [0; 48], signature: signature.clone() };
        let mut heard: Vec<_> = [4, 0, 200].map(|j| Message::Entry(show(j)).encode().to_vec()).into();
        heard.push(Message::Chunk((HEAD, [1; 48]), 9, 0, vec![1; 9].into()).encode().to_vec());
        let (mut kinds, mut n) = ([0; 5], 0);
        while net.status(0).await.tip.height < 2 * net.shape.length + 5 {
            loop {
                select! {
                    message = receiver.recv() => heard.push(message.unwrap().1.as_ref().to_vec()),
                    _ = net.context.sleep(Duration::from_millis(20)) => break,
                }
            }
            let newest = heard.last().unwrap().clone();
            if let Ok(Message::Entry(Entry::Post { post, .. })) =
                Message::decode_cfg(bytes::Bytes::from(newest), &())
            {
                heard.push(Message::Want((HEAD | SHARD, post.digest), 0, 4, 4).encode().to_vec());
            }
            for _ in 0..6 {
                n += 1;
                let at = u64::from_be_bytes(fixed("chain-prepared/pick", n)) as usize;
                let at =
                    if n % 2 == 0 { at % heard.len() } else { heard.len() - 1 - at % heard.len().min(8) };
                kinds[usize::from(heard[at][0])] += 1;
                sender.send(Recipients::All, alter(&heard[at], n), false);
            }
        }
        assert!(kinds.iter().all(|count| *count > 0), "{kinds:?}");
        assert_eq!(net.dealers(0, 2), Some(vec![1, 2, 3]));
        assert!(net.seeds(0, 1).await >= 100);
        let blocked = net.oracle.blocked().await.unwrap();
        assert!(!blocked.is_empty() && blocked.iter().all(|(_, peer)| *peer == net.ids[3]));
    });
}

/// Member j joins truly, reads all heads, and then signs posts for the running and the next round:
/// any step, true and false sizes, another post for each peer, served or withheld, with parts named
/// after honest heads and parts. Its receipts name any heads and no part, and it serves false data.
async fn craft<const H: usize>(net: &Testnet<H>, i: usize, seed: u64) {
    let setup = setup(net.shape.plan, &net.genesis.digest().0, 1, net.genesis.extras()).unwrap();
    let (me, j, n) = (identity(&genesis_service(i)).0, i as u16 + 1, setup.n);
    let ((mut sender, mut receiver), ids) = (net.channel(i).await, net.ids.clone());
    let digest = |head: &[u8]| -> Digest { hash::bytes(hash::start(b"simplex-prepared/head", head)) };
    net.context.child("crafty").with_attribute("member", i).spawn(move |_| async move {
        let sign = |entry: Entry| Message::Entry(entry.sign(&setup, &me, &[0; 32]).unwrap()).encode();
        let join = Member::at(&setup, &me, j, &[1; 32]).unwrap().round(&setup, &me, &[]).unwrap();
        let mut served = BTreeMap::from([(digest(&join), Bytes::from(join.clone()))]);
        let (mut names, mut count) = (vec![log::part_digest(&[])], seed << 32);
        while let Ok((from, bytes)) = receiver.recv().await {
            count += 1;
            let coins = fixed::<32>("chain-prepared/craft", count);
            let pick =
                |at: usize, bound: usize| usize::from(u16::from_be_bytes([coins[at], coins[at + 1]])) % bound;
            match Message::decode_cfg(bytes, &()) {
                Ok(Message::Want(name, 0, ..)) => {
                    let data = served.get(&name.1).cloned().or((coins[0] < 8).then(|| vec![0; 9].into()));
                    if let Some(data) = data {
                        let chunk = Message::Chunk(name, data.len() as u32, 0, data);
                        sender.send(Recipients::One(from), chunk.encode(), false);
                    }
                }
                Ok(Message::Chunk((_, name), _, 0, head)) => {
                    names.push(name);
                    names.extend(head[6..].as_chunks::<48>().0.iter().take(head[5].into()));
                }
                Ok(Message::Entry(Entry::Post { round, post, .. })) => {
                    sender.send(
                        Recipients::One(from),
                        Message::Want((HEAD, post.digest), 0, 4, 4).encode(),
                        false,
                    );
                    if round == 1 {
                        let post = Post { step: 1, size: join.len() as u32, digest: digest(&join) };
                        let entry = Entry::Post { round, sender: j, post, signature: Bytes::new() };
                        sender.send(Recipients::All, sign(entry), false);
                    }
                    let (set, signature) = (u128::from(coins[30]) % (1 << n), Bytes::new);
                    let size = pick(26, 9000) as u32;
                    for entry in [
                        Entry::Heads { round, reader: j, heads: set, parts: 0, signature: signature() },
                        Entry::Show { round, sender: j, size, digest: post.digest, signature: signature() },
                        Entry::Bundles { round, reader: j, bundles: set, signature: signature() },
                    ] {
                        sender.send(Recipients::All, sign(entry), false);
                    }
                    let round = (round + pick(2, 2) as u16).max(2);
                    let step = if coins[4] < 128 { round as u8 + coins[5] % 3 } else { coins[5] % 30 };
                    let newest = names.len() - 1 - pick(6, names.len().min(3 * n));
                    let named = (0..n)
                        .flat_map(|k| names[if coins[8] < 128 { newest } else { pick(10 + k, names.len()) }]);
                    let named: Vec<u8> = if coins[9] < 64 { Vec::new() } else { named.collect() };
                    let head = [&[step, (named.len() / 48) as u8][..], &named, &coins].concat();
                    let head = [&(head.len() as u32).to_le_bytes()[..], &head, &[0; 4]].concat();
                    let mut post = Post { step, size: head.len() as u32, digest: digest(&head) };
                    match coins[28] % 8 {
                        0 => post.size -= 1,
                        1 => post.digest = names[newest],
                        2 | 3 => {}
                        _ => drop(served.insert(post.digest, head.into())),
                    }
                    let to = ids.iter().enumerate().filter(|(k, _)| coins[29] >> (k % 8) & 1 == 1);
                    let entry = sign(Entry::Post { round, sender: j, post, signature: Bytes::new() });
                    sender.send(Recipients::Some(to.map(|(_, id)| id.clone()).collect()), entry, false);
                }
                _ => {}
            }
        }
    });
}

fn crafted<const H: usize>(n: usize, seed: u64, shape: Shape) {
    Runner::seeded(seed).start(|context| async move {
        let shape = Shape { hears_blocked: true, ..shape };
        let (mut net, honest) = (Testnet::<H>::new(context, shape, n, n).await, n - H + 1);
        for i in honest..n {
            craft(&net, i, seed).await;
        }
        net.start(0..honest).await;
        net.reach(&[0], shape.length + 5).await;
        assert_eq!(net.dealers(0, 1), Some((1..=honest as u16).collect()), "seed {seed}");
        let key = net.form(0).key(Round::new(Epoch::new(1), View::new(40)));
        assert_eq!(key.is_some(), shape.plan.count > 0);
        let blocked = net.oracle.blocked().await.unwrap();
        assert!(blocked.iter().all(|(_, peer)| net.ids[honest..].contains(peer)));
    });
}

#[test]
fn crafted_entries_of_one_member_of_four_stop_no_session() {
    (0..4).for_each(|seed| crafted::<2>(4, seed, Shape::long()));
}

#[test]
fn crafted_entries_of_two_members_of_seven_stop_no_session() {
    (0..2).for_each(|seed| crafted::<3>(7, seed, Shape::long()));
}

#[test]
fn crafted_entries_stop_no_batch_of_keys() {
    crafted::<2>(4, 0, Shape { length: 850, quiet: 840, ..Shape::keyed() });
}

fn framed(step: u8, named: usize, mark: u8) -> (Digest, Bytes) {
    let head = [&[step, named as u8][..], &vec![7; 48 * named], &[mark]].concat();
    let signed = [&(head.len() as u32).to_le_bytes()[..], &head, &[0; 4]].concat();
    (hash::bytes(hash::start(b"simplex-prepared/head", &signed)), signed.into())
}

fn posted(setup: &Setup, me: &Identity, sender: u16, round: u16, (digest, head): &(Digest, Bytes)) -> Entry {
    let post = Post { step: head[4], size: head.len() as u32, digest: *digest };
    Entry::Post { round, sender, post, signature: Bytes::new() }.sign(setup, me, &[0; 32]).unwrap()
}

/// Two members of seven give one group a post for the next round and withhold its head, and give
/// the other group a rival once the round is open. The early post may have a step that never fits.
#[test]
fn an_early_rival_halts_no_chain() {
    for early in [2, 9, 17] {
        Runner::seeded(1).start(|context| async move {
            let mut net = Testnet::<3>::new(context, Shape::small(), 7, 7).await;
            let channels = [net.channel(5).await, net.channel(6).await];
            net.start(0..5).await;
            net.reach(&[0, 1, 2, 3, 4], 9).await;
            for (i, (mut sender, mut receiver)) in (5..).zip(channels) {
                let setup = setup(net.shape.plan, &net.genesis.digest().0, 1, net.genesis.extras()).unwrap();
                let (me, j) = (identity(&genesis_service(i)).0, i as u16 + 1);
                let entry = |round, head: &_| Message::Entry(posted(&setup, &me, j, round, head)).encode();
                let (x, y) = (net.ids[..2].to_vec(), net.ids[2..5].to_vec());
                let (first, second) = if i == 5 { (x, y) } else { (y, x) };
                let (join, late) = (framed(1, 0, j as u8), framed(2, 0, j as u8));
                sender.send(Recipients::All, entry(1, &join), false);
                let (early, rival) = (entry(2, &framed(early, 0, 99)), entry(2, &late));
                net.context.child("rival").with_attribute("member", j).spawn(move |_| async move {
                    while let Ok((from, bytes)) = receiver.recv().await {
                        match Message::decode_cfg(bytes, &()) {
                            Ok(Message::Want(name, ..)) => {
                                for (_, data) in [&join, &late].into_iter().filter(|(d, _)| *d == name.1) {
                                    let chunk = Message::Chunk(name, data.len() as u32, 0, data.clone());
                                    sender.send(Recipients::One(from.clone()), chunk.encode(), false);
                                }
                            }
                            Ok(Message::Entry(Entry::Heads { round: 1, .. })) => {
                                sender.send(Recipients::Some(first.clone()), early.clone(), false);
                            }
                            Ok(Message::Entry(Entry::Post { round: 2, .. })) => {
                                sender.send(Recipients::Some(second.clone()), rival.clone(), false);
                            }
                            _ => {}
                        }
                    }
                });
            }
            net.reach(&[0, 1, 2, 3, 4], 60).await;
            for height in 10..60 {
                let record = record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap();
                assert!((record.parent + 1..record.view).all(|view| view % 7 >= 5), "{early} {height}");
            }
        });
    }
}
