//! What a voter tests in a block, and what a node serves. The test acts as member 4, and the chain
//! stands still while node 0 is asked.

use crate::testnet::*;
use bytes::Bytes;
use chain_core::vote;
use chain_epochs::{
    Block, Form,
    form::{Blocks, Fits},
    rules::{Item, State, Term},
};
use chain_prepared::{
    Config,
    board::{Entry, Parties, Post, Record, Session, Stage},
    mocks::{self, Act, Cheat},
    posts::cover,
    service::{identity, record, setup},
    streams::{BLOCK, BUNDLE, CHUNK, HEAD, Message, Name, PART, SHARD, TABLE},
};
use chain_scheme::{Backend, Digest48, RustCrypto, Signature, VoteKey};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    simplex::types::Context,
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Digested, Digestible};
use commonware_macros::select;
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Clock, Runner, Spawner, Storage, Supervisor, deterministic};
use futures::{
    FutureExt,
    future::{BoxFuture, ready},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::SeqCst},
    },
    time::Duration,
};
use varve::{Identity, Member, Plan, Setup, Step, hash, log, wire::Digest};

type Net = Testnet<2>;

/// Three of four members run up to a height, and then two of them stop.
fn halted<F: Future<Output = ()>>(height: u64, test: impl FnOnce(Net) -> F) {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::small(), 4, 4).await;
        net.start(0..3).await;
        net.reach(&[0], height).await;
        net.stop(1).await;
        net.stop(2).await;
        net.context.sleep(Duration::from_secs(1)).await;
        test(net).await;
    });
}

fn session(net: &Net) -> (Setup, Vec<Identity>) {
    let setup = setup(net.shape.plan, &net.genesis.digest().0, 1, net.genesis.extras()).unwrap();
    (setup, (0..4).map(|i| identity(&genesis_service(i)).0).collect())
}

/// Member 4 serves these pieces to all who ask.
async fn serve(net: &Net, pieces: Vec<(Digest, Bytes)>) {
    let (mut sender, mut receiver) = net.channel(3).await;
    net.context.child("server").spawn(move |_| async move {
        while let Ok((from, bytes)) = receiver.recv().await {
            let Ok(Message::Want(wanted, at, ..)) = Message::decode_cfg(bytes, &()) else { continue };
            for (_, data) in pieces.iter().filter(|(digest, _)| *digest == wanted.1) {
                for from_here in (at as usize..data.len()).step_by(CHUNK) {
                    let chunk = data.slice(from_here..data.len().min(from_here + CHUNK));
                    let message = Message::Chunk(wanted, data.len() as u32, from_here as u32, chunk);
                    sender.send(Recipients::One(from.clone()), message.encode(), false);
                }
            }
        }
    });
}

/// Node 0's verdict on a block of member 4 on its newest final block, if one comes. The views of the
/// record count from the view of that block.
async fn verdict(net: &Net, mut record: Record, items: Vec<Item<Id>>) -> Option<bool> {
    let tip = net.node(0).finalized().await.unwrap();
    (record.view, record.parent) = (tip.view + 1 + record.view, tip.view - record.parent);
    let (height, parent) = (tip.header.height + 1, tip.header.digest());
    let block =
        Block::new(&net.params, height, parent, tip.header.domain, items, None, record.to_bytes().into())
            .unwrap();
    let members = net.genesis.named().unwrap().clone();
    let term = Term::opened(&net.params, net.genesis.header(), members).unwrap().with(net.genesis.extras());
    let digested = Digested::precomputed(block.clone(), block.digest());
    if !Form::<Id, RustCrypto>::step(net.form(0), &digested, &State::fresh(term)) {
        return Some(false);
    }
    let context = Context {
        round: Round::new(Epoch::new(height / net.shape.length), View::new(tip.view + 1)),
        leader: net.ids[3].clone(),
        parent: (View::new(tip.view), Digest48(parent)),
    };
    select! {
        verdict = Form::<Id, RustCrypto>::holds(net.form(0), &context, &block) => Some(verdict),
        _ = net.context.sleep(Duration::from_secs(10)) => None,
    }
}

fn with(entry: Entry) -> Record {
    Record { entries: vec![entry], ..Record::default() }
}

fn head_digest(signed: &[u8]) -> Digest {
    hash::bytes(hash::start(b"simplex-prepared/head", signed))
}

fn join(setup: &Setup, me: &Identity, fresh: u8) -> Vec<u8> {
    Member::at(setup, me, 4, &[fresh; 32]).unwrap().round(setup, me, &[]).unwrap()
}

/// Member 4's entry for a join, with a size that is too large by `more`.
fn posted(setup: &Setup, me: &Identity, signed: &[u8], more: i32) -> Entry {
    let post = Post { step: 1, size: (signed.len() as i32 + more) as u32, digest: head_digest(signed) };
    Entry::Post { round: 1, sender: 4, post, signature: Bytes::new() }.sign(setup, me, &[0; 32]).unwrap()
}

/// No vote waits for data, and entries are tested by the chain alone.
#[test]
fn a_voter_needs_no_data() {
    halted(11, |net| async move {
        let (setup, identities) = session(&net);
        let (head, (_, mut receiver)) = (join(&setup, &identities[3], 1), net.channel(3).await);
        assert_eq!(
            verdict(&net, with(posted(&setup, &identities[3], &head, 0)), Vec::new()).await,
            Some(true)
        );
        assert_eq!(
            verdict(&net, with(posted(&setup, &identities[2], &head, 0)), Vec::new()).await,
            Some(false)
        );
        let done = mocks::session(&setup, &identities, &[], 1);
        let (root, cover): (_, Bytes) = (done.table.root(), cover(&setup, &done.table).into());
        for (cut, passes) in [(0, true), (3310, false)] {
            let proof = done.proof[cut..].to_vec().into();
            let entry = Entry::Root { root, cover: cover.clone(), proof };
            assert_eq!(verdict(&net, with(entry), Vec::new()).await, Some(passes));
        }
        // Nothing is sought for a block that is not final.
        net.context.sleep(Duration::from_secs(1)).await;
        while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
            assert!(!matches!(Message::decode_cfg(bytes, &()), Ok(Message::Want(..))));
        }
    });
}

/// Member 4 sends entries for the places of the others ahead of them, under its own signature.
#[test]
fn no_peer_takes_the_place_of_another() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::small(), 4, 4).await;
        let (mut sender, _) = net.channel(3).await;
        net.start(0..3).await;
        let (setup, identities) = session(&net);
        for height in 9..L {
            net.reach(&[0], height).await;
            for (round, j) in (1..10).flat_map(|round| (1..4).map(move |j| (round, j))) {
                let (post, signature) = (Post { step: round as u8, size: 9, digest: [0; 48] }, Bytes::new);
                for entry in [
                    Entry::Post { round, sender: j, post, signature: signature() },
                    Entry::Heads { round, reader: j, heads: 0, parts: 0, signature: signature() },
                ] {
                    let entry = entry.sign(&setup, &identities[3], &[0; 32]).unwrap();
                    sender.send(Recipients::All, Message::Entry(entry).encode(), false);
                }
            }
        }
        net.reach(&[0], L + 2).await;
        assert_eq!(net.dealers(0, 1), Some(vec![1, 2, 3]));
    });
}

/// A member names a head in its receipt only if it holds bytes that fit the final post.
#[test]
fn a_receipt_names_only_what_is_held() {
    for case in ["served", "withheld", "another size", "other bytes"] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Net::new(context, Shape { hears_blocked: true, ..Shape::small() }, 4, 4).await;
            net.start(0..3).await;
            net.reach(&[0, 1, 2], 10).await;
            let (setup, identities) = session(&net);
            let (first, second) = (join(&setup, &identities[3], 1), join(&setup, &identities[3], 2));
            let served = if case == "other bytes" { &second } else { &first };
            let entry = posted(&setup, &identities[3], &first, i32::from(case == "another size"));
            net.channel(3).await.0.send(Recipients::All, Message::Entry(entry).encode(), false);
            let pieces = vec![(head_digest(&first), served.clone().into())];
            serve(&net, if case == "withheld" { Vec::new() } else { pieces }).await;
            net.reach(&[0], 40).await;
            let mut named = Vec::new();
            for height in 10..40 {
                for entry in
                    record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries
                {
                    if let Entry::Heads { round: 1, heads, .. } = entry {
                        named.push(heads);
                    }
                }
            }
            assert_eq!(named, [if case == "served" { 15 } else { 7 }; 3], "{case}");
            assert_eq!(net.oracle.blocked().await.unwrap().is_empty(), case != "other bytes");
        });
    }
}

/// While a session runs, heights keep the pace.
#[test]
fn voters_keep_the_pace_while_a_session_runs() {
    for (pace, slow) in [(0, false), (150, true)] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Net::new(context, Shape { pace, ..Shape::small() }, 4, 4).await;
            net.start(0..4).await;
            net.reach(&[0], 12).await;
            let start = net.context.current();
            net.reach(&[0], 32).await;
            assert_eq!(net.context.current() >= start + Duration::from_millis(19 * 150), slow);
            net.reach(&[0], 100).await;
            let start = net.context.current();
            net.reach(&[0], 120).await;
            assert!(net.context.current() < start + Duration::from_millis(19 * 150));
        });
    }
}

#[test]
fn a_block_shows_its_views_and_the_seed_of_its_parent() {
    halted(L + 3, |net| async move {
        let view = net.node(0).finalized().await.unwrap().view;
        let seed = net.form(0).seed(Round::new(Epoch::new(1), View::new(view))).unwrap();
        for (view, parent, seeds, passes) in [
            (0, 0, vec![seed], true),
            (0, 0, vec![], false),
            (0, 0, vec![[7; 32]], false),
            (0, 0, vec![seed, seed], false),
            (1, 0, vec![seed], false),
            (0, 1, vec![seed], false),
        ] {
            let record = Record { view, parent, seeds, ..Record::default() };
            assert_eq!(verdict(&net, record, Vec::new()).await, Some(passes));
        }
    });
    halted(5, |net| async move {
        for (seeds, passes) in [(vec![], true), (vec![[7; 32]], false)] {
            assert_eq!(verdict(&net, Record { seeds, ..Record::default() }, Vec::new()).await, Some(passes));
        }
    });
}

/// A thief of the running key cannot put a listing of its own beside the member's next key.
#[test]
fn the_next_key_signs_its_listing() {
    halted(1, |net| async move {
        let members = net.genesis.named().unwrap().clone();
        let term = Term::opened(&net.params, net.genesis.header(), members).unwrap();
        let (domain, state) = (term.domain, State::fresh(term));
        let sign = |seed: &[u8; 32], body: &[u8]| {
            let signed = RustCrypto::sign(&RustCrypto::generate(seed).0, &vote::message(&domain, 0, body));
            Signature::new(signed.to_vec().into()).unwrap()
        };
        let key = VoteKey::new(RustCrypto::generate(&[1; 32]).1);
        let body = |extra: &Bytes| [&vote::post(key.bytes()), &extra[..]].concat();
        let (honest, stolen) = (identity(&[1; 32]).1, identity(&[2; 32]).1);
        let own = sign(&[1; 32], &body(&honest));
        for (extra, own, passes) in
            [(&honest, Some(own.clone()), true), (&stolen, Some(own), false), (&stolen, None, false)]
        {
            let signature = sign(&genesis_seed(0), &body(extra));
            let item = Item::Post { index: 0, key: key.clone(), extra: extra.clone(), signature, own };
            assert_eq!(state.clone().apply(&net.params, &item), passes);
        }
    });
}

/// Member 4 signs a join of its own for each peer, or one head under other sizes. No honest leader
/// loses its view over this.
#[test]
fn a_sender_that_signs_twice_costs_no_view() {
    for (one_head, wait) in (0..8).map(|k| (k % 2 == 0, 23 * k)) {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Net::new(context, Shape::small(), 4, 4).await;
            net.start(0..3).await;
            net.reach(&[0, 1, 2], 9).await;
            net.context.sleep(Duration::from_millis(wait)).await;
            let (setup, identities) = session(&net);
            let heads: Vec<Vec<u8>> =
                (0..3).map(|i| join(&setup, &identities[3], if one_head { 0 } else { i })).collect();
            let (mut sender, _) = net.channel(3).await;
            for (i, head) in heads.iter().enumerate() {
                let entry = posted(&setup, &identities[3], head, if one_head && i == 2 { -1 } else { 0 });
                sender.send(Recipients::One(net.ids[i].clone()), Message::Entry(entry).encode(), false);
            }
            serve(&net, heads.iter().map(|head| (head_digest(head), head.clone().into())).collect()).await;
            net.reach(&[0, 1, 2], 40).await;
            for height in 10..40 {
                let record = record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap();
                assert!((record.parent + 1..record.view).all(|view| view % 4 == 3), "height {height}");
            }
        });
    }
}

#[test]
fn a_listing_with_a_malformed_key_voids_the_block() {
    halted(5, |net| async move {
        let good = identity(&[9; 32]).1;
        let bad = [&good[..1952], &[255; 1568]].concat().into();
        for (extra, passes) in [(good, true), (bad, false)] {
            let key = net.genesis.named().unwrap().values()[0].clone();
            let signature = Signature::new(vec![0; 3309].into()).unwrap();
            let mark = Item::Ready { position: 0, extra: extra.clone(), signature: signature.clone() };
            for item in [mark, Item::Post { index: 3, key, extra, signature, own: None }] {
                assert_eq!(verdict(&net, Record::default(), vec![item]).await, Some(passes));
            }
        }
    });
}

/// What node 0 serves to a peer, if anything.
async fn ask(net: &Net, asker: usize, name: Name) -> Option<Bytes> {
    let (mut sender, mut receiver) = net.channel(asker).await;
    sender.send(Recipients::One(net.ids[0].clone()), Message::Want(name, 0, 4, 4).encode(), false);
    let end = net.context.current() + Duration::from_millis(200);
    loop {
        select! {
            received = receiver.recv() => {
                if let Ok(Message::Chunk(.., bytes)) = Message::decode_cfg(received.unwrap().1, &()) {
                    return Some(bytes);
                }
            },
            _ = net.context.sleep_until(end) => return None,
        }
    }
}

/// Member 4 did not join, and members 2 and 3 have named all heads and parts.
#[test]
fn each_piece_goes_only_to_its_readers() {
    for (height, kept) in [(34, true), (60, false)] {
        halted(height, |net| async move {
            let mut dealings = Vec::new();
            for height in 10..34 {
                for entry in
                    record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries
                {
                    if let Entry::Post { sender, post, .. } = entry
                        && post.step == Step::Deal as u8
                    {
                        dealings.push((sender, post.digest));
                    }
                }
            }
            dealings.sort_unstable();
            let (own, other) = (dealings[0].1, dealings[1].1);
            assert_eq!(ask(&net, 3, (HEAD, own)).await, None);
            assert_eq!(ask(&net, 2, (HEAD, other)).await, None);
            assert_eq!(ask(&net, 2, (HEAD | SHARD, other)).await, None);
            let head = ask(&net, 2, (HEAD, own)).await;
            assert_eq!(head.is_some(), kept);
            let Some(head) = head else { return };
            let part: Digest = head[6 + 48..6 + 96].try_into().unwrap();
            assert_ne!(part, log::part_digest(&[]));
            assert_eq!(ask(&net, 2, (PART, part)).await, None);
            assert_eq!(ask(&net, 1, (PART | SHARD, part)).await, None);
            assert!(ask(&net, 1, (PART, part)).await.is_some());
        });
    }
    halted(L - 5, |net| async move {
        let root = net.form(0).table(1).unwrap().table.root();
        assert_eq!(ask(&net, 3, (TABLE, root)).await, None);
        assert!(ask(&net, 3, (TABLE | SHARD, root)).await.is_some());
    });
}

/// Member 4 names no part in its receipts, so a fragment of its part goes to it, and to no other.
#[test]
fn a_fragment_of_a_part_goes_to_the_reader_owed() {
    struct Claims;
    impl Cheat for Claims {
        fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
            let Entry::Heads { parts, .. } = entry else { return Act::Keeps };
            *parts = 0;
            Act::Changes
        }
    }
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::small(), 4, 4).await;
        net.start(0..3).await;
        net.start_with(3, false, Some(Arc::new(Claims))).await;
        let (mut dealing, mut closed, mut height) = (None, false, 9);
        while !closed {
            height += 1;
            net.reach(&[0], height).await;
            for entry in record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries {
                if let Entry::Post { round, sender: 1, post, .. } = entry {
                    (dealing, closed) = (if round == 2 { Some(post.digest) } else { dealing }, round == 3);
                }
            }
        }
        for i in 1..4 {
            net.stop(i).await;
        }
        let head = ask(&net, 3, (HEAD, dealing.unwrap())).await.unwrap();
        let part: Digest = head[6 + 144..6 + 192].try_into().unwrap();
        assert!(ask(&net, 3, (PART | SHARD, part)).await.is_some());
        assert_eq!(ask(&net, 1, (PART | SHARD, part)).await, None);
    });
}

/// A member seeks the data of an entry only if its signer sent it and the board awaits it.
#[test]
fn only_awaited_entries_from_their_signers_are_taken() {
    let taken = ["valid", "an interval after a false one"];
    let refused = ["relayed", "false signature", "after a false one", "a step out of place", "early show"];
    for case in taken.into_iter().chain(refused) {
        halted(11, |net| async move {
            let (setup, identities) = session(&net);
            let (mut sender, mut receiver) = net.channel(3).await;
            if case == "relayed" {
                sender = net.channel(2).await.0;
            }
            let post = |round, step| {
                let post = Post { step, size: 9, digest: [7; 48] };
                Entry::Post { round, sender: 4, post, signature: Bytes::new() }
            };
            let show =
                Entry::Show { round: 1, sender: 4, size: 1 << 30, digest: [7; 48], signature: Bytes::new() };
            let entries = match case {
                "false signature" => vec![(post(1, 1), 2)],
                "after a false one" | "an interval after a false one" => {
                    vec![(post(1, 1), 2), (post(1, 1), 3)]
                }
                "a step out of place" => vec![(post(1, 2), 3)],
                "early show" => vec![(show, 3)],
                _ => vec![(post(1, 1), 3)],
            };
            for (entry, by) in entries {
                let entry = entry.sign(&setup, &identities[by], &[0; 32]).unwrap();
                sender.send(Recipients::One(net.ids[0].clone()), Message::Entry(entry).encode(), false);
                if case == taken[1] {
                    net.context.sleep(Duration::from_millis(500)).await;
                }
            }
            net.context.sleep(Duration::from_millis(300)).await;
            let mut sought = false;
            while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
                sought |= matches!(Message::decode_cfg(bytes, &()), Ok(Message::Want(..)));
            }
            assert_eq!(sought, taken.contains(&case), "{case}");
        });
    }
}

/// Member 4 names no head, and asks for their fragments beside many names that nobody holds and a
/// repeat that draws nothing.
#[test]
fn a_fragment_wakes_only_those_who_wait_for_it() {
    struct Counts(AtomicUsize);
    impl Cheat for Counts {
        fn asked(&self) {
            self.0.fetch_add(1, SeqCst);
        }
    }
    struct Lacks;
    impl Cheat for Lacks {
        fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
            let Entry::Heads { heads, parts, .. } = entry else { return Act::Keeps };
            (*heads, *parts) = (0, 0);
            Act::Changes
        }
    }
    deterministic::Runner::default().start(|context| async move {
        let (mut net, counts) = (Net::new(context, Shape::small(), 4, 4).await, Arc::new(Counts(0.into())));
        net.start_with(0, false, Some(counts.clone())).await;
        net.start(1..3).await;
        net.start_with(3, false, Some(Arc::new(Lacks))).await;
        let (mut heads, mut own, mut height) = (Vec::new(), [0; 48], 9);
        while heads.len() < 9 {
            height += 1;
            net.reach(&[0], height).await;
            for entry in record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries {
                if let Entry::Post { post, sender, .. } = entry {
                    heads.push(post.digest);
                    own = if sender == 1 { post.digest } else { own };
                }
            }
        }
        for i in 1..4 {
            net.stop(i).await;
        }
        net.context.sleep(Duration::from_secs(1)).await;
        let ((mut sender, mut receiver), before) = (net.channel(3).await, counts.0.load(SeqCst));
        let repeat = Message::Want((HEAD, own), 0, 1, 0);
        sender.send(Recipients::One(net.ids[0].clone()), repeat.encode(), false);
        for digest in (0..100).map(|k| [k; 48]).chain(heads[..8].iter().copied()) {
            let want = Message::Want((HEAD | SHARD, digest), 0, 4, 4);
            sender.send(Recipients::One(net.ids[0].clone()), want.encode(), false);
        }
        net.context.sleep(Duration::from_millis(300)).await;
        let mut served = 0;
        while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
            served += usize::from(matches!(Message::decode_cfg(bytes, &()), Ok(Message::Chunk(..))));
        }
        assert_eq!(served, 8);
        assert!(counts.0.load(SeqCst) - before <= 109 + 16);
    });
}

/// A request that draws nothing waits, and is served once a block has come and the allowance has grown.
#[test]
fn a_request_that_draws_nothing_waits() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape { plan: Plan::plain(3000), ..Shape::small() }, 4, 4).await;
        let (mut sender, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        net.reach(&[0], L - 30).await;
        let name = (TABLE | SHARD, net.form(0).table(1).unwrap().table.root());
        let mut chunks = async |requests: usize, wait: u64| {
            for _ in 0..requests {
                let want = Message::Want(name, 0, 1, 1).encode();
                sender.send(Recipients::One(net.ids[0].clone()), want, false);
                net.context.sleep(Duration::from_millis(1)).await;
            }
            net.context.sleep(Duration::from_millis(wait)).await;
            let mut count = 0;
            while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
                count += usize::from(matches!(Message::decode_cfg(bytes, &()), Ok(Message::Chunk(..))));
            }
            count
        };
        assert_eq!(chunks(1, 200).await, 1);
        let drawn = chunks(90, 45).await;
        assert!((64..70).contains(&drawn), "{drawn}");
        assert_eq!(chunks(0, 500).await, 1);
    });
}

#[test]
fn an_entry_is_repeated_until_it_is_final() {
    halted(9, |net| async move {
        let (_, mut receiver) = net.channel(3).await;
        net.context.sleep(Duration::from_secs(2)).await;
        let mut heard = 0;
        while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
            heard += usize::from(matches!(Message::decode_cfg(bytes, &()), Ok(Message::Entry(_))));
        }
        assert!((4..=6).contains(&heard), "{heard}");
    });
}

#[test]
fn a_member_signs_each_entry_once() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Net::new(context, Shape::long(), 4, 4).await;
        let (_, mut receiver) = net.channel(3).await;
        net.start(0..3).await;
        let mut heard = BTreeMap::<_, BTreeSet<_>>::new();
        for height in 10..60 {
            net.reach(&[0], height).await;
            while let Some(Ok((_, bytes))) = receiver.recv().now_or_never() {
                if let Ok(Message::Entry(entry)) = Message::decode_cfg(bytes, &())
                    && let Some(place) = entry.place()
                {
                    heard.entry(place).or_default().insert(entry.encode().to_vec());
                }
            }
        }
        assert!(heard.keys().any(|(_, stage, _)| *stage == Stage::Heads));
        assert!(heard.values().all(|forms| forms.len() == 1));
    });
}

/// Requests for names that nobody holds are looked at again at each block, if they wait at all.
#[test]
fn only_members_have_requests_wait_and_not_for_long() {
    struct Counts(AtomicUsize);
    impl Cheat for Counts {
        fn asked(&self) {
            self.0.fetch_add(1, SeqCst);
        }
    }
    // The looks in the first 20 blocks after the requests, and in 20 blocks long after them.
    let looks = |asker: usize, names: u16| {
        deterministic::Runner::default().start(move |context| async move {
            let shape = Shape { pace: 100, ..Shape::long() };
            let (mut net, counts) = (Net::new(context, shape, 5, 4).await, Arc::new(Counts(0.into())));
            net.start_with(0, false, Some(counts.clone())).await;
            net.start(1..3).await;
            net.reach(&[0], 12).await;
            let (mut sender, _receiver) = net.channel(asker).await;
            for k in 0..names {
                let mut digest = [0; 48];
                digest[..2].copy_from_slice(&k.to_be_bytes());
                let want = Message::Want((HEAD, digest), 0, 1, 0);
                sender.send(Recipients::One(net.ids[0].clone()), want.encode(), false);
            }
            let mut within = Vec::new();
            for from in [14, 200] {
                net.reach(&[0], from).await;
                let before = counts.0.load(SeqCst);
                net.reach(&[0], from + 20).await;
                within.push(counts.0.load(SeqCst) - before);
            }
            within
        })
    };
    let (outsider, member) = (looks(4, 200), looks(3, 500));
    assert!(outsider[0] < 500, "{outsider:?}");
    assert!((15 * 260..22 * 260).contains(&member[0]) && member[1] < 260, "{member:?}");
}

/// Member 4 owes member 1 a part, and hides its bundle from two members or from none.
#[test]
fn a_receipt_waits_half_a_window_for_a_bundle() {
    struct Hides(Parties);
    impl Cheat for Hides {
        fn hides(&self, kind: u8, step: u8) -> Parties {
            match kind {
                PART if step == Step::Deal as u8 => 1,
                BUNDLE => self.0,
                _ => 0,
            }
        }
    }
    for (hidden, waits) in [(0b11, true), (0, false)] {
        deterministic::Runner::default().start(|context| async move {
            let mut net = Net::new(context, Shape::small(), 4, 4).await;
            net.start(0..3).await;
            net.start_with(3, false, Some(Arc::new(Hides(hidden)))).await;
            net.reach(&[0], 60).await;
            let (mut shown, mut named) = (0, 0);
            for height in 10..60 {
                for entry in
                    record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries
                {
                    match entry {
                        Entry::Show { .. } => shown = height,
                        Entry::Bundles { reader: 1 | 2, .. } => named = height,
                        _ => {}
                    }
                }
            }
            assert!(shown > 0 && (named > shown + 6) == waits, "{shown} {named}");
        });
    }
}

/// A block comes again after a crash. A process on the same stores takes it on the board before it
/// and does not join again. One on empty stores joins, unless the chain lists other keys than its own.
/// A board that outlives the chain's stores bars each session that it has seen, also after a further restart.
/// From life 10 on, the newer file of the board is lost before each start.
#[test]
fn a_session_is_joined_once() {
    halted(L + 16, |net| async move {
        let members = net.genesis.named().unwrap().clone();
        let term =
            Term::opened(&net.params, net.genesis.header(), members).unwrap().with(net.genesis.extras());
        let state = State::fresh(term);
        let (_, mut listener) = net.channel(2).await;
        let mut posts = 10;
        while record(net.node(0).block(posts).await.unwrap().inner().payload()).unwrap().entries.is_empty() {
            posts += 1;
        }
        for (life, partition, from, to, secret, joins) in [
            (0, "a", 0, 9, 3, true),
            (1, "a", 8, posts, 3, false),
            (2, "a", posts - 1, posts, 3, false),
            (3, "b", 0, 9, 3, true),
            (4, "b", 9, L + 9, 3, true),
            (5, "b", 0, 5, 3, false),
            (6, "b", 5, 9, 3, false),
            (7, "b", 9, L + 9, 3, false),
            (8, "c", 0, 9, 2, false),
            (9, "d", 0, 9, 3, true),
            (10, "d", 8, 9, 3, false),
            (11, "d", 8, 9, 3, false),
        ] {
            if life >= 10 {
                let version =
                    |name: &[u8]| net.context.logical_blob("d-board", name).unwrap().get(..8).map(Vec::from);
                let newer: &[u8] = if version(b"left") > version(b"right") { b"left" } else { b"right" };
                net.context.remove("d-board", Some(newer)).await.unwrap();
            }
            let config = Config { partition: partition.into(), ..net.config(3) };
            let context = net.context.child("alone").with_attribute("life", life);
            let blocker = net.oracle.control(net.ids[3].clone());
            let (form, handle) =
                chain_prepared::start::<_, _, 2>(context, config, blocker, net.channel(3).await);
            let held = |_: &VoteKey| Some(Box::new(genesis_service(secret).into()));
            let tip = net.node(0).block(from).await.unwrap();
            Form::<Id, RustCrypto>::resume(&form, tip.inner().header(), &state, &Bytes::new(), &held).await;
            for height in from + 1..=to {
                let block = net.node(0).block(height).await.unwrap();
                assert!(Form::<Id, RustCrypto>::step(&form, &block, &state), "life {life}");
                Form::<Id, RustCrypto>::finalized(&form, &block, &state, &held).await;
            }
            let (mut joined, end) = (false, net.context.current() + Duration::from_secs(1));
            loop {
                select! {
                    received = listener.recv() => {
                        let message = Message::decode_cfg(received.unwrap().1, &());
                        joined |= matches!(message, Ok(Message::Entry(Entry::Post { sender: 4, .. })));
                    },
                    _ = net.context.sleep_until(end) => break,
                }
            }
            assert_eq!(joined, joins, "life {life}");
            handle.abort();
            net.context.sleep(Duration::from_millis(100)).await;
            while listener.recv().now_or_never().is_some() {}
        }
    });
}

/// A vote that waits for its pace comes between a block and the actor's step, and drops no stream.
#[test]
fn a_stream_goes_on_when_its_post_enters_a_block() {
    halted(16, |net| async move {
        let members = net.genesis.named().unwrap().clone();
        let term =
            Term::opened(&net.params, net.genesis.header(), members).unwrap().with(net.genesis.extras());
        let (state, (mut maker, mut listener)) = (State::fresh(term), net.channel(1).await);
        let config = Config { pace: Duration::from_millis(1), ..net.config(3) };
        let (context, blocker) = (net.context.child("alone"), net.oracle.control(net.ids[3].clone()));
        let (form, _) = chain_prepared::start::<_, _, 2>(context, config, blocker, net.channel(3).await);
        let held = |_: &VoteKey| Some(Box::new(genesis_service(3).into()));
        Form::<Id, RustCrypto>::resume(&form, net.genesis.header(), &state, &Bytes::new(), &held).await;
        for height in 1.. {
            let block = net.node(0).block(height).await.unwrap();
            let shown = record(block.inner().payload()).unwrap();
            let post = shown.entries.iter().find(|entry| matches!(entry, Entry::Post { sender: 2, .. }));
            if let Some(post) = post {
                maker.send(Recipients::All, Message::Entry(post.clone()).encode(), false);
                net.context.sleep(Duration::from_millis(30)).await;
            }
            assert!(Form::<Id, RustCrypto>::step(&form, &block, &state));
            let context = Context {
                round: Round::new(Epoch::new(0), View::new(shown.view)),
                leader: net.ids[0].clone(),
                parent: (View::new(shown.parent), Digest48(block.inner().header().parent)),
            };
            let vote = Form::<Id, RustCrypto>::holds(&form, &context, block.inner());
            Form::<Id, RustCrypto>::finalized(&form, &block, &state, &held).await;
            assert!(vote.await);
            if post.is_some() {
                break;
            }
        }
        net.context.sleep(Duration::from_millis(60)).await;
        let mut wants = 0;
        while let Some(Ok((from, bytes))) = listener.recv().now_or_never() {
            let want = matches!(Message::decode_cfg(bytes, &()), Ok(Message::Want(..)));
            wants += usize::from(want && from == net.ids[3]);
        }
        assert_eq!(wants, 1);
    });
}

/// A node seeks a block on f' + 1 announcements of voters, one for each view.
#[test]
fn a_block_is_sought_on_announcements_of_two_voters() {
    for (case, sought) in [
        ("two voters", true),
        ("one voter", false),
        ("a second block in a view", false),
        ("two views", false),
        ("an older view", false),
        ("two heights", false),
        ("a final height", false),
        ("the next epoch", false),
        ("too long", false),
        ("held", false),
    ] {
        halted(11, |net| async move {
            let tip = net.node(0).finalized().await.unwrap().header;
            let ((mut one, mut heard), (mut two, _)) = (net.channel(3).await, net.channel(2).await);
            let (mut height, mut digest, mut size) = (tip.height + 1, [7; 48], 900);
            match case {
                "a final height" => height -= 1,
                "the next epoch" => height = L,
                "too long" => size = 1 << 30,
                "held" => digest = tip.digest(),
                _ => {}
            }
            let have =
                |view: u64, digest| Message::Have(height + view / 100, view % 100, digest, size).encode();
            if case == "a second block in a view" || case == "an older view" {
                two.send(Recipients::All, have(50 + u64::from(case == "an older view"), [8; 48]), false);
            }
            one.send(Recipients::All, have(50, digest), false);
            if case != "one voter" {
                two.send(
                    Recipients::All,
                    have(
                        50 + u64::from(case == "two views") + 100 * u64::from(case == "two heights"),
                        digest,
                    ),
                    false,
                );
            }
            net.context.sleep(Duration::from_millis(150)).await;
            let mut asked = false;
            while let Some(Ok((_, bytes))) = heard.recv().now_or_never() {
                let message = Message::decode_cfg(bytes, &());
                asked |= matches!(message, Ok(Message::Want((kind, _), ..)) if kind == BLOCK | SHARD);
            }
            assert_eq!(asked, sought, "{case}");
        });
    }
}

/// A store that holds no block.
struct Empty;
impl Blocks<Id> for Empty {
    fn holds(&self, _: Round, _: Digest48, _: Fits<Id>) -> BoxFuture<'static, bool> {
        ready(false).boxed()
    }

    fn take(&self, _: Round, _: Block<Id>) -> BoxFuture<'static, ()> {
        ready(()).boxed()
    }
}

/// A node keeps announcements for the next epoch, and ends the stream for a block that it does not hold.
#[test]
fn requests_for_blocks_neither_fail_at_the_end_of_an_epoch_nor_linger() {
    halted(L + 3, |net| async move {
        let members = net.genesis.named().unwrap().clone();
        let term =
            Term::opened(&net.params, net.genesis.header(), members).unwrap().with(net.genesis.extras());
        let (state, (mut one, mut heard)) = (State::fresh(term), net.channel(1).await);
        let (context, blocker) = (net.context.child("alone"), net.oracle.control(net.ids[3].clone()));
        let (form, _) =
            chain_prepared::start::<_, _, 2>(context, net.config(3), blocker, net.channel(3).await);
        let (held, mut two) = (|_: &VoteKey| None, net.channel(2).await.0);
        Form::<Id, RustCrypto>::attach(&form, Arc::new(Empty));
        Form::<Id, RustCrypto>::resume(&form, net.genesis.header(), &state, &Bytes::new(), &held).await;
        for height in 1..L {
            if height == L - 1 {
                for (k, sender) in [&mut one, &mut two].into_iter().enumerate() {
                    let late = Message::Have(L - 1, 140, [20 + k as u8; 48], 900);
                    sender.send(Recipients::All, late.encode(), false);
                    sender.send(Recipients::All, Message::Have(L + 9, 40, [7; 48], 900).encode(), false);
                }
                one.send(Recipients::All, Message::Want((BLOCK | SHARD, [8; 48]), 0, 1, 1).encode(), false);
                net.context.sleep(Duration::from_millis(60)).await;
            }
            let block = net.node(0).block(height).await.unwrap();
            assert!(Form::<Id, RustCrypto>::step(&form, &block, &state));
            Form::<Id, RustCrypto>::finalized(&form, &block, &state, &held).await;
        }
        net.context.sleep(Duration::from_millis(60)).await;
        let (mut asked, mut ended) = (false, false);
        while let Some(Ok((from, bytes))) = heard.recv().now_or_never() {
            match Message::decode_cfg(bytes, &()) {
                _ if from != net.ids[3] => {}
                Ok(Message::Want((_, digest), ..)) => asked |= digest == [7; 48],
                Ok(Message::Chunk((_, digest), total, ..)) => ended |= (digest, total) == ([8; 48], u32::MAX),
                _ => {}
            }
        }
        assert_eq!((asked, ended), (true, true));
    });
}

/// A voter that lacks a seed gives no verdict on a block whose parent it holds.
#[test]
fn a_voter_that_lacks_a_seed_gives_no_verdict() {
    halted(L + 3, |net| async move {
        let tip = net.node(0).finalized().await.unwrap();
        let (height, parent) = (tip.header.height + 1, tip.header.digest());
        let seed = net.form(0).seed(Round::new(Epoch::new(1), View::new(tip.view))).unwrap();
        let record = Record { view: tip.view + 9, parent: tip.view, seeds: vec![seed], ..Record::default() };
        let domain = tip.header.domain;
        let block =
            Block::new(&net.params, height, parent, domain, vec![], None, record.to_bytes().into()).unwrap();
        let context = Context {
            round: Round::new(Epoch::new(1), View::new(tip.view + 9)),
            leader: net.ids[3].clone(),
            parent: (View::new(tip.view), Digest48(parent)),
        };
        select! {
            v = Form::<Id, RustCrypto>::holds(net.form(0), &context, &block) => panic!("a verdict came: {v}"),
            _ = net.context.sleep(Duration::from_secs(1)) => {},
        }
    });
}
