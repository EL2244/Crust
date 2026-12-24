#![cfg(feature = "locked")]
//! Freshet on a chain. Epoch 0 runs on lists and prepares the session of epoch 1, in which most plays run. Links take
//! 20 ms, a leader has 400 ms, and a view counts toward a retirement 800 ms after the vote. Cheaters change, drop or
//! hold back what they send and may ignore what they get. The plays on a far member, on restarts and on the journal
//! also act on links or on an honest node, as their comments say.

#[path = "shared/freshet_chain.rs"]
mod chain;
#[path = "../../../code/experiments/attacks-varve-freshet/src/key.rs"]
#[allow(dead_code)]
mod key;
#[path = "shared/freshet_stored.rs"]
mod stored;

use bytes::Bytes;
use chain::*;
use chain_core::vote::{self, Proposal};
use chain_epochs::{rules::Item, wire::Message};
use chain_locked::forms::VOTE;
use chain_locked::locks::message;
use chain_locked::prepare::wire::{CARD, HEAD, Head, INVITE, OPEN, REPLY, RETIRE, TABLE};
use chain_relay::wire::{Kind, read_varint};
use chain_scheme::{Backend, Plain, Signature, Voters};
use commonware_codec::Encode;
use commonware_p2p::{Recipients, Sender};
use commonware_runtime::{Clock, Quota, Storage};
use commonware_utils::{NZU32, Participant, SystemTimeExt, sync::Mutex};
use freshet::prepare::shape::SEED_LEN;
use freshet::{Carded, Claim, Rows, SIG_LEN, Setting, Shares, Table, card, table::ENTRY_LEN};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use stored::stored;

const L: u64 = 40;
/// The place of w1 in an entry of the table.
const W1: usize = 6;

async fn told(net: &Chain, at: usize, epoch: u64) -> String {
    let end =
        net.retired(at, epoch).await.map_or("not retired".into(), |at| format!("retired by block {at}"));
    format!("{} honest calls, {end}", net.callers(epoch).len())
}

/// The cheaters call to retire early in epoch 1, which then runs to its end.
async fn beside_calls(net: &Chain, at: usize) {
    net.reach(at, L + 2).await;
    net.cheaters.iter().for_each(|i| net.call(*i, 1));
    assert!(net.reach(at, 2 * L - 1).await);
}

/// Seven members hold the session, and member 6 lies far away. Members 0 and 1 send finalize votes and finalizations
/// in each third view alone, and call to retire.
fn far(delay: u64, cheaters: usize) -> String {
    play(0, (7, L, 0), |mut net| async move {
        net.cheaters = (0..cheaters).collect();
        net.start(0..7).await;
        net.reach(6, L - 1).await;
        assert_eq!(net.holders(1, &net.nodes[&2].form.card(1).unwrap()[..64]).len(), 7);
        net.link(|a, b| a == 6 || b == 6, delay).await;
        net.wire(move |hop, bytes| {
            let kept =
                about(hop, bytes).is_some_and(|(s, _)| s.slot.kind == Kind::Finalize && s.slot.view % 3 != 0);
            !(hop.from < cheaters && hop.to >= cheaters && (kept || hop.channel == BACKFILL))
        });
        beside_calls(&net, 2).await;
        told(&net, 2, 1).await
    })
}

#[test]
fn a_far_member() {
    for (delay, cheaters) in [(80, 2), (100, 2), (200, 2), (300, 2), (300, 0)] {
        stored(
            &format!("far member, N = 7, {cheaters} cheaters, one member {delay} ms away"),
            &far(delay, cheaters),
        );
    }
}

/// After the first block of epoch 1 the first f members send calls to retire alone. The last member restarts once, with no
/// pause, after one of six blocks in a row.
fn restart(n: usize, restarts: bool) -> String {
    let run = |moment: u64| {
        play(moment, (n, L, 0), |mut net| async move {
            let f = (n - 1) / 3;
            net.cheaters = (0..f).collect();
            net.start(0..n).await;
            net.reach(0, L).await;
            assert_eq!(net.holders(1, &net.nodes[&f].form.card(1).unwrap()[..64]).len(), n);
            net.wire(move |hop, bytes| {
                hop.from >= f || piece(hop, bytes).is_some_and(|head| head.kind == RETIRE)
            });
            net.cheaters.iter().for_each(|i| net.call(*i, 1));
            net.reach(n - 1, L + 8 + moment).await;
            net.pause(20).await;
            if restarts {
                net.stop(n - 1).await;
                net.start([n - 1]).await;
            }
            assert!(net.reach(f, 2 * L - 1).await);
            (net.callers(1).len(), net.retired(f, 1).await.is_some())
        })
    };
    let (calls, ends): (Vec<_>, Vec<_>) = (0..6).map(run).unzip();
    format!("honest calls {calls:?}, {} of 6 runs retire", ends.iter().filter(|end| **end).count())
}

#[test]
fn one_restart_beside_silent_members() {
    for (n, restarts) in [(4, true), (4, false), (7, true), (7, false)] {
        stored(
            &format!("restart in an epoch, N = {n}, f send calls alone, a restart: {restarts}"),
            &restart(n, restarts),
        );
    }
}

/// Member 1 coordinates the session of epoch 1, and keeps the table from the last members. In epoch 1 the cheaters
/// either call to retire, or take no part in the views of some honest leaders.
fn left_out(n: usize, out: usize, calls: bool, barred: usize) -> String {
    play(0, (n, L, 0), |mut net| async move {
        let f = (n - 1) / 3;
        let cheats = move |i: usize| (1..=f).contains(&i);
        net.cheaters = (1..=f).collect();
        net.sessions.0 = 2 * L as usize;
        net.wire(move |hop, bytes| {
            let table = piece(hop, bytes).is_some_and(|head| head.kind == TABLE && head.epoch == 1);
            let place = |lead: usize| (0..n).filter(|i| !cheats(*i)).position(|i| i == lead);
            let shut = about(hop, bytes).is_some_and(|(s, _)| {
                let lead = place(leader(n, 1, s.slot.view));
                s.epoch == 1 && s.slot.kind == Kind::Notarize && lead.is_some_and(|at| at < barred)
            });
            !(table && hop.from == 1 && hop.to >= n - out || shut && (cheats(hop.from) || cheats(hop.to)))
        });
        net.start(0..n).await;
        net.reach(0, L).await;
        net.cheaters.iter().filter(|_| calls).for_each(|i| net.call(*i, 1));
        net.reach(0, 2 * L - 1).await;
        let mut blocks = vec![0; n];
        let retired = net.retired(0, 1).await.unwrap_or(usize::MAX);
        net.blocks(0, 1).await.iter().take(retired).for_each(|block| blocks[leader(n, 1, block.0)] += 1);
        format!("{}; blocks by leader until then {blocks:?}", told(&net, 0, 1).await)
    })
}

#[test]
fn one_member_lacks_the_session() {
    for (out, calls) in [(1, true), (0, true), (1, false)] {
        stored(&format!("calls, N = 7, {out} left out, cheaters call: {calls}"), &left_out(7, out, calls, 0));
    }
}

#[test]
fn members_left_out_let_cheaters_bar_leaders() {
    let cases = [(7, 2, 2), (7, 2, 3), (7, 0, 2), (10, 3, 3), (10, 3, 4), (10, 0, 3)];
    for (n, out, barred) in cases {
        stored(
            &format!("barred leaders, N = {n}, {out} left out, {barred} leaders barred"),
            &left_out(n, out, false, barred),
        );
    }
}

/// Member 1 coordinates, and changes one bit of w1 in the entries of the first "spoiled" of each N views. It gathers
/// the vouches on this table and records its card. It holds only the sound table, so it casts no locked vote on a
/// spoiled one.
fn spoiled(n: usize, spoiled: usize) -> String {
    play(0, (n, L, 0), |mut net| async move {
        let (setting, vouches) = (Setting::new(n).unwrap(), Arc::new(Mutex::new(BTreeMap::new())));
        let places = move |views: usize| (0..views).filter(move |place| place % n < spoiled);
        let (heard, first) = (vouches.clone(), SEED_LEN * (setting.f + 1));
        net.cheaters = vec![1];
        net.wire(move |hop, bytes| {
            let Some((head, total, at, data)) = Head::read(bytes).filter(|_| hop.channel == PREPARE) else {
                return true;
            };
            if (head.epoch, head.kind, hop.to) == (1, REPLY + TABLE, 1) {
                let vouch = Signature::new(Bytes::copy_from_slice(data)).unwrap();
                heard.lock().insert(Participant::from_usize(hop.from), vouch);
            }
            if (head.epoch, head.kind, hop.from) == (1, TABLE, 1) {
                let (bits, end) = (places((total - first) / ENTRY_LEN), at + data.len());
                let bits =
                    bits.map(|place| first + ENTRY_LEN * place + W1).filter(|bit| (at..end).contains(bit));
                bits.for_each(|bit| bytes[HEAD + bit - at] ^= 4);
            }
            true
        });
        net.start(0..n).await;
        while vouches.lock().len() < n - 1 {
            net.pause(1).await;
        }
        let own = net.nodes[&1].desk.lock().kept[&1][0].0.clone();
        let (mut bytes, views) = (own.bytes().to_vec(), own.terms.views);
        let entries = bytes.len() - ENTRY_LEN * views;
        places(views).for_each(|place| bytes[entries + ENTRY_LEN * place + W1] ^= 4);
        let table = Table::decode(&setting, &bytes).unwrap();
        let voters =
            Voters::<Id, Plain>::new(net.genesis.header().digest(), net.genesis.named().unwrap()).unwrap();
        let list = voters.assemble(setting.t, vouches.lock().clone().into_iter()).unwrap();
        let made = [card::front(&table.tab, &table.terms), list.to_vec()].concat();
        net.nodes[&1].desk.lock().cards.insert(1, made.into());
        net.reach(0, 2 * L - 1).await;
        assert_eq!(net.nodes[&0].form.card(1).unwrap()[..64], table.tab);
        let finals: Vec<u64> = net.views(1, Kind::Finalize).into_iter().collect();
        let lag = [&[0], &finals[..]].concat().windows(2).map(|w| w[1] - w[0] - 1).max().unwrap();
        format!("{}; up to {lag} views in a row with no finalization", told(&net, 0, 1).await)
    })
}

#[test]
fn a_coordinator_spoils_its_table() {
    let cases = [(4, 0), (4, 2), (4, 3), (4, 4), (7, 4), (7, 5), (7, 7)];
    for (n, count) in cases {
        stored(
            &format!("spoiled table, N = {n}, one cheater, {count} of each {n} views spoiled"),
            &spoiled(n, count),
        );
    }
}

type Kept = Arc<Mutex<Vec<(usize, usize, Vec<u8>)>>>;

/// A wire on which the cheaters hold back their replies of one kind, and note the newest view with a proposal.
fn holding_back(net: &Chain, kind: u8, attempt: u8) -> (Kept, Arc<AtomicU64>, Arc<AtomicBool>) {
    let (kept, view, open) = (Kept::default(), Arc::new(AtomicU64::new(0)), Arc::new(AtomicBool::new(false)));
    let (held, seen, opened, cheaters) = (kept.clone(), view.clone(), open.clone(), net.cheaters.clone());
    net.wire(move |hop, bytes| {
        if let Some((s, _)) = about(hop, bytes).filter(|_| cheaters.contains(&hop.to)) {
            seen.fetch_max(s.epoch << 32 | s.slot.view, SeqCst);
        }
        let Some(head) = piece(hop, bytes).filter(|_| cheaters.contains(&hop.from)) else { return true };
        let waits = (head.kind, head.attempt) == (REPLY + kind, attempt) && !opened.load(SeqCst);
        held.lock().extend(waits.then(|| (hop.from, hop.to, bytes.clone())));
        !waits && head.kind != CARD
    });
    (kept, view, open)
}

/// Waits for held replies, and sends them 18 ms after the proposal whose view is two before that of this leader. What
/// they bring about then comes after the leader in between has built its block.
async fn release(net: &mut Chain, (kept, view, open): &(Kept, Arc<AtomicU64>, Arc<AtomicBool>), lead: usize) {
    let next = |at: u64| leader(net.ids.len(), at >> 32, (at & 0xffff_ffff) + 2);
    while kept.lock().len() < net.cheaters.len() || next(view.load(SeqCst)) == lead {
        net.pause(1).await;
    }
    while next(view.load(SeqCst)) != lead {
        net.pause(1).await;
    }
    net.pause(18).await;
    open.store(true, SeqCst);
    std::mem::take(&mut *kept.lock()).into_iter().for_each(|(from, to, piece)| net.send(from, to, piece));
}

/// Member 0 times its vouch so that it is the first leader with the card of an honest coordinator, and records this
/// card beside another digest of the table.
#[test]
fn a_true_card_beside_a_false_table() {
    let gave = play(0, (4, L, 0), |mut net| async move {
        (net.cheaters, net.sessions.1, net.sessions.2) = (vec![0], millis(1200), millis(200));
        let held = holding_back(&net, TABLE, 0);
        let proposed = Arc::new(Mutex::new([0; 4]));
        let count = proposed.clone();
        let builds: Builds = Arc::new(move |parent, record| {
            count.lock()[(parent.height / L) as usize] += u64::from(record[0] == 1);
            if record[0] == 1 { [&[1, record[1] ^ 1], &record[2..]].concat().into() } else { record }
        });
        net.start_with(0, Some(builds)).await;
        net.start(1..4).await;
        for epoch in 1..4 {
            release(&mut net, &held, 0).await;
            net.reach(1, epoch * L).await;
            held.2.store(epoch == 3, SeqCst);
        }
        net.reach(1, 4 * L - 1).await;
        let signed = [1, 2, 3].map(|epoch| net.signed(epoch));
        format!("for epochs 1 to 3, false records {:?}, signed views {signed:?}", &proposed.lock()[..3])
    });
    stored("false digest of the table, N = 4, one cheater", &gave);
}

/// Members 1 and 2 coordinate the first two tries and keep their cards. Member 1 records the first card once it has
/// formed, once the second has, or just as the members store the third session, which it times by its replies.
fn held_card(stored: usize) -> String {
    play(0, (7, 100, 0), |mut net| async move {
        (net.cheaters, net.sessions) = (vec![1, 2], (120, millis(1200), millis(200)));
        let held = holding_back(&net, OPEN, 2);
        let first = Arc::new(Mutex::new(None::<Bytes>));
        let builds = |i: usize| -> Builds {
            let (card, open, done) = (first.clone(), held.2.clone(), AtomicBool::new(i == 2));
            Arc::new(move |_, record| {
                let card = card.lock().clone().filter(|_| open.load(SeqCst) && !done.swap(true, SeqCst));
                match (card, record[0]) {
                    (Some(card), _) => [&[1], &card[..]].concat().into(),
                    (None, 1) => Bytes::from_static(&[0]),
                    _ => record,
                }
            })
        };
        for i in 0..7 {
            net.start_with(i, net.cheaters.contains(&i).then(|| builds(i))).await;
        }
        let mut formed = 0;
        while if stored < 3 { formed < stored } else { held.0.lock().len() < 2 } {
            // A cheater with a card would join no later try, so it puts the card aside.
            let cards = [1, 2].map(|i| net.nodes[&i].desk.lock().cards.remove(&1));
            formed += cards.iter().flatten().count();
            let known = first.lock().take();
            *first.lock() = known.or(cards[0].clone());
            net.pause(1).await;
        }
        if stored < 3 {
            held.2.store(true, SeqCst);
        } else {
            release(&mut net, &held, 1).await;
        }
        net.reach(0, 99).await;
        let recorded = net.nodes[&0].form.card(1).unwrap()[..64] == first.lock().clone().unwrap()[..64];
        net.reach(0, 130).await;
        format!("the first card is recorded: {recorded}; {}", told(&net, 0, 1).await)
    })
}

#[test]
fn a_card_that_is_held_back() {
    for count in [1, 2, 3] {
        stored(&format!("held card, N = 7, recorded at {count} stored sessions"), &held_card(count));
    }
}

/// The first members lead no view and send nothing in epoch 1, whose session has 44 views.
#[test]
fn silent_leaders_spend_nonces() {
    for (n, silent) in [(4, 0), (4, 1), (7, 2)] {
        let gave = play(0, (n, L, 0), |mut net| async move {
            net.sessions.0 = 44;
            net.start(0..n).await;
            net.reach(n - 1, L - 1).await;
            net.wire(move |hop, _| hop.from >= silent);
            net.reach(n - 1, 2 * L - 1).await;
            let last = net.blocks(n - 1, 1).await.last().unwrap().0;
            format!("{L} blocks take {last} views, {} are signed", net.signed(1))
        });
        stored(&format!("nonces, N = {n}, {silent} silent"), &gave);
    }
}

/// Members 1 and 2 lead the first two tries for epoch 1 and invite nobody. The patience is one second.
#[test]
fn an_epoch_shorter_than_its_tries() {
    for length in [L, 100] {
        let gave = play(0, (7, length, 0), |mut net| async move {
            net.sessions.0 = 60;
            let invites = |hop, bytes: &[u8]| piece(hop, bytes).is_some_and(|head| head.kind == INVITE);
            net.wire(move |hop, bytes| !([1, 2].contains(&hop.from) && invites(hop, bytes)));
            net.start(0..7).await;
            let began = net.context.current().epoch_millis();
            net.reach(0, length - 1).await;
            let took = net.context.current().epoch_millis() - began;
            net.reach(0, length + 30).await;
            format!("epoch 0 takes {took} ms, a session serves epoch 1: {}", net.signed(1) > 0)
        });
        stored(&format!("short epoch, N = 7, epochs of {length} heights"), &gave);
    }
}

/// Member 3 runs no node. For the next term it posts a key that a final block shows as the post of another member.
#[test]
fn a_copied_vote_key() {
    let gave = play(0, (4, L, 2), |mut net| async move {
        net.start(0..3).await;
        net.reach(0, L + 5).await;
        let mut posts = Vec::new();
        for height in L..L + 5 {
            posts.extend(net.nodes[&0].mailbox.block(height).await.unwrap().inner().items().to_vec());
        }
        let Some(Item::Post { key, .. }) = posts.pop() else { panic!("a post") };
        let domain = net.genesis.header().digest();
        let (signed, secret) =
            (vote::message(&domain, 3, &vote::post(key.bytes())), Plain::generate(&genesis_seed(3)).0);
        let signature = Signature::new(Plain::sign(&secret, &signed).to_vec().into()).unwrap();
        // It lacks the secret of this key, so its second signature is false.
        let own = net.params.owned().then(|| signature.clone());
        let post = Item::<Id>::Post { index: 3, key: key.clone(), extra: Bytes::new(), signature, own };
        let control = net.oracle.control(net.ids[3].clone());
        let (mut gossip, _) = control.register(GOSSIP, Quota::per_second(NZU32!(16))).await.unwrap();
        gossip.send(Recipients::All, Message::Item(domain, post).encode(), false);
        net.reach(0, 4 * L - 2).await;
        let seated = net.nodes[&0].mailbox.status().await.unwrap().members.values()[3] == key;
        format!("seated: {seated}; signed views in epoch 1: {}, in epoch 3: {}", net.signed(1), net.signed(3))
    });
    stored("copied key, N = 4, terms of two epochs", &gave);
}

/// The votes on one view that the cheater has read or cast, by block, kind and member.
type Read = BTreeMap<Vec<u8>, BTreeMap<(Kind, usize), Vec<u8>>>;

/// The signature on a block, from notarize and finalize votes of T members.
fn assembled(table: &Table, m: &[u8], votes: &BTreeMap<(Kind, usize), Vec<u8>>) -> Option<Vec<u8>> {
    let (s, order) = (&table.setting, [1, 2, 3, 4]);
    let (mut rows, mut shares) = (Rows::new(s, &table.tab, m), Shares::new(s, &table.tab, m));
    for ((kind, i), vote) in votes {
        match kind {
            Kind::Notarize => rows.add(s, i + 1, &vote[1 + SIG_LEN..][..s.first_len()]).ok()?,
            _ => shares.add(s, i + 1, &vote[1..][..s.second_len()]).ok()?,
        }
    }
    let opened = Claim::read(s, m, &rows.open(s, &order)?.0).ok()?.accept();
    Some(shares.assemble(table, &opened, &[0; 32], &order)?.0)
}

/// The record of a node's votes loses the views from this one on.
async fn set_back(net: &Chain, i: usize, epoch: u64, view: u64) {
    let life = harness::hex(&net.context.logical_blob(&format!("keys-{i}"), b"left").unwrap()[8..24]);
    let partition = format!("node-{i}-{life}-votes-{epoch}");
    for name in net.context.scan(&partition).await.unwrap() {
        if u64::from_be_bytes(name[..].try_into().unwrap()) >= view {
            net.context.remove(&partition, Some(&name)).await.unwrap();
        }
    }
}

/// Member 0 leads a view and holds the links. It shows one block to members 1 and 2, whose finalize votes reach it
/// alone. Member 1 restarts on a journal that is whole, set back or gone, and member 0 shows another block to 1 and 3.
fn second_vote(epoch: u64, view: u64, lost: Option<u64>) -> String {
    play(0, (4, L, 0), |mut net| async move {
        assert_eq!(leader(4, epoch, view), 0);
        let (read, apart, life) =
            (Arc::new(Mutex::new(Read::new())), Arc::new(AtomicU64::new(3)), AtomicU64::new(0));
        let (seen, cut) = (read.clone(), apart.clone());
        net.cheaters = vec![0];
        net.wire(move |hop, bytes| {
            let Some((s, at)) = about(hop, bytes).filter(|(s, _)| s.epoch == epoch && s.slot.view >= view)
            else {
                return hop.channel >= BLOCKS || seen.lock().is_empty();
            };
            let apart = cut.load(SeqCst) as usize;
            let own = hop.from == 0 || hop.to == 0;
            if own && hop.channel == VOTES && s.slot.view == view && s.slot.kind != Kind::Nullify {
                let zeros = u16::from_be_bytes(*bytes.last_chunk().unwrap()) as usize;
                let whole = [&bytes[..bytes.len() - 2], &vec![0; zeros]].concat();
                let proposal = bytes[at + 1..at + s.len].to_vec();
                let vote = whole[whole.len() - VOTE..].to_vec();
                seen.lock().entry(proposal).or_default().insert((s.slot.kind, hop.from), vote);
            }
            s.slot.view == view && s.slot.kind == Kind::Notarize && hop.from != apart && hop.to != apart
        });
        // One more byte makes each block of member 0 another one.
        let builds: Builds =
            Arc::new(move |_, record| [&record[..], &[life.fetch_add(1, SeqCst) as u8]].concat().into());
        net.start_with(0, Some(builds.clone())).await;
        net.start(1..4).await;
        let finals =
            |read: &Read| read.values().flat_map(|v| v.keys()).filter(|v| v.0 == Kind::Finalize).count();
        while finals(&read.lock()) < 3 {
            net.pause(1).await;
        }
        let table = net.nodes[&0].desk.lock().kept[&epoch][0].0.clone();
        for (i, lost) in [(0, Some(view)), (1, lost)] {
            net.stop(i).await;
            if let Some(from) = lost {
                set_back(&net, i, epoch, from).await;
            }
        }
        apart.store(2, SeqCst);
        net.start([1]).await;
        net.start_with(0, Some(builds)).await;
        net.pause(2000).await;

        let signer = net.nodes[&1].mailbox.status().await.unwrap().signer;
        let domain = net.genesis.header().digest();
        let on = |proposal: &[u8]| {
            let parent = read_varint(proposal, 2).unwrap();
            let payload = proposal[parent.1..].to_vec();
            message(&domain, &Proposal { epoch, view, parent: parent.0, payload })
        };
        let made: Vec<_> =
            read.lock().iter().filter_map(|(p, votes)| assembled(&table, &on(p), votes)).collect();
        let carded = Carded::read(&table.setting, &net.nodes[&3].form.card(epoch).unwrap()).unwrap().0;
        let other = message(&domain, &Proposal { epoch, view: 35, parent: 34, payload: vec![7; 48] });
        let forged =
            made.len() == 2 && key::signs(&carded, &quotient(&made[0][48..], &made[1][48..]), &other);
        format!(
            "it keeps its vote key: {signer}; blocks signed in the view: {}; a forgery passes: {forged}",
            made.len()
        )
    })
}

/// The s with z - z' = (c - c') s, from two signatures.
fn quotient(one: &[u8], two: &[u8]) -> [mldsa::Poly; 5] {
    use mldsa::{Set::MlDsa65, encode::sig_decode, ring::sub, sample::challenge};
    let (mut z, mut other, mut hints) = ([[0; 256]; 5], [[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(MlDsa65, one, &mut z, &mut hints) && sig_decode(MlDsa65, two, &mut other, &mut hints));
    let gap: Vec<u32> = z.as_flattened().iter().zip(other.as_flattened()).map(|(a, b)| sub(*a, *b)).collect();
    let (c, d) = (challenge(MlDsa65, one), challenge(MlDsa65, two));
    let s = key::divided(&gap, &std::array::from_fn(|j| sub(c[j], d[j]))).unwrap();
    std::array::from_fn(|r| s[256 * r..256 * (r + 1)].try_into().unwrap())
}

/// A node notes an epoch before its first vote, so it sees the loss of the whole journal. The variant freshet-late-note
/// notes it at the first tick.
#[test]
fn a_journal_that_is_set_back() {
    let cases = [
        (1, 23, None, "whole"),
        (1, 23, Some(23), "set back by one view"),
        (1, 23, Some(0), "gone"),
        (2, 1, None, "whole"),
        (2, 1, Some(0), "gone"),
    ];
    for (epoch, view, lost, what) in cases {
        stored(&format!("journal, N = 4, view {view} of an epoch, {what}"), &second_vote(epoch, view, lost));
    }
}
