//! What cheaters draw from true relays, and what they make an honest validator draw, on the toy net of the relay's
//! own tests. Links take 50 ms. The f cheaters have the highest numbers. The bounds are in proofs/relay-draws.md.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/net/mod.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_relay::{
    Settings,
    core::{Action, Peer, Relay},
    wire::{self, Kind, Slot},
};
use net::*;
use std::{
    collections::{BTreeMap, BTreeSet},
    num::NonZeroU64,
};

const ANNOUNCE: u8 = 0x80;
const FILL: u8 = 0x82;

fn split(n: usize) -> (usize, Vec<Peer>, Vec<Peer>) {
    let f = (n - 1) / 3;
    (f, (0..(n - f) as Peer).collect(), ((n - f) as Peer..n as Peer).collect())
}

fn announce(n: usize, list: &Bytes) -> Bytes {
    let mut relay: Node = Relay::new(Settings::default(), LAYOUT, 5, n, Some(0), 32, [0; 32]);
    assert!(relay.broadcast(ms(0), list.clone()));
    let [Action::Broadcast(bytes)] = &relay.take()[..] else { panic!("one announcement") };
    bytes.clone()
}

/// An ask that claims no part.
fn ask_all(n: usize, announcement: &Bytes) -> Bytes {
    let held = vec![0; (n - (n - 1) / 3).div_ceil(8)];
    wire::Message::Ask { digest: announcement.slice(1..33), salt: vec![0; 16].into(), held: held.into() }
        .encode()
}

/// The parts that Fills from one peer to some others carried within a span, in tenths of a list.
fn tenths(net: &Net, from: impl Fn(Peer) -> bool, to: impl Fn(Peer) -> bool, span: (u64, u64)) -> usize {
    let within = |s: &&(u64, Peer, Peer, u8, usize)| span.0 <= s.0 && s.0 < span.1 && from(s.1) && to(s.2);
    let parts: usize = net.sent.iter().filter(within).filter(|s| s.3 == FILL).map(|s| s.4 / PART).sum();
    10 * parts / (net.n - (net.n - 1) / 3)
}

fn lists(tenths: usize) -> String {
    format!("{}.{} lists", tenths / 10, tenths % 10)
}

/// What the cheaters do with their votes.
#[derive(Clone, Copy, PartialEq)]
enum Shown {
    /// They show them to all.
    All,
    /// They show them inside whole lists, which go to f + 1 validators. A leader shows its vote to these alone.
    Few,
    /// The same, but the others get the finalization before they have pulled the notarization, and the cheaters
    /// save their asks for notarizations.
    Saved,
    /// As Few, but a leader shows its vote to all.
    Leader,
    /// As Few, but one cheater sends all lists, so that the other leaders are silent.
    Silent,
}

enum Sent {
    Block(u64),
    Vote(Peer, Slot),
    /// A whole list comes from this peer.
    List(Peer),
    Wake,
}

/// The timers of rule P5 in ms: no proposal, any case, a silent leader, and the repeat of a vote.
const LEAD: u64 = 270;
const ANY: u64 = 340;
const SILENT: u64 = 340;
const REPEAT: u64 = 340;

/// An engine that enters views, leads, votes, nullifies and forms lists by rules P1 to P6 of
/// proofs/simplex-progress.md. It keeps all votes and blocks, and hears a peer only in votes and whole lists.
#[derive(Default)]
struct Engine {
    view: u64,
    entered: u64,
    blocks: BTreeSet<u64>,
    /// Its votes, with their times.
    cast: BTreeMap<Slot, u64>,
    votes: BTreeMap<Slot, BTreeSet<Peer>>,
    formed: BTreeSet<Slot>,
    heard: BTreeMap<Peer, u64>,
    /// The number of slots that it held at the last look.
    slots: usize,
}

struct Chain {
    net: Net,
    engines: BTreeMap<Peer, Engine>,
    /// Time, a counter, receiver and message. All cheaters read under the number of the first.
    queue: BTreeMap<(u64, usize), (Peer, Sent)>,
}

/// A cheater leads view 1, and leaders go in turn.
fn leader(n: usize, view: u64) -> Peer {
    ((view as usize + n - 2) % n) as Peer
}

impl Chain {
    fn send(&mut self, at: u64, to: Peer, message: Sent) {
        self.queue.insert((at, self.net.seq as usize + self.queue.len()), (to, message));
        self.net.seq += 1;
    }

    /// A vote reaches an honest engine and its relay.
    fn show(&mut self, at: u64, to: Peer, from: Peer, slot: Slot) {
        self.net.at(at, Ev::Vote(to, from, vote(&subject(slot.kind, slot.view, 7), from, 0)));
        self.send(at, to, Sent::Vote(from, slot));
    }

    fn hand(&mut self, at: u64, to: Peer, from: Peer, list: &Bytes) {
        self.net.at(at, Ev::Cert(to, from, list.clone()));
        self.send(at, to, Sent::List(from));
    }

    fn cast(&mut self, who: Peer, slot: Slot) {
        let (now, lat, honest) = (self.net.now, self.net.lat, self.engines.len() as Peer);
        self.engines.get_mut(&who).unwrap().cast.insert(slot, now);
        (0..honest).for_each(|to| self.show(if to == who { now } else { now + lat }, to, who, slot));
        self.send(now + lat, honest, Sent::Vote(who, slot));
    }

    fn act(&mut self, who: Peer) {
        let (n, now, lat, quorum) = (self.net.n, self.net.now, self.net.lat, self.engines.len());
        let known = self.net.held.get(&who).cloned().unwrap_or_default();
        let held = |kind| known.iter().filter(move |h| h.0.kind == kind && *h.1 < now).map(|h| h.0.view);
        let top = held(Kind::Finalize).max().unwrap_or(0);
        let engine = self.engines.get_mut(&who).unwrap();
        let certified: Vec<u64> = held(Kind::Notarize).filter(|view| *view > top).collect();
        let view = 1 + certified.last().copied().unwrap_or(top);
        // No block is lacking, also if only the newest of each leader were kept, so rule P7 asks for nothing.
        assert!((1..view).all(|v| engine.blocks.contains(&v)) && view < top + n as u64);
        let (slot, lead) = (|kind| Slot { view, kind }, leader(n, view));
        let quiet = engine.heard.get(&lead).copied().unwrap_or(0) + SILENT;
        let mut wakes = Vec::new();
        if view > engine.view {
            let left = Slot { view: engine.view, kind: Kind::Nullify };
            assert!(engine.cast.get(&left).is_none_or(|at| now < at + REPEAT));
            (engine.view, engine.entered) = (view, now);
            wakes = vec![now + LEAD, now + ANY, quiet.max(now + 1)];
        }
        let ripe: Vec<(Slot, Vec<Peer>)> =
            (engine.votes.range(Slot { view: top + 1, kind: Kind::Notarize }..))
                .filter(|(slot, votes)| votes.len() >= quorum && !known.contains_key(slot))
                .map(|(slot, votes)| (*slot, votes.iter().copied().take(quorum).collect()))
                .collect();
        for (slot, signers) in ripe {
            if engine.formed.insert(slot) {
                self.net.at(now, Ev::Engine(who, list(n, &subject(slot.kind, slot.view, 7), &signers)));
            }
        }
        let left = |view| engine.cast.contains_key(&Slot { view, kind: Kind::Nullify });
        let mut votes: Vec<Slot> = certified
            .iter()
            .filter(|v| !left(**v))
            .map(|v| Slot { view: *v, kind: Kind::Finalize })
            .collect();
        let led = |kind| engine.votes.get(&slot(kind)).is_some_and(|votes| votes.contains(&lead));
        let proposed = lead == who || led(Kind::Notarize);
        let late = engine.entered + if proposed { ANY } else { LEAD } <= now;
        let mut leads = false;
        if late || left(view) || led(Kind::Nullify) || (lead != who && quiet <= now) {
            votes.push(slot(Kind::Nullify));
        } else if proposed {
            leads = lead == who && engine.blocks.insert(view);
            assert!(engine.blocks.contains(&view));
            votes.push(slot(Kind::Notarize));
        }
        votes.retain(|slot| !engine.cast.contains_key(slot));
        wakes.into_iter().for_each(|at| self.send(at, who, Sent::Wake));
        if leads {
            (0..=quorum as Peer).for_each(|to| self.send(now + lat, to, Sent::Block(view)));
        }
        votes.into_iter().for_each(|slot| self.cast(who, slot));
    }
}

/// Plays N + 10 views. Gives the lists that cheaters draw in a view, over the last N, from validator 0 and from all
/// honest validators, and the lists that saved asks then draw from validator 0 in 20 ms. Or it gives the first view
/// that is nullified.
fn chain(n: usize, shown: Shown, rate: Option<NonZeroU64>) -> Result<(usize, usize, usize), u64> {
    let (f, honest, cheaters) = split(n);
    let net = Net::new(n, &honest, Settings { rate, ..Settings::default() }, 1);
    let engines = honest.iter().map(|i| (*i, Engine::default())).collect();
    let mut c = Chain { net, engines, queue: BTreeMap::new() };
    let (lat, e, last) = (c.net.lat, c.net.e, n as u64 + 11);
    // The f + 1 who get the lists of the newest view. The first f - 2 validators always do.
    let mut group: Vec<Peer> = honest[..f + 1].to_vec();
    let (mut seen, mut groups) = (BTreeMap::<Slot, Vec<Peer>>::new(), BTreeMap::new());
    let (mut starts, mut saved, mut spent) = (BTreeMap::new(), Vec::new(), None);
    let vote_all = |c: &mut Chain, at, slot| {
        for (to, from) in honest.iter().flat_map(|to| cheaters.iter().map(move |from| (*to, *from))) {
            c.show(at, to, from, slot);
        }
    };
    let propose = |c: &mut Chain, at, view, group: &[Peer]| {
        let slot = Slot { view, kind: Kind::Notarize };
        for to in &honest {
            c.send(at, *to, Sent::Block(view));
            if shown == Shown::Leader || group.contains(to) {
                c.show(at, *to, leader(n, view), slot);
            }
        }
        if shown == Shown::All {
            vote_all(c, at, slot);
        }
    };
    honest.iter().for_each(|to| c.send(0, *to, Sent::Wake));
    let slot = Slot { view: 1, kind: Kind::Notarize };
    honest.iter().for_each(|to| c.send(lat, *to, Sent::Block(1)));
    group.iter().for_each(|to| c.show(lat, *to, leader(n, 1), slot));
    if shown == Shown::All {
        vote_all(&mut c, lat, slot);
    }
    while spent.is_none_or(|at| c.net.now < at + 200) {
        let (now, mut reached) = (c.net.now, BTreeSet::new());
        while let Some(entry) = c.queue.first_entry().filter(|entry| entry.key().0 <= now) {
            let (to, message) = entry.remove();
            reached.insert(to);
            match (c.engines.get_mut(&to), message) {
                (Some(engine), Sent::Block(view)) => {
                    engine.blocks.insert(view);
                }
                (Some(engine), Sent::Vote(from, slot)) => {
                    engine.votes.entry(slot).or_default().insert(from);
                    engine.heard.insert(from, now);
                }
                (Some(engine), Sent::List(from)) => {
                    engine.heard.insert(from, now);
                }
                (None, Sent::Block(view)) if shown == Shown::All => {
                    vote_all(&mut c, now + lat, Slot { view, kind: Kind::Notarize })
                }
                (None, Sent::Vote(from, slot)) if slot.kind != Kind::Nullify => {
                    let votes = seen.entry(slot).or_default();
                    votes.push(from);
                    if votes.len() != f + 1 {
                        continue;
                    }
                    let (view, next, after) = (slot.view, leader(n, slot.view + 1), leader(n, slot.view + 2));
                    let signers: Vec<Peer> = votes.iter().chain(&cheaters).copied().collect();
                    let whole = list(n, &subject(slot.kind, view, 7), &signers);
                    let mut sender = cheaters[0];
                    if slot.kind == Kind::Notarize {
                        starts.insert(view + 1, now);
                        if view > 1 {
                            // One who has not entered this view comes in, the second next leader if it is outside.
                            let outside = |i: &Peer| !group.contains(i);
                            let new = Some(after).filter(|i| honest.contains(i) && outside(i));
                            let new = new.or(honest.iter().copied().find(outside)).unwrap();
                            let old = (f - 2..=f).find(|k| group[*k] != next && group[*k] != after).unwrap();
                            group.remove(old);
                            group.push(new);
                        }
                        groups.insert(view, group.clone());
                        if cheaters.contains(&next) {
                            propose(&mut c, now + 2 * lat + e, view + 1, &group);
                            sender = if shown == Shown::Silent { sender } else { next };
                        }
                    }
                    if shown == Shown::All && slot.kind == Kind::Notarize {
                        vote_all(&mut c, now + lat, Slot { view, kind: Kind::Finalize });
                    }
                    for to in honest.iter().filter(|_| shown != Shown::All) {
                        if groups[&view].contains(to) {
                            c.hand(now + lat, *to, sender, &whole);
                        } else if shown == Shown::Saved && slot.kind == Kind::Finalize {
                            c.hand(now + 2 * lat + 12, *to, sender, &whole);
                        }
                    }
                }
                _ => {}
            }
        }
        honest.iter().filter(|who| reached.contains(who)).for_each(|who| c.act(*who));
        c.net.step();
        for who in &honest {
            let Some(held) = c.net.held.get(who) else { continue };
            if std::mem::replace(&mut c.engines.get_mut(who).unwrap().slots, held.len()) < held.len() {
                if let Some(slot) = held.keys().find(|slot| slot.kind == Kind::Nullify) {
                    return Err(slot.view);
                }
                c.send(now + 1, *who, Sent::Wake);
                c.send(now + e + 1, *who, Sent::Wake);
            }
        }
        for (to, from, bytes) in std::mem::take(&mut c.net.inbox) {
            if bytes[0] == ANNOUNCE && shown == Shown::Saved && bytes[33] == Kind::Notarize as u8 {
                saved.push((to, from, bytes));
            } else if bytes[0] == ANNOUNCE {
                c.net.at(now + lat, Ev::Cert(from, to, ask_all(n, &bytes)));
            }
        }
        if spent.is_none() && starts.contains_key(&(last + 1)) {
            spent = Some(now + lat);
            for cheater in &cheaters {
                let mine = saved.iter().rev().filter(|s| s.0 == *cheater && s.1 == 0).take(16);
                for (k, (_, _, bytes)) in mine.enumerate() {
                    c.net.at(now + lat + k as u64, Ev::Cert(0, *cheater, ask_all(n, bytes)));
                }
            }
        }
    }
    assert!(c.net.blocked.is_empty());
    let (span, spent) = ((starts[&11], starts[&last]), spent.unwrap());
    let corrupt = |peer| peer >= cheaters[0];
    let one = (tenths(&c.net, |i| i == 0, corrupt, span) + n / 2) / n;
    let all = (tenths(&c.net, |_| true, corrupt, span) + n / 2) / n;
    Ok((one, all, tenths(&c.net, |i| i == 0, corrupt, (spent, spent + 20))))
}

/// The rate at which a whole Fill takes as long as one with parts of 3,309 bytes at half of 1 Gbit/s.
fn half_uplink(n: usize) -> Option<NonZeroU64> {
    let t = n - (n - 1) / 3;
    let fill = |part| (33 + t.div_ceil(8) + t * part) as u64;
    NonZeroU64::new(62_500_000 * fill(PART) / fill(3309))
}

fn drawn(n: usize, how: &str, shown: Shown, rate: Option<NonZeroU64>, wanted: &str) {
    let gave = match chain(n, shown, rate) {
        Ok((_, _, saved)) if shown == Shown::Saved => lists(saved),
        Ok((one, _, _)) if rate.is_some() => lists(one),
        Ok((one, all, _)) => format!("{}, {} from all", lists(one), lists(all)),
        Err(view) => format!("view {view} is nullified"),
    };
    played(&format!("cheaters draw from validator 0 at N = {n}, {how}"), &gave, wanted);
}

#[test]
fn cheaters_draw_four_lists_in_calm_views() {
    drawn(25, "in a view, votes shown to all", Shown::All, None, "3.8 lists, 65.3 lists from all");
    drawn(100, "in a view, votes shown to all", Shown::All, None, "4.3 lists, 287.4 lists from all");
}

#[test]
fn cheaters_keep_the_price_at_zero_in_all_views() {
    drawn(25, "in a view, lists handed to f + 1", Shown::Few, None, "16.0 lists, 186.6 lists from all");
    drawn(100, "in a view, lists handed to f + 1", Shown::Few, None, "66.0 lists, 2396.8 lists from all");
}

#[test]
fn the_rate_bounds_what_they_draw() {
    for (n, wanted) in [(25, "16.0 lists"), (100, "42.1 lists")] {
        drawn(n, "in a view, lists handed to f + 1, at a rate", Shown::Few, half_uplink(n), wanted);
    }
}

#[test]
fn saved_asks_are_spent_at_once() {
    drawn(25, "in 20 ms, by saved asks", Shown::Saved, None, "96.0 lists");
    drawn(100, "in 20 ms, by saved asks", Shown::Saved, None, "396.0 lists");
}

#[test]
fn a_corrupt_leader_must_hide_its_vote_and_be_heard() {
    drawn(25, "leaders show their votes to all", Shown::Leader, None, "view 21 is nullified");
    drawn(25, "leaders are silent", Shown::Silent, None, "view 20 is nullified");
}

/// Validator 0 hears f + 12 other validators at one announcement in six, and all 2f at the others. The cheaters ask
/// only at the first kind. Gives the lists that they draw for each announcement.
#[test]
fn credit_is_saved_for_low_prices() {
    let n = 100;
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &[0], Settings::default(), 1);
    for view in 1..=360 {
        let list = list(n, &subject(Kind::Notarize, view, 7), &honest);
        let (low, announcement) = (view % 6 == 0, announce(n, &list));
        net.at(200 * view, Ev::Engine(0, list));
        for other in &honest[1..=if low { f + 12 } else { 2 * f }] {
            net.at(200 * view + 50, Ev::Cert(0, *other, announcement.clone()));
        }
        for asker in cheaters.iter().filter(|_| low) {
            net.at(200 * view + 50, Ev::Cert(0, *asker, ask_all(n, &announcement)));
        }
    }
    (0..200 * 361).for_each(|_| net.step());
    let drawn = tenths(&net, |_| true, |_| true, (200 * 61, u64::MAX)) / 300;
    played("cheaters draw for each announcement, a price of 12 at one in six", &lists(drawn), "5.5 lists");
}

/// A lone holder sends a Fill in 10 ms. All other validators keep four asks waiting. Validator 1 sends four as soon
/// as it has an answer. Gives the wait of the fourth in ms.
fn fourth(n: usize, seed: u8) -> u64 {
    let t = n - (n - 1) / 3;
    let rate = NonZeroU64::new(100 * (33 + t.div_ceil(8) + t * PART) as u64);
    let mut net = Net::new(n, &[0], Settings { rate, keep: ms(60_000), ..Settings::default() }, seed);
    net.lat = 0;
    let signers: Vec<Peer> = (0..t as Peer).collect();
    let lists: Vec<Bytes> =
        (1..=20).map(|view| list(n, &subject(Kind::Notarize, view, 7), &signers)).collect();
    let asks: Vec<Bytes> = lists.iter().map(|list| ask_all(n, &announce(n, list))).collect();
    lists.iter().for_each(|list| net.at(0, Ev::Engine(0, list.clone())));
    let mut next = vec![0; n];
    let mut ask = |net: &mut Net, peer: Peer, count| {
        for _ in 0..count {
            net.at(net.now, Ev::Cert(0, peer, asks[next[peer as usize]].clone()));
            next[peer as usize] += 1;
        }
    };
    (0..200).for_each(|_| net.step());
    net.inbox.clear();
    (1..n as Peer).for_each(|peer| ask(&mut net, peer, if peer == 1 { 1 } else { 4 }));
    let mut times = Vec::new();
    while times.len() < 5 {
        let sent = net.sent.len();
        net.step();
        for peer in net.sent[sent..].iter().map(|s| s.2).collect::<Vec<_>>() {
            if peer == 1 {
                times.push(net.now);
            }
            ask(
                &mut net,
                peer,
                if peer > 1 {
                    1
                } else if times.len() == 1 {
                    4
                } else {
                    0
                },
            );
        }
    }
    times[4] - times[0]
}

#[test]
fn a_fourth_ask_waits_up_to_five_cycles() {
    let longest = (0..=255).map(|seed| fourth(10, seed)).max().unwrap();
    played("the longest wait of a fourth ask at N = 10, over 256 seeds", &format!("{longest} ms"), "438 ms");
}

/// A holder with a rate has 13 lists, each announced by f other validators. Validator 1 asks for the last, and all
/// cheaters ask for the first at that time. After so many Fills the cheaters that still wait withdraw their asks, by
/// announcing the slot, and ask for the next of twelve. Gives the cheaters that are answered before validator 1.
fn ahead(n: usize, seed: u8, every: usize) -> usize {
    let (f, honest, mut waiting) = split(n);
    let rate = NonZeroU64::new(100 * (33 + (n - f).div_ceil(8) + (n - f) * PART) as u64);
    let mut net = Net::new(n, &[0], Settings { rate, ..Settings::default() }, seed);
    let lists: Vec<Bytes> =
        (1..=13).map(|view| list(n, &subject(Kind::Notarize, view, 7), &honest)).collect();
    let announced: Vec<Bytes> = lists.iter().map(|list| announce(n, list)).collect();
    lists.iter().for_each(|list| net.at(0, Ev::Engine(0, list.clone())));
    for (other, announcement) in honest[2..f + 2].iter().flat_map(|i| announced.iter().map(move |a| (*i, a)))
    {
        net.at(50, Ev::Cert(0, other, announcement.clone()));
    }
    (0..200).for_each(|_| net.step());
    net.at(200, Ev::Cert(0, 1, ask_all(n, &announced[12])));
    waiting.iter().for_each(|cheater| net.at(200, Ev::Cert(0, *cheater, ask_all(n, &announced[0]))));
    let (mut seen, mut at) = (0, 0);
    while net.sent.iter().all(|s| s.2 != 1) {
        net.step();
        if net.sent.len() > seen {
            waiting.retain(|cheater| net.sent[seen..].iter().all(|s| s.2 != *cheater));
            seen = net.sent.len();
            if seen % every == 0 && at < 11 {
                for cheater in &waiting {
                    net.at(net.now, Ev::Cert(0, *cheater, announced[at].clone()));
                    net.at(net.now, Ev::Cert(0, *cheater, ask_all(n, &announced[at + 1])));
                }
                at += 1;
            }
        }
    }
    assert!(net.sent.iter().all(|s| s.3 == FILL));
    net.sent.iter().take_while(|s| s.2 != 1).count()
}

#[test]
fn saved_asks_buy_new_tosses() {
    let wanted =
        [(25, 25, "3.8 of 8"), (25, 1, "5.2 of 8"), (100, 100, "15.8 of 33"), (100, 3, "24.0 of 33")];
    for (n, every, wanted) in wanted {
        let mean = (0..=255).map(|seed| 10 * ahead(n, seed, every)).sum::<usize>() / 256;
        let name = format!("cheaters ahead of an honest ask at N = {n}, a new toss after {every} Fills");
        played(&name, &format!("{}.{} of {}", mean / 10, mean % 10, (n - 1) / 3), wanted);
    }
}

/// All honest validators but 0 hold a list with the votes of all cheaters, which validator 0 lacks. While its first
/// asks are on their way, so many cheaters send it a false list, one after the other. Gives the lists that it draws.
fn early(n: usize, blocks: usize) -> usize {
    let (f, honest, cheaters) = split(n);
    let mut net = Net::new(n, &honest, Settings::default(), 1);
    let subject = subject(Kind::Notarize, 3, 7);
    let signers: Vec<Peer> = honest[1..f + 2].iter().chain(&cheaters).copied().collect();
    let list = list(n, &subject, &signers);
    for holder in &honest[1..] {
        net.at(0, Ev::Vote(0, *holder, vote(&subject, *holder, 0)));
        net.at(0, Ev::Engine(*holder, list.clone()));
    }
    let mut spoiled = list.to_vec();
    spoiled[list.len() - PART] ^= 1;
    for (k, cheater) in cheaters[..blocks].iter().enumerate() {
        net.at(76 + 6 * k as u64, Ev::Cert(0, *cheater, spoiled.clone().into()));
    }
    (0..1000).for_each(|_| net.step());
    assert_eq!(net.blocked.len(), blocks);
    tenths(&net, |_| true, |to| to == 0, (0, 1000))
}

#[test]
fn each_block_starts_one_more_round() {
    let wanted =
        [(25, 0, "0.9"), (25, 1, "2.8"), (25, 4, "7.5"), (100, 0, "0.9"), (100, 1, "2.9"), (100, 16, "32.5")];
    for (n, blocks, tenths) in wanted {
        let name = format!("an asker draws for one slot at N = {n}, with {blocks} false lists");
        played(&name, &lists(early(n, blocks)), &format!("{tenths} lists"));
    }
}
