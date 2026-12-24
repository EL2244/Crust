//! Cheaters against a chain: true relays under a toy engine that keeps rules P1 to P7 of
//! proofs/simplex-progress.md but for request (b), on the messages of the relay's own toy net. A view has one
//! block, named by its number. Votes and lists are checked at no cost, a list is taken up after 5 ms,
//! and a fetch takes two delays. The leader of view v is validator (v - 1) mod N. Cheaters send valid
//! votes and lists alone, and their messages arrive when they choose.
#![cfg(feature = "relay")]

#[path = "../../relay/tests/net/mod.rs"]
mod net;

use bytes::Bytes;
use chain_attacks::played;
use chain_relay::{
    Settings,
    core::{Action, Peer, Relay},
    wire::{self, Kind, Message, Slot},
};
use net::{LAYOUT, Node, PART, false_announce, list, ms, valid, vote};
use std::collections::{BTreeMap, BTreeSet};

const JUDGE: u64 = 5;
const GRACE: u64 = 25;

#[derive(Clone, Copy, PartialEq)]
enum Channel {
    /// Plain Simplex.
    Whole,
    Relay,
    /// The relay, where an announcement shows its sender to the engine as active.
    Heard,
}

#[derive(Clone, Copy)]
struct Timers {
    leader: u64,
    advance: u64,
    retry: u64,
    /// A leader that was not heard for this time is skipped, within N views of the newest finalization.
    skip: Option<u64>,
}

fn subject(kind: Kind, view: u64, parent: u64) -> Vec<u8> {
    let mut out = vec![kind as u8, 5];
    wire::write_varint(&mut out, view);
    if kind != Kind::Nullify {
        wire::write_varint(&mut out, parent);
        out.extend([7; 32]);
    }
    out
}

/// The slot, the parent view and the length of a subject.
fn read(bytes: &[u8]) -> (Slot, u64, usize) {
    let subject = wire::read_subject(bytes, 32).expect("a subject");
    let at = wire::read_varint(bytes, 2).expect("a view").1;
    let parent = if subject.slot.kind == Kind::Nullify { 0 } else { wire::read_varint(bytes, at).unwrap().0 };
    (subject.slot, parent, subject.len)
}

#[derive(Default)]
struct Engine {
    view: u64,
    entered: u64,
    finalized: u64,
    /// The parent view of each known proposal.
    proposals: BTreeMap<u64, u64>,
    blocks: BTreeSet<u64>,
    /// Blocks that are held with all below.
    whole: BTreeSet<u64>,
    lists: BTreeMap<Slot, Bytes>,
    certified: BTreeSet<u64>,
    cast: BTreeSet<Slot>,
    repeat: u64,
    votes: BTreeMap<Vec<u8>, BTreeSet<u32>>,
    heard: BTreeMap<Peer, u64>,
    asked: BTreeSet<(u8, u64)>,
    /// When it runs next, unless a message comes first.
    alarm: u64,
}

impl Engine {
    fn holds(&self, view: u64, kind: Kind) -> bool {
        self.lists.contains_key(&Slot { view, kind })
    }

    fn settled(&self, view: u64) -> bool {
        view == self.finalized || self.certified.contains(&view)
    }

    fn top(&self) -> u64 {
        self.finalized.max(self.certified.range(..self.view).next_back().copied().unwrap_or(0))
    }

    /// The first view between these two with no nullification.
    fn gap(&self, parent: u64, view: u64) -> Option<u64> {
        (parent + 1..view).find(|w| !self.holds(*w, Kind::Nullify))
    }

    /// The highest block at or below this one that is lacking.
    fn lacking(&self, mut block: u64, parents: &BTreeMap<u64, u64>) -> Option<u64> {
        while block > 0 && self.blocks.contains(&block) {
            block = if self.whole.contains(&block) { 0 } else { parents[&block] };
        }
        (block > 0).then_some(block)
    }
}

enum Ev {
    Vote(Peer, Peer, Bytes),
    Channel(Peer, Peer, Bytes),
    Take(Peer, Bytes),
    Block(Peer, u64),
}

struct Chain {
    n: usize,
    lat: u64,
    now: u64,
    timers: Timers,
    channel: Channel,
    live: Vec<Peer>,
    cheaters: Vec<Peer>,
    nodes: BTreeMap<Peer, (Engine, Node)>,
    queue: BTreeMap<(u64, u64), Ev>,
    count: u64,
    parents: BTreeMap<u64, u64>,
    /// The live signers whose votes the cheaters have seen.
    seen: BTreeMap<Vec<u8>, Vec<u32>>,
    /// Time, asker and holder of each ask.
    asks: Vec<(u64, Peer, Peer)>,
    /// Votes, blocks and answers between live validators are lost.
    lossy: bool,
    /// The engine keeps P9.
    repair: bool,
}

impl Chain {
    fn new(n: usize, cheaters: Vec<Peer>, lat: u64, timers: Timers, channel: Channel) -> Self {
        let live: Vec<Peer> = (0..n as Peer).filter(|i| !cheaters.contains(i)).collect();
        let node = |i: &Peer| {
            let relay = Relay::new(Settings::default(), LAYOUT, 5, n, Some(*i), 32, [*i as u8; 32]);
            (*i, (Engine { view: 1, ..Engine::default() }, relay))
        };
        let nodes = live.iter().map(node).collect();
        let (queue, parents, seen, asks) = Default::default();
        let (now, count, lossy, repair) = Default::default();
        Self {
            n,
            lat,
            now,
            timers,
            channel,
            live,
            cheaters,
            nodes,
            queue,
            count,
            parents,
            seen,
            asks,
            lossy,
            repair,
        }
    }

    fn quorum(&self) -> usize {
        self.n - (self.n - 1) / 3
    }

    fn leader(&self, view: u64) -> Peer {
        ((view - 1) % self.n as u64) as Peer
    }

    fn at(&mut self, time: u64, ev: Ev) {
        self.count += 1;
        self.queue.insert((time, self.count), ev);
    }

    fn lowest(&self) -> u64 {
        self.nodes.values().map(|node| node.0.view).min().unwrap()
    }

    /// A list of the cheaters' votes and live votes that they have seen, leaving out the first of these.
    fn form(&self, subject: &[u8], skip: usize) -> Option<Bytes> {
        let need = self.quorum() - self.cheaters.len();
        let seen = self.seen.get(subject)?.get(skip..skip + need)?;
        Some(list(self.n, subject, &[seen, &self.cheaters].concat()))
    }

    /// A cheater hands over a whole list.
    fn hand(&mut self, time: u64, to: &[Peer], list: &Bytes) {
        for peer in to {
            self.at(time, Ev::Channel(*peer, self.cheaters[0], list.clone()));
        }
    }

    fn cast(&mut self, me: Peer, kind: Kind, view: u64, parent: u64) {
        let (bytes, now) = (vote(&subject(kind, view, parent), me, 0), self.now);
        let node = self.nodes.get_mut(&me).unwrap();
        node.0.cast.insert(Slot { view, kind });
        node.1.vote(ms(now), me, &bytes);
        self.count_vote(me, me, &bytes);
        for to in (0..self.n as Peer).filter(|to| *to != me) {
            if !self.lossy || self.cheaters.contains(&to) {
                self.at(now + self.lat, Ev::Vote(to, me, bytes.clone()));
            }
        }
    }

    /// P2.
    fn send(&mut self, me: Peer, list: Bytes) {
        let now = self.now;
        if self.channel == Channel::Whole {
            for to in self.live.clone().into_iter().filter(|to| *to != me) {
                self.at(now + self.lat, Ev::Channel(to, me, list.clone()));
            }
        } else {
            assert!(self.nodes.get_mut(&me).unwrap().1.broadcast(ms(now), list));
        }
    }

    /// P6.
    fn count_vote(&mut self, me: Peer, from: Peer, bytes: &Bytes) {
        let ((slot, parent, len), quorum, n) = (read(bytes), self.quorum(), self.n);
        let leads = self.leader(slot.view) == from;
        let engine = &mut self.nodes.get_mut(&me).unwrap().0;
        engine.heard.insert(from, self.now);
        if slot.view <= engine.finalized || slot.view > engine.view + 1 {
            return;
        }
        if leads && slot.kind == Kind::Notarize {
            engine.proposals.entry(slot.view).or_insert(parent);
        }
        let signers = engine.votes.entry(bytes[..len].to_vec()).or_default();
        if signers.insert(from) && signers.len() == quorum {
            let signers: Vec<u32> = signers.iter().copied().collect();
            self.take(me, list(n, &bytes[..len], &signers));
        }
    }

    fn take(&mut self, me: Peer, list: Bytes) {
        assert!(valid(self.n, &list), "no validator is blocked");
        let (slot, parent, _) = read(&list);
        let engine = &mut self.nodes.get_mut(&me).unwrap().0;
        if slot.view <= engine.finalized || engine.lists.contains_key(&slot) {
            return;
        }
        engine.lists.insert(slot, list.clone());
        if slot.kind != Kind::Nullify {
            engine.proposals.insert(slot.view, parent);
        }
        if slot.kind == Kind::Finalize {
            engine.finalized = slot.view;
        }
        self.send(me, list);
        if slot.kind != Kind::Notarize {
            self.enter(me, slot.view + 1);
        }
    }

    /// P1, and the skip of P5.
    fn enter(&mut self, me: Peer, view: u64) {
        let (now, leader, quorum, n) = (self.now, self.leader(view), self.quorum(), self.n as u64);
        let engine = &mut self.nodes.get_mut(&me).unwrap().0;
        if view <= engine.view {
            return;
        }
        (engine.view, engine.entered) = (view, now);
        let Some(skip) = self.timers.skip else { return };
        let recent = |peer: &Peer| engine.heard.get(peer).is_some_and(|at| at + skip >= now);
        let active = engine.heard.keys().filter(|peer| **peer != me && recent(peer)).count();
        let silent = leader != me && !recent(&leader) && active + 1 >= quorum;
        if silent && view - engine.finalized <= n && !engine.proposals.contains_key(&view) {
            self.nullify(me);
        }
    }

    fn nullify(&mut self, me: Peer) {
        let engine = &mut self.nodes.get_mut(&me).unwrap().0;
        engine.repeat = self.now + self.timers.retry;
        let view = engine.view;
        self.cast(me, Kind::Nullify, view, 0);
    }

    /// P7, from any live validator that holds it now: 0 for a block, 1 for a certificate.
    fn fetch(&mut self, me: Peer, kind: u8, view: u64) {
        let found = |engine: &Engine| match kind {
            0 => engine.blocks.contains(&view).then(|| Ev::Block(me, view)),
            _ => [Kind::Nullify, Kind::Notarize]
                .iter()
                .find_map(|kind| engine.lists.get(&Slot { view, kind: *kind }))
                .map(|list| Ev::Take(me, list.clone())),
        };
        let Some(ev) = self.nodes.iter().filter(|node| *node.0 != me).find_map(|node| found(&node.1.0))
        else {
            return;
        };
        if !self.lossy && self.nodes.get_mut(&me).unwrap().0.asked.insert((kind, view)) {
            self.at(self.now + 2 * self.lat, ev);
        }
    }

    /// P1, P3, P4, P5, P7 and, under repair, P9.
    fn run(&mut self, me: Peer) {
        let (now, timers) = (self.now, self.timers);
        let engine = &self.nodes[&me].0;
        let above = Slot { view: engine.finalized, kind: Kind::Finalize };
        let open = |slot: &Slot| slot.kind != Kind::Nullify && !engine.whole.contains(&slot.view);
        let new = |slot: &Slot| slot.kind == Kind::Notarize && !engine.certified.contains(&slot.view);
        let held: Vec<Slot> =
            engine.lists.range(above..).map(|(s, _)| *s).filter(|s| open(s) || new(s)).collect();
        for Slot { view, kind } in held {
            let engine = &mut self.nodes.get_mut(&me).unwrap().0;
            let (lacking, parent) = (engine.lacking(view, &self.parents), engine.proposals[&view]);
            let ready = if self.repair { lacking.is_none() } else { lacking != Some(view) };
            if kind == Kind::Notarize && ready && engine.certified.insert(view) {
                if !engine.cast.contains(&Slot { view, kind: Kind::Nullify }) {
                    self.cast(me, Kind::Finalize, view, parent);
                }
                self.enter(me, view + 1);
            }
            match lacking {
                Some(block) => self.fetch(me, 0, block),
                None => drop(self.nodes.get_mut(&me).unwrap().0.whole.insert(view)),
            }
        }
        let engine = &self.nodes[&me].0;
        let (view, top) = (engine.view, engine.top());
        let voted = |kind| engine.cast.contains(&Slot { view, kind });
        let (nullified, notarized) = (voted(Kind::Nullify), voted(Kind::Notarize));
        let (proposal, gap) = (engine.proposals.get(&view).copied(), engine.gap(top, view));
        if nullified {
            if engine.repeat <= now {
                let kinds = [Kind::Finalize, Kind::Nullify, Kind::Notarize];
                let entry =
                    kinds.iter().find_map(|kind| engine.lists.get(&Slot { view: view - 1, kind: *kind }));
                if let Some(list) = entry.cloned() {
                    self.send(me, list);
                }
                self.nullify(me);
            }
        } else if now >= engine.entered + if proposal.is_some() { timers.advance } else { timers.leader } {
            self.nullify(me);
        } else if let Some(parent) = proposal {
            let ready = engine.settled(parent) && engine.gap(parent, view).is_none();
            if !notarized && ready && engine.lacking(view, &self.parents).is_none() {
                self.cast(me, Kind::Notarize, view, parent);
            }
        } else if self.leader(view) == me && gap.is_none() && engine.lacking(top, &self.parents).is_none() {
            self.parents.insert(view, top);
            self.nodes.get_mut(&me).unwrap().0.blocks.insert(view);
            let lossy = self.lossy;
            for to in self.live.clone().into_iter().filter(|to| *to != me && !lossy) {
                self.at(now + self.lat, Ev::Block(to, view));
            }
            self.cast(me, Kind::Notarize, view, top);
        }
        let engine = &self.nodes[&me].0;
        let none = |w: &u64| !engine.holds(*w, Kind::Notarize) && !engine.holds(*w, Kind::Nullify);
        let wanted: Vec<u64> =
            (if self.repair { engine.finalized } else { top } + 1..view).filter(none).collect();
        wanted.into_iter().for_each(|view| self.fetch(me, 1, view));
        let engine = &mut self.nodes.get_mut(&me).unwrap().0;
        let times =
            [engine.entered + timers.leader, engine.entered + timers.advance, engine.repeat, now + 20];
        engine.alarm =
            if engine.view > view { now } else { times.into_iter().filter(|t| *t > now).min().unwrap() };
    }

    fn step(&mut self) {
        let now = self.now;
        while let Some(entry) = self.queue.first_entry().filter(|entry| entry.key().0 <= now) {
            let ev = entry.remove();
            let (Ev::Vote(to, ..) | Ev::Channel(to, ..) | Ev::Take(to, _) | Ev::Block(to, _)) = ev;
            if let Some(node) = self.nodes.get_mut(&to) {
                node.0.alarm = now;
            }
            match ev {
                Ev::Vote(to, from, bytes) => match self.nodes.get_mut(&to) {
                    Some(node) => {
                        node.1.vote(ms(now), from, &bytes);
                        self.count_vote(to, from, &bytes);
                    }
                    None => {
                        let seen = self.seen.entry(bytes[..read(&bytes).2].to_vec()).or_default();
                        if !seen.contains(&from) {
                            seen.push(from);
                        }
                    }
                },
                Ev::Channel(to, from, bytes) => {
                    let node = self.nodes.get_mut(&to).unwrap();
                    if self.channel == Channel::Heard && bytes[0] == 0x80 {
                        node.0.heard.insert(from, now);
                    }
                    node.1.receive(ms(now), from, bytes);
                }
                Ev::Take(to, list) => self.take(to, list),
                Ev::Block(to, view) => {
                    self.nodes.get_mut(&to).unwrap().0.blocks.insert(view);
                }
            }
        }
        for me in self.live.clone() {
            if self.nodes[&me].0.alarm <= now {
                self.run(me);
            }
            let relay = &mut self.nodes.get_mut(&me).unwrap().1;
            if relay.wake().is_some_and(|wake| wake <= ms(now)) {
                relay.tick(ms(now));
            }
            for action in relay.take() {
                match action {
                    Action::Broadcast(bytes) => {
                        for to in self.live.clone().into_iter().filter(|to| *to != me) {
                            self.at(now + self.lat, Ev::Channel(to, me, bytes.clone()));
                        }
                    }
                    Action::Send(to, bytes) => {
                        if bytes[0] == 0x81 {
                            self.asks.push((now, me, to));
                        }
                        if self.nodes.contains_key(&to) && (bytes[0] == 0x81 || !self.lossy) {
                            self.at(now + self.lat, Ev::Channel(to, me, bytes));
                        }
                    }
                    Action::Deliver(from, list) => {
                        self.nodes.get_mut(&me).unwrap().0.heard.insert(from, now);
                        self.at(now + JUDGE, Ev::Take(me, list));
                    }
                    Action::Replay(from, bytes) => {
                        self.count_vote(me, from, &bytes);
                        self.nodes.get_mut(&me).unwrap().0.alarm = now;
                    }
                }
            }
        }
        self.now += 1;
    }

    fn until(&mut self, time: u64) {
        while self.now < time {
            self.step();
        }
    }

    /// Runs until the cheaters can form this list, or all live validators have left the view.
    fn await_list(&mut self, subject: &[u8]) -> Option<Bytes> {
        while self.form(subject, 0).is_none() && self.lowest() <= read(subject).0.view {
            self.step();
        }
        self.form(subject, 0).filter(|_| self.lowest() <= read(subject).0.view)
    }

    /// The blocks that are final at all live validators, by cheaters and by live leaders.
    fn outcome(&self) -> String {
        let mut block = self.nodes.values().map(|node| node.0.finalized).min().unwrap();
        let mut counts = [0, 0];
        while block > 0 {
            counts[usize::from(self.nodes.contains_key(&self.leader(block)))] += 1;
            block = self.parents[&block];
        }
        format!("final blocks: {} of cheaters, {} of live leaders", counts[0], counts[1])
    }
}

/// Three cheaters lead in a row, and the next leaders up to the next cheater are the victims. These know each
/// proposal and lack its block. They are handed two finalizations before they vote, and stay in the third view
/// while the others skip their turns.
fn unheard(n: usize, channel: Channel, skip: Option<u64>) -> String {
    let (f, rounds) = ((n - 1) / 3, 3);
    let (runs, mut cheaters, mut at) = (f / 3, Vec::new(), 0);
    assert_eq!(3 * runs, f);
    for run in 0..runs {
        cheaters.extend(at..at + 3);
        at += 3 + ((n - f + runs - 1 - run) / runs) as Peer;
    }
    let timers = Timers { leader: 1000, advance: 2000, retry: 500, skip };
    let mut chain = Chain::new(n, cheaters.clone(), 10, timers, channel);
    for first in (0..rounds * runs).map(|k| (k / runs * n) as u64 + u64::from(cheaters[3 * (k % runs)]) + 1) {
        let turns: Vec<u64> = (first + 3..).take_while(|v| !cheaters.contains(&chain.leader(*v))).collect();
        let victims: Vec<Peer> = turns.iter().map(|view| chain.leader(*view)).collect();
        let others: Vec<Peer> = chain.live.iter().filter(|i| !victims.contains(i)).copied().collect();
        let mut withheld = Vec::new();
        for view in first..first + 3 {
            while chain.lowest() < view {
                chain.step();
            }
            let (start, leader, all) = (chain.now, chain.leader(view), chain.live.clone());
            let parent = chain.nodes[&others[0]].0.top();
            chain.parents.insert(view, parent);
            let proposal = vote(&subject(Kind::Notarize, view, parent), leader, 0);
            for (to, from) in all.iter().flat_map(|to| cheaters.iter().map(move |from| (*to, *from))) {
                if from == leader && (view < first + 2 || victims.contains(&to)) {
                    chain.at(start, Ev::Vote(to, from, proposal.clone()));
                } else if view > 1 {
                    // An old vote shows the cheater as active.
                    chain.at(start, Ev::Vote(to, from, vote(&subject(Kind::Nullify, 1, 0), from, 0)));
                }
            }
            if view == first + 2 {
                chain.until(start + timers.advance - 300);
            } else {
                others.iter().for_each(|to| chain.at(start + timers.advance - 80, Ev::Block(*to, view)));
                for (kind, to) in [(Kind::Notarize, &others), (Kind::Finalize, &all)] {
                    if let Some(list) = chain.await_list(&subject(kind, view, parent)) {
                        chain.hand(chain.now, to, &list);
                    }
                }
            }
        }
        for view in first + 2..first + 3 + turns.len() as u64 {
            if let Some(list) = chain.await_list(&subject(Kind::Nullify, view, 0)) {
                chain.hand(chain.now, &others, &list);
                withheld.push(list);
            }
        }
        withheld.iter().for_each(|list| chain.hand(chain.now, &victims, list));
    }
    chain.until(chain.now + 100);
    chain.outcome()
}

/// The larger committees take minutes, so they are played for the files in variants/ alone.
fn sizes<T>(all: [T; 2]) -> impl Iterator<Item = T> {
    all.into_iter().take(if std::env::var_os("PLAY_REPORT").is_some() { 2 } else { 1 })
}

#[test]
fn leaders_that_are_not_heard_lose_their_turns() {
    for (n, cheaters, live) in sizes([(28, 18, 57), (100, 66, 201)]) {
        let name = |how| format!("three rounds of views at N = {n}, links of 10 ms, {how}");
        let line = |live| format!("final blocks: {cheaters} of cheaters, {live} of live leaders");
        played(&name("relay, skip after 5 s"), &unheard(n, Channel::Relay, Some(5000)), &line(live));
        played(&name("relay, no skip"), &unheard(n, Channel::Relay, None), &line(live));
        if n < 100 {
            played(
                &name("whole lists, skip after 5 s"),
                &unheard(n, Channel::Whole, Some(5000)),
                &line(live),
            );
            played(&name("announcements are heard"), &unheard(n, Channel::Heard, Some(5000)), &line(live));
        }
    }
}

/// The true announcement of a list, and an answer with all its parts.
fn offer(n: usize, list: &Bytes) -> (Bytes, Bytes) {
    let mut relay: Node = Relay::new(Settings::default(), LAYOUT, 5, n, Some(0), 32, [0; 32]);
    assert!(relay.broadcast(ms(0), list.clone()));
    let [Action::Broadcast(announce)] = &relay.take()[..] else { panic!("one announcement") };
    let (t, mut parts) = (n - (n - 1) / 3, Vec::new());
    wire::write_bits(&mut parts, &vec![true; t]);
    parts.extend(&list[list.len() - t * PART..]);
    (announce.clone(), Message::Fill { digest: announce.slice(1..33), parts: parts.into() }.encode())
}

/// The cheaters have the highest numbers. While links are bad, all views time out, and each live validator asks
/// all others for one list in vain, if marked. Then links are timely.
fn after_bad_links(n: usize, leader: u64, channel: Channel, marked: bool) -> Chain {
    let f = (n - 1) / 3;
    let timers = Timers { leader, advance: 2 * leader, retry: 500, skip: None };
    let mut chain = Chain::new(n, ((n - f) as Peer..n as Peer).collect(), 50, timers, channel);
    let live = chain.live.clone();
    chain.lossy = true;
    for (view, victim) in (1..).zip(&live) {
        let list = chain.await_list(&subject(Kind::Nullify, view, 0)).expect("votes");
        let others: Vec<Peer> = live.iter().filter(|i| *i != victim).copied().collect();
        chain.hand(chain.now, &others, &list);
        chain.asks.clear();
        let asked = |chain: &Chain, holder| chain.asks.iter().any(|a| (a.1, a.2) == (*victim, holder));
        while marked && !others.iter().all(|holder| asked(&chain, *holder)) {
            chain.until(chain.now + 50);
        }
        chain.until(chain.now + if marked { 250 } else { 0 });
        chain.hand(chain.now, &[*victim], &list);
        chain.until(chain.now + JUDGE + 1);
    }
    chain.lossy = false;
    chain
}

/// False offers keep each live leader out of its view, and a cheater hands it another list as the others time out.
/// In all other views a validator gets the nullification by the answer of a cheater, which so loses its mark.
/// Against turns, those who get this answer late get it just after their first ask by turn. It goes to a live
/// holder, whose answer comes too late to count, and so cheaters keep the oldest turns.
fn kept_out(n: usize, leader: u64, channel: Channel, marked: bool, turns: bool) -> String {
    let mut chain = after_bad_links(n, leader, channel, marked);
    let (live, cheaters, lat) = (chain.live.clone(), chain.cheaters.clone(), chain.lat);
    let (f, t, relay) = (cheaters.len(), live.len(), channel != Channel::Whole);
    // Members that enter a view late cast no vote in it, so that a false offer can name many votes that are lacking.
    let (idle, delay) = if turns { (f - 3, 376) } else { ((683 * t).div_ceil(1024) - f, 100) };
    // The turns of the victim whose answers could come in time.
    let in_time = if turns { (leader - 4 * lat - JUDGE) as usize / 200 - 1 } else { 0 };
    let (mut late, mut queue) = (Vec::new(), live.clone());
    let (mut burned, mut oldest): (BTreeMap<Peer, Vec<Peer>>, BTreeMap<Peer, Vec<Peer>>) = Default::default();
    for view in t as u64 + 1..=(if turns { 7 } else { 4 }) * n as u64 {
        let wanted = subject(Kind::Nullify, view, 0);
        let Some(list) = chain.await_list(&wanted) else { continue };
        let (now, victim, voters) = (chain.now, chain.leader(view + 1), chain.seen[&wanted].clone());
        let (announce, fill) = offer(n, &list);
        let silent = cheaters.iter().chain(live.iter().filter(|i| !voters.contains(i)));
        // The rounds ask those last whose lists lack more.
        let names =
            |skip| -> Vec<u32> { silent.clone().skip(skip).chain(&voters).take(t).copied().collect() };
        let lie = |liar: Peer, skip| false_announce(n, &wanted, &names(skip), liar);
        if late.is_empty() {
            late = voters[..idle].to_vec();
        }
        for to in live.iter().filter(|i| **i != victim) {
            let marked = burned.entry(*to).or_default();
            let server = marked.pop().unwrap_or(cheaters[0]);
            let clean: Vec<Peer> =
                cheaters.iter().filter(|c| **c != server && !marked.contains(c)).copied().collect();
            let wait = if !late.contains(to) {
                0
            } else if clean.len() < 3 {
                100
            } else {
                delay
            };
            if !relay {
                chain.hand(now + GRACE + 1 + wait, &[*to], &list);
                continue;
            }
            chain.at(now, Ev::Channel(*to, server, announce.clone()));
            chain.at(now + GRACE + 1 + wait, Ev::Channel(*to, server, fill.clone()));
            for liar in clean.iter().take(3).filter(|_| wait > 200) {
                chain.at(now + 210, Ev::Channel(*to, *liar, lie(*liar, 0)));
            }
        }
        let (entry, near) = (now + GRACE + 1 + JUDGE, [1, 2, 3].map(|k| chain.leader(view + k)));
        late = queue.iter().filter(|i| !near.contains(i) && !late.contains(*i)).take(idle).copied().collect();
        queue.sort_by_key(|i| late.contains(i));
        if live.contains(&victim) {
            let (start, order) = (entry + lat, oldest.entry(victim).or_insert(cheaters.clone()));
            for (k, liar) in order.iter().enumerate().filter(|_| relay) {
                chain.at(start, Ev::Channel(victim, *liar, lie(*liar, usize::from(turns && k >= in_time))));
            }
            let whole = entry + leader - lat - JUDGE + 2;
            chain.hand(whole, &[victim], &chain.form(&wanted, 1).expect("one more vote"));
            chain.until(whole);
            let asked: Vec<_> =
                chain.asks.iter().filter(|a| a.1 == victim && cheaters.contains(&a.2)).collect();
            order.sort_by_key(|liar| asked.iter().any(|a| a.2 == *liar && (a.0 - start) % 200 == 0));
            burned.insert(victim, asked.iter().map(|a| a.2).collect());
        }
        chain.until(entry + delay + 1);
        chain.asks.clear();
    }
    chain.outcome()
}

#[test]
fn clean_cheaters_keep_each_leader_out_of_its_view() {
    for (n, short, long, live) in sizes([(25, 1000, 1100, 51), (100, 3400, 3500, 201)]) {
        let name =
            |timer, how| format!("three rounds of views at N = {n}, leader's timer of {timer} ms, {how}");
        let line = |live| format!("final blocks: 0 of cheaters, {live} of live leaders");
        played(&name(short, "relay"), &kept_out(n, short, Channel::Relay, true, false), &line(live));
        played(&name(long, "relay"), &kept_out(n, long, Channel::Relay, true, false), &line(live));
        if n < 100 {
            played(&name(short, "no marks"), &kept_out(n, short, Channel::Relay, false, false), &line(live));
            played(
                &name(short, "whole lists"),
                &kept_out(n, short, Channel::Whole, false, false),
                &line(live),
            );
        }
    }
}

#[test]
fn cheaters_keep_the_oldest_turns() {
    for (n, timer) in sizes([(37, 1000), (64, 1600)]) {
        let name = format!("six rounds of views at N = {n}, leader's timer of {timer} ms, turns are spent");
        let none = "final blocks: 0 of cheaters, 0 of live leaders";
        played(&name, &kept_out(n, timer, Channel::Relay, true, true), none);
    }
}

/// Each view is notarized at once, with the votes of four cheaters, which one validator is not shown. False offers
/// hold its search until the holders have dropped the list. It leaves the view on the next notarization.
fn passed_over(n: usize, channel: Channel, marked: bool, repair: bool) -> String {
    let mut chain = after_bad_links(n, 1000, channel, marked);
    chain.repair = repair;
    let (live, cheaters, lat) = (chain.live.clone(), chain.cheaters.clone(), chain.lat);
    let first = live.len() as u64 + 1;
    if let Some(list) = chain.await_list(&subject(Kind::Nullify, first, 0)) {
        chain.hand(chain.now, &live, &list);
    }
    let (mut turn, mut liars): (usize, BTreeMap<Peer, Vec<Peer>>) = Default::default();
    for view in first + 1..=4 * n as u64 {
        while chain.nodes.values().all(|node| node.0.view < view) {
            chain.step();
        }
        let (now, leader) = (chain.now, chain.leader(view));
        let parent = chain.nodes.values().find(|node| node.0.view >= view).unwrap().0.top();
        turn += 1 + usize::from(live[(turn + 1) % live.len()] == chain.leader(view + 1));
        let victim = live[turn % live.len()];
        let wanted = subject(Kind::Notarize, view, parent);
        if cheaters.contains(&leader) {
            chain.parents.insert(view, parent);
            for to in &live {
                chain.at(now + lat, Ev::Vote(*to, leader, vote(&wanted, leader, 0)));
                // The victim sees the leader's vote, so one more gets no block in time, and two in the first view.
                let far = (turn + live.len() / 2) % (live.len() - 1);
                if *to != live[far] && (view > first + 1 || *to != live[far + 1]) {
                    chain.at(now + lat, Ev::Block(*to, view));
                }
            }
        }
        for to in live.iter().filter(|to| **to != victim) {
            for from in cheaters.iter().filter(|from| **from != leader).take(4) {
                chain.at(now + lat, Ev::Vote(*to, *from, vote(&wanted, *from, 0)));
            }
        }
        // The cheaters whose marks at the victim are oldest.
        let order = liars.entry(victim).or_insert(cheaters.clone());
        order.rotate_left(21);
        for liar in order[order.len() - 21..].iter().filter(|_| channel != Channel::Whole) {
            let other = subject(Kind::Notarize, view, parent + 1);
            chain.at(now + 3 * lat, Ev::Channel(victim, *liar, false_announce(n, &other, &live, *liar)));
        }
        chain.asks.clear();
    }
    let notarized = chain.nodes[&live[0]].0.certified.len();
    format!("{notarized} views certified by validator 0, {}", chain.outcome())
}

#[test]
fn a_notarization_that_one_validator_never_gets() {
    let name = |how| format!("three rounds of views at N = 64, each notarized at once, {how}");
    let line = |views, cheaters, live| {
        format!(
            "{views} views certified by validator 0, final blocks: {cheaters} of cheaters, {live} of live leaders"
        )
    };
    played(&name("relay"), &passed_over(64, Channel::Relay, true, false), &line(207, 0, 0));
    played(&name("relay and P9"), &passed_over(64, Channel::Relay, true, true), &line(211, 79, 129));
    played(&name("no marks"), &passed_over(64, Channel::Relay, false, false), &line(211, 79, 129));
    played(&name("whole lists"), &passed_over(64, Channel::Whole, false, false), &line(211, 80, 129));
}
