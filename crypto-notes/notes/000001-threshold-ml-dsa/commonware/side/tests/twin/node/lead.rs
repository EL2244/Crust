//! A coordinator's side of short-lived keys: it picks sets, drives rounds and leaves sets that fail.

use crate::alt::card::{self, Card, Terms, coordinator, on_header};
use crate::alt::signer::{Ask, Short, Step, Voter};
use crate::alt::view::{Budget, Io, View};
use crate::alt::wire::Message;
use chain_core::{Digest, list};
use std::collections::BTreeMap;

/// What the coordinator has made.
pub enum Made {
    /// A card with its vouches.
    Card { card: Vec<u8>, vouches: Vec<u8> },
    /// A signature on a final header.
    Signed { height: u64, header: Digest, card: Digest, signature: Vec<u8> },
}

/// A run that was asked for and belongs to no key yet.
struct Offer {
    serial: u64,
    slot: u64,
    born: u64,
    body: Option<Vec<u8>>,
    deadline: u64,
    wait: u64,
    late: bool,
}

/// A round that waits for replies.
struct Round {
    number: u64,
    height: u64,
    request: Vec<u8>,
    replies: Vec<Option<Vec<u8>>>,
    deadline: u64,
    wait: u64,
    /// Whether the request has not been sent, since members can form it themselves.
    held: bool,
}

struct Key<S: Short> {
    terms: Terms,
    signers: Vec<usize>,
    serials: Vec<u64>,
    state: S::Lead,
    round: Option<Round>,
    /// Replies to the round after the one in hand.
    early: Vec<Option<Vec<u8>>>,
    vouches: Vec<Vec<u8>>,
    card: Option<Digest>,
    job: Option<(u64, Digest)>,
    attempts: u32,
    /// Whether the round in hand has passed its deadline.
    late: bool,
    /// The number of the newest round.
    number: u64,
    /// The time at which the key retires, before its signers drop their runs.
    retires: u64,
}

pub struct Lead<S: Short> {
    me: usize,
    keys: Vec<Key<S>>,
    offers: BTreeMap<usize, Offer>,
    invited: Vec<Budget>,
    strikes: Vec<u32>,
    barred: Vec<bool>,
    /// The order among members with equal strikes, drawn at random.
    order: Vec<usize>,
    due: Option<(u64, Digest)>,
    /// Attempts on the header that is due.
    tried: u32,
    rounds: u64,
}

impl<S: Short> Lead<S> {
    pub fn new(me: usize, n: usize, io: &mut Io) -> Self {
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_cached_key(|_| io.serial());
        Self {
            me,
            keys: Vec::new(),
            offers: BTreeMap::new(),
            invited: vec![Budget::default(); n],
            strikes: vec![0; n],
            barred: vec![false; n],
            order,
            due: None,
            tried: 0,
            // Numbers of rounds start at random, so that none comes back after a restart.
            rounds: io.serial() >> 2 << 1,
        }
    }

    /// The members that are not barred: this node, then those with the fewest strikes.
    fn ranked(&self) -> Vec<usize> {
        let mut all: Vec<usize> = self.order.iter().copied().filter(|i| !self.barred[*i]).collect();
        all.sort_by_key(|i| (*i != self.me, self.strikes[*i]));
        all
    }

    /// Whether a key of this node has this card.
    pub fn leads(&self, card: &Digest) -> bool {
        self.keys.iter().any(|key| key.card == Some(*card))
    }

    /// The members that sent false replies.
    pub fn barred(&self) -> Vec<usize> {
        (0..self.barred.len()).filter(|i| self.barred[*i]).collect()
    }

    /// The next time at which something is late.
    pub fn deadline(&self) -> Option<u64> {
        let rounds = self.keys.iter().filter_map(|key| Some(key.round.as_ref()?.deadline));
        let offers = self.offers.values().filter(|o| o.body.is_none()).map(|o| o.deadline);
        rounds.chain(offers).min()
    }

    /// Takes a final header.
    pub fn finalized(&mut self, view: &View, height: u64, header: Digest) {
        if coordinator(view.n, height) == self.me {
            self.due = Some((height, header));
            self.tried = 0;
        }
        self.keys.retain(|key| key.terms.generation >= view.oldest());
    }

    fn strike(&mut self, member: usize) {
        if member != self.me {
            self.strikes[member] = self.strikes[member].saturating_add(1);
        }
    }

    fn bar(&mut self, members: &[usize]) {
        for member in members {
            self.barred[*member] = *member != self.me;
        }
        let barred = &self.barred;
        self.keys.retain(|key| key.signers.iter().all(|i| !barred[*i]));
    }

    fn find(&self, from: usize, serial: u64) -> Option<(usize, usize)> {
        self.keys.iter().enumerate().find_map(|(at, key)| {
            let place = key.signers.iter().position(|i| *i == from)?;
            (key.serials[place] == serial).then_some((at, place))
        })
    }

    /// A member has no such run or does not serve the request, so the key has ended.
    pub fn refused(&mut self, from: usize, serial: u64, round: u64) {
        if round == 0 && self.offers.get(&from).is_some_and(|o| o.serial == serial && o.body.is_none()) {
            self.offers.remove(&from);
            self.strike(from);
        }
        if let Some((at, _)) = self.find(from, serial)
            && self.keys[at].round.as_ref().is_some_and(|r| r.number == round)
        {
            self.keys.remove(at);
            self.strike(from);
        }
    }

    pub fn reply(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        from: usize,
        serial: u64,
        round: u64,
        vouch: Option<Vec<u8>>,
        body: Vec<u8>,
        io: &mut Io,
    ) -> Option<Made> {
        if round == 0 {
            let offer = self.offers.get_mut(&from).filter(|offer| offer.serial == serial)?;
            offer.body.get_or_insert(body);
            offer.late = false;
            return None;
        }
        let (at, place) = self.find(from, serial)?;
        let key = &mut self.keys[at];
        let waiting = key.round.as_mut()?;
        if round == waiting.number + 1 {
            key.early[place] = Some(body);
            return None;
        }
        if round != waiting.number || waiting.replies[place].is_some() {
            return None;
        }
        waiting.replies[place] = Some(body);
        if key.card.is_none() {
            key.vouches[place] = vouch.unwrap_or_default();
        }
        self.advance(view, short, voter, at, io)
    }

    /// Takes the steps that the replies in hand allow.
    fn advance(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        at: usize,
        io: &mut Io,
    ) -> Option<Made> {
        loop {
            let key = &mut self.keys[at];
            let replies: Option<Vec<Vec<u8>>> = key.round.as_ref()?.replies.iter().cloned().collect();
            let step = short.step(&mut key.state, &replies?);
            let height = key.round.take()?.height;
            key.late = false;
            match step {
                Step::Send(request) => self.send(view, short, at, height, request, io),
                Step::Ready => return self.certify(view, short, voter, at),
                Step::Signed(signature) => {
                    let (height, header) = key.job.take()?;
                    key.attempts = 0;
                    let card = key.card?;
                    self.due = self.due.filter(|(due, _)| *due > height);
                    return Some(Made::Signed { height, header, card, signature });
                }
                Step::Missed => {
                    key.job = None;
                    if key.attempts >= view.config.attempts {
                        // Some signer spoils attempts unseen: the next sets are drawn afresh.
                        let key = self.keys.remove(at);
                        key.signers.iter().for_each(|i| self.strike(*i));
                        self.order.sort_by_cached_key(|_| io.serial());
                    }
                    return None;
                }
                Step::Blamed(members) => {
                    self.keys.remove(at);
                    self.bar(&members);
                    return None;
                }
            }
        }
    }

    /// Tests the vouches on a key that is formed.
    fn certify(&mut self, view: &View, short: &S, voter: &impl Voter, at: usize) -> Option<Made> {
        let key = &mut self.keys[at];
        let public = short.public(&key.state)?;
        let card =
            Card { terms: key.terms.clone(), members: view.n, signers: key.signers.clone(), key: public };
        let (body, card) = (short.vouch(&card), card.encode()?);
        let digest = card::digest(&card);
        let pairs = key.signers.iter().zip(&key.vouches);
        let false_vouches: Vec<usize> =
            pairs.filter(|(i, vouch)| !voter.verify(**i, &body, vouch)).map(|(i, _)| *i).collect();
        if !false_vouches.is_empty() {
            self.keys.remove(at);
            self.bar(&false_vouches);
            return None;
        }
        key.card = Some(digest);
        let vouches = [list::encode_head(view.n, &key.signers)?, key.vouches.concat()].concat();
        key.vouches.clear();
        Some(Made::Card { card, vouches })
    }

    fn send(&mut self, view: &View, short: &S, at: usize, height: u64, request: Vec<u8>, io: &mut Io) {
        let key = &mut self.keys[at];
        // An Answer takes the number after its Reveal's, which members use when they answer unasked.
        let answer = matches!(short.ask(&request), Some(Ask::Answer));
        self.rounds += 2;
        key.number = if answer { key.number + 1 } else { self.rounds };
        let (number, held) = (key.number, answer && view.config.direct);
        let wait = if held { view.config.wait / 2 } else { view.config.wait };
        let replies = std::mem::replace(&mut key.early, vec![None; key.signers.len()]);
        let replies = if held { replies } else { vec![None; key.signers.len()] };
        let round = Round { number, height, request, replies, deadline: io.now + wait, wait, held };
        if !held {
            round.ask(&key.signers, &key.serials, io);
        }
        key.round = Some(round);
    }

    /// Gives strikes for what is late, starts attempts and makes keys.
    pub fn plan(&mut self, view: &View, short: &S, io: &mut Io) {
        self.keys.retain(|key| io.now < key.retires);
        self.offers.retain(|_, offer| io.now < offer.born + view.config.life / 10);
        self.offers.retain(|member, offer| *member != self.me || offer.slot == view.slot(self.me));
        self.punish(view, io);
        self.attempt(view, short, io);
        let next = view.next_slot(self.me);
        let first = view.generation(self.due.map_or(next, |(height, _)| height));
        let last = view.generation(next + view.config.ahead * view.n as u64);
        let last = last.min(view.generation(view.top + 1) + 1);
        let fresh = |key: &Key<S>| !key.late && io.now + view.config.life / 10 < key.retires;
        let lacks = |g: &u64| !self.keys.iter().any(|key| key.terms.generation == *g && fresh(key));
        if let Some(generation) = (first..=last).find(lacks) {
            self.form(view, short, generation, io);
        }
    }

    fn punish(&mut self, view: &View, io: &mut Io) {
        let mut late = Vec::new();
        for (member, offer) in &mut self.offers {
            if offer.body.is_none() && io.now >= offer.deadline {
                late.extend((!offer.late).then_some(*member));
                offer.late = true;
                offer.wait = offer.wait.saturating_mul(2);
                offer.deadline = io.now + offer.wait;
                let keep = self.keys.iter().filter_map(|key| key.serial_of(*member)).collect();
                io.send([*member], Message::Invite { serial: offer.serial, slot: offer.slot, keep });
            }
        }
        for key in &mut self.keys {
            let Some(round) = key.round.as_mut().filter(|round| io.now >= round.deadline) else {
                continue;
            };
            if !round.held && !key.late {
                key.late = true;
                late.extend(
                    key.signers.iter().zip(&round.replies).filter(|(_, r)| r.is_none()).map(|(i, _)| *i),
                );
            }
            round.wait = if round.held { view.config.wait } else { round.wait.saturating_mul(2) };
            round.held = false;
            round.deadline = io.now + round.wait;
            round.ask(&key.signers, &key.serials, io);
        }
        late.into_iter().for_each(|member| self.strike(member));
        // Members keep a bounded number of runs: the oldest late keys go first.
        while self.keys.len() + 2 > view.config.runs {
            let at = self.keys.iter().position(|key| key.late).unwrap_or(0);
            self.keys.remove(at);
        }
    }

    /// Starts an attempt on the header that is due, on the idle key with the fewest strikes.
    fn attempt(&mut self, view: &View, short: &S, io: &mut Io) {
        self.due = self.due.filter(|(height, header)| view.holds(*height, header));
        let Some((height, header)) = self.due else {
            return;
        };
        if self.tried >= view.config.attempts || self.keys.iter().any(|key| key.job == self.due && !key.late)
        {
            return;
        }
        let fits = |key: &Key<S>| {
            key.round.is_none() && key.card.is_some() && key.terms.generation == view.generation(height)
        };
        let strikes = |key: &Key<S>| key.signers.iter().map(|i| u64::from(self.strikes[*i])).sum::<u64>();
        let best =
            self.keys.iter().enumerate().filter(|(_, key)| fits(key)).min_by_key(|(_, key)| strikes(key));
        let Some(at) = best.map(|(at, _)| at) else {
            return;
        };
        let key = &mut self.keys[at];
        match short.sign(&mut key.state, &on_header(&header), &io.seed()) {
            Some(request) => {
                key.job = self.due;
                key.attempts += 1;
                self.tried += 1;
                self.send(view, short, at, height, request, io);
            }
            None => {
                self.keys.remove(at);
                self.attempt(view, short, io);
            }
        }
    }

    /// Gathers offers from the best members, and opens a key once it has them all.
    fn form(&mut self, view: &View, short: &S, generation: u64, io: &mut Io) {
        let slot = view.slot(self.me);
        let mut chosen = Vec::new();
        for member in self.ranked() {
            let usable = match self.offers.get(&member) {
                Some(offer) => !offer.late,
                None => self.invited[member].has(slot, view.config.offers),
            };
            let blocks = self.keys.iter().any(|key| key.late && key.waits_for(member));
            if usable && !blocks && chosen.len() < view.signers {
                chosen.push(member);
            }
        }
        if chosen.len() < view.signers || chosen[0] != self.me {
            return;
        }
        chosen.sort_unstable();
        for member in &chosen {
            if !self.offers.contains_key(member) {
                self.invited[*member].take(slot, view.config.offers);
                let serial = io.serial();
                let keep = self.keys.iter().filter_map(|key| key.serial_of(*member)).collect();
                let wait = view.config.wait;
                let offer = Offer {
                    serial,
                    slot,
                    born: io.now,
                    body: None,
                    deadline: io.now + wait,
                    wait,
                    late: false,
                };
                self.offers.insert(*member, offer);
                io.send([*member], Message::Invite { serial, slot, keep });
            }
        }
        if chosen.iter().any(|member| self.offers[member].body.is_none()) {
            return;
        }
        let born = chosen.iter().map(|member| self.offers[member].born).min().unwrap_or(io.now);
        let retires = born + view.config.life / 10 * 9;
        let taken = chosen.iter().filter_map(|member| self.offers.remove(member));
        let (serials, offers): (Vec<u64>, Vec<Vec<u8>>) =
            taken.map(|offer| (offer.serial, offer.body.unwrap_or_default())).unzip();
        let terms = Terms { domain: view.domain, coordinator: self.me, generation };
        match short.lead(&chosen, &terms.encode(), &offers, &io.seed()) {
            Ok((state, request)) => {
                let count = chosen.len();
                self.keys.push(Key {
                    terms,
                    signers: chosen,
                    serials,
                    state,
                    round: None,
                    early: vec![None; count],
                    vouches: vec![Vec::new(); count],
                    card: None,
                    job: None,
                    attempts: 0,
                    late: false,
                    number: 0,
                    retires,
                });
                self.send(view, short, self.keys.len() - 1, 0, request, io);
            }
            Err(members) => self.bar(&members),
        }
    }
}

impl<S: Short> Key<S> {
    fn serial_of(&self, member: usize) -> Option<u64> {
        Some(self.serials[self.signers.iter().position(|i| *i == member)?])
    }

    fn waits_for(&self, member: usize) -> bool {
        let place = self.signers.iter().position(|i| *i == member);
        place.zip(self.round.as_ref()).is_some_and(|(place, round)| round.replies[place].is_none())
    }
}

impl Round {
    /// Sends the request to the signers that have not replied.
    fn ask(&self, signers: &[usize], serials: &[u64], io: &mut Io) {
        for (place, signer) in signers.iter().enumerate().filter(|(place, _)| self.replies[*place].is_none())
        {
            let (serial, round, height) = (serials[place], self.number, self.height);
            io.send([*signer], Message::Request { serial, round, height, body: self.request.clone() });
        }
    }
}
