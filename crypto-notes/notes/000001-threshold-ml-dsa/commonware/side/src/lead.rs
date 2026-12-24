//! A coordinator's side of short-lived keys: it picks sets, drives rounds and leaves sets that fail.

use crate::card::{self, Card, Terms, coordinator, on_header};
use crate::signer::{Ask, Coins, Short, Step, Voter};
use crate::view::{Budget, Io, View, by_key, first, sooner};
use crate::wire::Message;
use chain_core::{Digest, bytes::same, list};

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
    /// The offer of each member.
    offers: Vec<Option<Offer>>,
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

/// The members of `order` in an order that is drawn afresh.
fn shuffled(order: &[usize], io: &mut Io<impl Coins>) -> Vec<usize> {
    let mut pairs = Vec::new();
    for i in 0..order.len() {
        let lot = if order.len() > 1 { io.serial() } else { 0 };
        pairs.push((lot, order[i]));
    }
    by_key(pairs)
}

/// No reply from any of `count` signers.
fn blank(count: usize) -> Vec<Option<Vec<u8>>> {
    vec![None; count]
}

/// The replies, once all are in.
fn whole(replies: &[Option<Vec<u8>>]) -> Option<Vec<Vec<u8>>> {
    let mut out = Vec::new();
    for place in 0..replies.len() {
        if let Some(reply) = &replies[place] {
            out.push(reply.clone());
        }
    }
    if out.len() == replies.len() { Some(out) } else { None }
}

impl<S: Short> Lead<S> {
    pub fn new(me: usize, n: usize, io: &mut Io<impl Coins>) -> Self {
        let order = shuffled(&first(n), io);
        let mut offers = Vec::new();
        for _ in 0..n {
            offers.push(None);
        }
        Self {
            me,
            keys: Vec::new(),
            offers,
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
        let mut pairs = Vec::new();
        for at in 0..self.order.len() {
            let i = self.order[at];
            if !self.barred[i] {
                pairs.push((u64::from(i != self.me) << 32 | u64::from(self.strikes[i]), i));
            }
        }
        by_key(pairs)
    }

    /// Whether a key of this node has this card.
    pub fn leads(&self, card: &Digest) -> bool {
        let mut found = false;
        for at in 0..self.keys.len() {
            if let Some(own) = &self.keys[at].card {
                found |= same(own, card);
            }
        }
        found
    }

    /// The members that sent false replies.
    pub fn barred(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..self.barred.len() {
            if self.barred[i] {
                out.push(i);
            }
        }
        out
    }

    /// The next time at which something is late.
    pub fn deadline(&self) -> Option<u64> {
        sooner(self.next_round(), self.next_offer())
    }

    fn next_round(&self) -> Option<u64> {
        let mut next = None;
        for at in 0..self.keys.len() {
            if let Some(round) = &self.keys[at].round {
                next = sooner(next, Some(round.deadline));
            }
        }
        next
    }

    fn next_offer(&self) -> Option<u64> {
        let mut next = None;
        for i in 0..self.offers.len() {
            if let Some(offer) = &self.offers[i]
                && offer.body.is_none()
            {
                next = sooner(next, Some(offer.deadline));
            }
        }
        next
    }

    /// Takes a final header.
    pub fn finalized(&mut self, view: &View, height: u64, header: Digest) {
        if coordinator(view.n, height) == self.me {
            self.due = Some((height, header));
            self.tried = 0;
        }
        let oldest = view.oldest();
        self.keys.retain(|key| key.terms.generation >= oldest);
    }

    fn strike(&mut self, member: usize) {
        if member != self.me {
            self.strikes[member] = self.strikes[member].saturating_add(1);
        }
    }

    fn strike_all(&mut self, members: &[usize]) {
        for at in 0..members.len() {
            self.strike(members[at]);
        }
    }

    fn bar(&mut self, members: &[usize]) {
        for at in 0..members.len() {
            self.barred[members[at]] = members[at] != self.me;
        }
        let barred = &self.barred;
        self.keys.retain(|key| key.clear_of(barred));
    }

    /// The first key in which `from` has the run `serial`, and its place there.
    fn find(&self, from: usize, serial: u64) -> Option<(usize, usize)> {
        let mut found = None;
        let mut at = self.keys.len();
        while at > 0 {
            at -= 1;
            if let Some(place) = self.keys[at].place_of(from)
                && self.keys[at].serials[place] == serial
            {
                found = Some((at, place));
            }
        }
        found
    }

    /// Whether the invitation `serial` to `member` waits for its offer.
    fn invites(&self, member: usize, serial: u64) -> bool {
        match &self.offers[member] {
            Some(offer) => offer.serial == serial && offer.body.is_none(),
            None => false,
        }
    }

    /// A member has no such run or does not serve the request, so the key has ended.
    pub fn refused(&mut self, from: usize, serial: u64, round: u64) {
        if round == 0 && self.invites(from, serial) {
            self.offers[from] = None;
            self.strike(from);
        }
        if let Some((at, _)) = self.find(from, serial)
            && self.keys[at].runs(round)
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
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        if round == 0 {
            self.offered(from, serial, body);
            return None;
        }
        let (at, place) = self.find(from, serial)?;
        if self.keys[at].take(place, round, vouch, body) {
            self.advance(view, short, voter, at, io)
        } else {
            None
        }
    }

    fn offered(&mut self, from: usize, serial: u64, body: Vec<u8>) {
        if let Some(offer) = &mut self.offers[from]
            && offer.serial == serial
        {
            if offer.body.is_none() {
                offer.body = Some(body);
            }
            offer.late = false;
        }
    }

    /// Takes the steps that the replies in hand allow.
    fn advance(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        at: usize,
        io: &mut Io<impl Coins>,
    ) -> Option<Made> {
        let mut made = None;
        let mut more = true;
        while more {
            (made, more) = self.step(view, short, voter, at, io);
        }
        made
    }

    /// One step, if all replies are in, and whether a new round has begun.
    fn step(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        at: usize,
        io: &mut Io<impl Coins>,
    ) -> (Option<Made>, bool) {
        let Some((height, step)) = self.keys[at].step(short) else {
            return (None, false);
        };
        match step {
            Step::Send(request) => {
                self.send(view, short, at, height, request, io);
                (None, true)
            }
            Step::Ready => (self.certify(view, short, voter, at), false),
            Step::Signed(signature) => (self.signed(at, signature), false),
            Step::Missed => {
                self.missed(view, at, io);
                (None, false)
            }
            Step::Blamed(members) => {
                self.keys.remove(at);
                self.bar(&members);
                (None, false)
            }
        }
    }

    fn signed(&mut self, at: usize, signature: Vec<u8>) -> Option<Made> {
        let (height, header) = self.keys[at].job.take()?;
        self.keys[at].attempts = 0;
        let card = self.keys[at].card?;
        if let Some((due, _)) = self.due
            && due <= height
        {
            self.due = None;
        }
        Some(Made::Signed { height, header, card, signature })
    }

    fn missed(&mut self, view: &View, at: usize, io: &mut Io<impl Coins>) {
        self.keys[at].job = None;
        if self.keys[at].attempts >= view.config.attempts {
            // Some signer spoils attempts unseen: the next sets are drawn afresh.
            let key = self.keys.remove(at);
            self.strike_all(&key.signers);
            self.order = shuffled(&self.order, io);
        }
    }

    /// Tests the vouches on a key that is formed.
    fn certify(&mut self, view: &View, short: &S, voter: &impl Voter, at: usize) -> Option<Made> {
        let key = &self.keys[at];
        let public = short.public(&key.state)?;
        let card =
            Card { terms: key.terms.clone(), members: view.n, signers: key.signers.clone(), key: public };
        let (body, card) = (short.vouch(&card), card.encode()?);
        let digest = card::digest(&card);
        let false_vouches = key.false_vouches(voter, &body);
        if !false_vouches.is_empty() {
            self.keys.remove(at);
            self.bar(&false_vouches);
            return None;
        }
        self.keys[at].card = Some(digest);
        let vouches = self.keys[at].listed(view.n)?;
        self.keys[at].vouches = Vec::new();
        Some(Made::Card { card, vouches })
    }

    fn send(
        &mut self,
        view: &View,
        short: &S,
        at: usize,
        height: u64,
        request: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        // An Answer takes the number after its Reveal's, which members use when they answer unasked.
        let answer = matches!(short.ask(&request), Some(Ask::Answer));
        self.rounds += 2;
        let number = if answer { self.keys[at].number + 1 } else { self.rounds };
        self.keys[at].open(view, number, height, request, answer && view.config.direct, io);
    }

    /// Gives strikes for what is late, starts attempts and makes keys.
    pub fn plan(&mut self, view: &View, short: &S, io: &mut Io<impl Coins>) {
        let now = io.now;
        self.keys.retain(|key| now < key.retires);
        self.lapse(view, now);
        self.expire(view);
        self.punish(view, io);
        let mut more = true;
        while more {
            more = self.attempt(view, short, io);
        }
        if let Some(generation) = self.lacking(view, now) {
            self.form(view, short, generation, io);
        }
    }

    /// Drops the offers that are too old for a new key.
    fn lapse(&mut self, view: &View, now: u64) {
        for i in 0..self.offers.len() {
            if let Some(offer) = &self.offers[i]
                && now >= offer.born + view.config.life / 10
            {
                self.offers[i] = None;
            }
        }
    }

    /// Drops an own offer of another slot, so that a slot opens no more keys than this node has invitations for it.
    fn expire(&mut self, view: &View) {
        let slot = view.slot(self.me);
        if let Some(offer) = &self.offers[self.me]
            && offer.slot != slot
        {
            self.offers[self.me] = None;
        }
    }

    /// The first generation that is due and has no fresh key.
    fn lacking(&self, view: &View, now: u64) -> Option<u64> {
        let next = view.next_slot(self.me);
        let from = match self.due {
            Some((height, _)) => height,
            None => next,
        };
        let last = view.generation(next + view.config.ahead * view.n as u64);
        let last = last.min(view.generation(view.top + 1) + 1);
        let mut generation = view.generation(from);
        while generation <= last && self.has_fresh(view, generation, now) {
            generation += 1;
        }
        if generation <= last { Some(generation) } else { None }
    }

    fn has_fresh(&self, view: &View, generation: u64, now: u64) -> bool {
        let mut found = false;
        for at in 0..self.keys.len() {
            let key = &self.keys[at];
            found |=
                key.terms.generation == generation && !key.late && now + view.config.life / 10 < key.retires;
        }
        found
    }

    /// The runs of `member` in the keys at hand.
    fn kept(&self, member: usize) -> Vec<u64> {
        let mut out = Vec::new();
        for at in 0..self.keys.len() {
            if let Some(place) = self.keys[at].place_of(member) {
                out.push(self.keys[at].serials[place]);
            }
        }
        out
    }

    fn punish(&mut self, view: &View, io: &mut Io<impl Coins>) {
        for member in 0..self.offers.len() {
            self.remind(member, io);
        }
        self.hurry(view, io);
        // Members keep a bounded number of runs: the oldest late keys go first.
        while self.keys.len() + 2 > view.config.runs {
            let at = self.first_late();
            self.keys.remove(at);
        }
    }

    fn overdue(&self, member: usize, now: u64) -> bool {
        match &self.offers[member] {
            Some(offer) => offer.body.is_none() && now >= offer.deadline,
            None => false,
        }
    }

    /// Invites a member again whose offer is late.
    fn remind(&mut self, member: usize, io: &mut Io<impl Coins>) {
        if !self.overdue(member, io.now) {
            return;
        }
        let keep = self.kept(member);
        let mut first = false;
        if let Some(offer) = &mut self.offers[member] {
            first = !offer.late;
            offer.late = true;
            offer.wait = offer.wait.saturating_mul(2);
            offer.deadline = io.now + offer.wait;
            io.send(&[member], Message::Invite { serial: offer.serial, slot: offer.slot, keep });
        }
        if first {
            self.strike(member);
        }
    }

    fn hurry(&mut self, view: &View, io: &mut Io<impl Coins>) {
        for at in 0..self.keys.len() {
            let late = self.keys[at].hurry(view, io);
            self.strike_all(&late);
        }
    }

    /// The place of the first late key, or else 0.
    fn first_late(&self) -> usize {
        let mut found = 0;
        let mut at = self.keys.len();
        while at > 0 {
            at -= 1;
            if self.keys[at].late {
                found = at;
            }
        }
        found
    }

    /// Whether a key that is not late works on this header.
    fn works_on(&self, height: u64, header: &Digest) -> bool {
        let mut found = false;
        for at in 0..self.keys.len() {
            found |= self.keys[at].works_on(height, header);
        }
        found
    }

    /// The strikes of the signers of the key at `at`.
    fn strikes_of(&self, at: usize) -> u64 {
        let mut sum = 0;
        for place in 0..self.keys[at].signers.len() {
            sum += u64::from(self.strikes[self.keys[at].signers[place]]);
        }
        sum
    }

    /// The first of the idle keys of this generation with the fewest strikes.
    fn best(&self, generation: u64) -> Option<usize> {
        let (mut best, mut least) = (None, 0);
        for at in 0..self.keys.len() {
            if self.keys[at].idle_in(generation) {
                let strikes = self.strikes_of(at);
                if best.is_none() || strikes < least {
                    (best, least) = (Some(at), strikes);
                }
            }
        }
        best
    }

    /// Starts an attempt on the header that is due, on the idle key with the fewest strikes. It is true if
    /// that key was spent, so that another is tried.
    fn attempt(&mut self, view: &View, short: &S, io: &mut Io<impl Coins>) -> bool {
        let Some((height, header)) = self.due else {
            return false;
        };
        if !view.holds(height, &header) {
            self.due = None;
            return false;
        }
        if self.tried >= view.config.attempts || self.works_on(height, &header) {
            return false;
        }
        let Some(at) = self.best(view.generation(height)) else {
            return false;
        };
        match short.sign(&mut self.keys[at].state, &on_header(&header), &io.seed()) {
            Some(request) => {
                self.keys[at].job = self.due;
                self.keys[at].attempts = self.keys[at].attempts.saturating_add(1);
                self.tried += 1;
                self.send(view, short, at, height, request, io);
                false
            }
            None => {
                self.keys.remove(at);
                true
            }
        }
    }

    /// Whether a late round waits for `member`.
    fn blocks(&self, member: usize) -> bool {
        let mut found = false;
        for at in 0..self.keys.len() {
            found |= self.keys[at].late && self.keys[at].waits_for(member);
        }
        found
    }

    /// Whether `member` has an offer that is not late, or may be invited.
    fn usable(&mut self, view: &View, member: usize, slot: u64) -> bool {
        match &self.offers[member] {
            Some(offer) => !offer.late,
            None => self.invited[member].has(slot, view.config.offers),
        }
    }

    /// The best members that can take part in a new key.
    fn choose(&mut self, view: &View, slot: u64) -> Vec<usize> {
        let ranked = self.ranked();
        let mut chosen = Vec::new();
        for at in 0..ranked.len() {
            let member = ranked[at];
            if self.usable(view, member, slot) && !self.blocks(member) && chosen.len() < view.signers {
                chosen.push(member);
            }
        }
        chosen
    }

    fn invite(&mut self, view: &View, member: usize, slot: u64, io: &mut Io<impl Coins>) {
        self.invited[member].take(slot, view.config.offers);
        let serial = io.serial();
        let keep = self.kept(member);
        let wait = view.config.wait;
        self.offers[member] = Some(Offer {
            serial,
            slot,
            born: io.now,
            body: None,
            deadline: io.now + wait,
            wait,
            late: false,
        });
        io.send(&[member], Message::Invite { serial, slot, keep });
    }

    /// The time of the oldest offer of `chosen`, once all are in.
    fn gathered(&self, chosen: &[usize]) -> Option<u64> {
        let (mut all, mut born) = (true, None);
        for at in 0..chosen.len() {
            match &self.offers[chosen[at]] {
                Some(offer) if offer.body.is_some() => born = sooner(born, Some(offer.born)),
                _ => all = false,
            }
        }
        if all { born } else { None }
    }

    /// Takes the offers of `chosen` out, as names of runs and bytes.
    fn collect(&mut self, chosen: &[usize]) -> (Vec<u64>, Vec<Vec<u8>>) {
        let (mut serials, mut offers) = (Vec::new(), Vec::new());
        for at in 0..chosen.len() {
            if let Some(offer) = self.offers[chosen[at]].take() {
                serials.push(offer.serial);
                offers.push(offer.body.unwrap_or_default());
            }
        }
        (serials, offers)
    }

    /// Gathers offers from the best members, and opens a key once it has them all.
    fn form(&mut self, view: &View, short: &S, generation: u64, io: &mut Io<impl Coins>) {
        let slot = view.slot(self.me);
        let mut chosen = self.choose(view, slot);
        if chosen.len() < view.signers || chosen[0] != self.me {
            return;
        }
        chosen.sort_unstable();
        for at in 0..chosen.len() {
            if self.offers[chosen[at]].is_none() {
                self.invite(view, chosen[at], slot, io);
            }
        }
        if let Some(born) = self.gathered(&chosen) {
            self.open(view, short, generation, chosen, born + view.config.life / 10 * 9, io);
        }
    }

    fn open(
        &mut self,
        view: &View,
        short: &S,
        generation: u64,
        chosen: Vec<usize>,
        retires: u64,
        io: &mut Io<impl Coins>,
    ) {
        let (serials, offers) = self.collect(&chosen);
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
                    early: blank(count),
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
    fn place_of(&self, member: usize) -> Option<usize> {
        let mut found = None;
        let mut place = self.signers.len();
        while place > 0 {
            place -= 1;
            if self.signers[place] == member {
                found = Some(place);
            }
        }
        found
    }

    /// Whether no signer is barred.
    fn clear_of(&self, barred: &[bool]) -> bool {
        let mut clear = true;
        for place in 0..self.signers.len() {
            clear &= !barred[self.signers[place]];
        }
        clear
    }

    /// Whether the round in hand has this number.
    fn runs(&self, number: u64) -> bool {
        match &self.round {
            Some(round) => round.number == number,
            None => false,
        }
    }

    fn works_on(&self, height: u64, header: &Digest) -> bool {
        match &self.job {
            Some(job) => job.0 == height && same(&job.1, header) && !self.late,
            None => false,
        }
    }

    fn idle_in(&self, generation: u64) -> bool {
        self.round.is_none() && self.card.is_some() && self.terms.generation == generation
    }

    fn waits_for(&self, member: usize) -> bool {
        match (self.place_of(member), &self.round) {
            (Some(place), Some(round)) => round.replies[place].is_none(),
            _ => false,
        }
    }

    /// Takes a reply. It is true if the round in hand has gained it.
    fn take(&mut self, place: usize, round: u64, vouch: Option<Vec<u8>>, body: Vec<u8>) -> bool {
        let Some(waiting) = &mut self.round else {
            return false;
        };
        if round == waiting.number + 1 {
            self.early[place] = Some(body);
            return false;
        }
        if round != waiting.number || waiting.replies[place].is_some() {
            return false;
        }
        waiting.replies[place] = Some(body);
        if self.card.is_none() {
            self.vouches[place] = vouch.unwrap_or_default();
        }
        true
    }

    /// Ends the round in hand once all replies are in, and gives its height with the next step.
    fn step(&mut self, short: &S) -> Option<(u64, Step)> {
        let round = self.round.as_ref()?;
        let (height, replies) = (round.height, whole(&round.replies)?);
        let step = short.step(&mut self.state, &replies);
        self.round = None;
        self.late = false;
        Some((height, step))
    }

    /// The signers whose vouches fail.
    fn false_vouches(&self, voter: &impl Voter, body: &[u8]) -> Vec<usize> {
        let mut out = Vec::new();
        for place in 0..self.signers.len().min(self.vouches.len()) {
            if !voter.verify(self.signers[place], body, &self.vouches[place]) {
                out.push(self.signers[place]);
            }
        }
        out
    }

    /// The vouches as a list over `n` members.
    fn listed(&self, n: usize) -> Option<Vec<u8>> {
        let mut out = list::encode_head(n, &self.signers)?;
        for place in 0..self.vouches.len() {
            out.extend_from_slice(&self.vouches[place]);
        }
        Some(out)
    }

    /// Begins a round. A request that is `held` is not sent yet, and takes the replies that came early.
    fn open(
        &mut self,
        view: &View,
        number: u64,
        height: u64,
        request: Vec<u8>,
        held: bool,
        io: &mut Io<impl Coins>,
    ) {
        let wait = if held { view.config.wait / 2 } else { view.config.wait };
        let early = std::mem::replace(&mut self.early, blank(self.signers.len()));
        let replies = if held { early } else { blank(self.signers.len()) };
        let round = Round { number, height, request, replies, deadline: io.now + wait, wait, held };
        if !held {
            round.ask(&self.signers, &self.serials, io);
        }
        self.number = number;
        self.round = Some(round);
    }

    /// Asks again in a round that is past its deadline, and gives the signers that have become late.
    fn hurry(&mut self, view: &View, io: &mut Io<impl Coins>) -> Vec<usize> {
        let Some(round) = &mut self.round else {
            return Vec::new();
        };
        if io.now < round.deadline {
            return Vec::new();
        }
        let late = if round.held || self.late { Vec::new() } else { round.missing(&self.signers) };
        self.late |= !round.held;
        round.wait = if round.held { view.config.wait } else { round.wait.saturating_mul(2) };
        round.held = false;
        round.deadline = io.now + round.wait;
        round.ask(&self.signers, &self.serials, io);
        late
    }
}

impl Round {
    /// The signers that have not replied.
    fn missing(&self, signers: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        for place in 0..signers.len() {
            if self.replies[place].is_none() {
                out.push(signers[place]);
            }
        }
        out
    }

    /// Sends the request to the signers that have not replied.
    fn ask(&self, signers: &[usize], serials: &[u64], io: &mut Io<impl Coins>) {
        for place in 0..signers.len() {
            if self.replies[place].is_none() {
                let (serial, round, height) = (serials[place], self.number, self.height);
                let body = self.request.clone();
                io.send(&[signers[place]], Message::Request { serial, round, height, body });
            }
        }
    }
}
