//! A member's side of short-lived keys: it approves final headers alone, within budgets.

use crate::card::{Card, Terms, header_of};
use crate::signer::{Ask, Coins, Short, Voter};
use crate::view::{Budget, Io, View};
use crate::wire::Message;

use std::collections::BTreeMap;

/// How often a reply is sent again.
const REPEATS: u32 = 2;
/// The longest opening that is kept.
const OPENING: usize = 128;

struct Run<S: Short> {
    serial: u64,
    born: u64,
    state: S::Run,
    opened: Option<(Terms, Vec<usize>)>,
    round: u64,
    reply: Message,
    repeats: u32,
    /// The reply to the Reveal and its repeats, once the Answer has followed unasked.
    revealed: Option<(Message, u32)>,
    /// Whether the last step was a Reveal.
    bound: bool,
    /// The direct openings that were tested since then, by signer, with those that passed.
    tested: BTreeMap<usize, Option<Vec<u8>>>,
    /// A Reveal that waits for its header to be final here, with its round and height.
    held: Option<(u64, u64, Vec<u8>)>,
}

/// What a member keeps for one coordinator.
struct Line<S: Short> {
    runs: Vec<Run<S>>,
    /// The offers and the attempts in the two newest slots, by parity of the slot.
    offers: [Budget; 2],
    attempts: [Budget; 2],
    /// An invitation that waits for its slot.
    invite: Option<(u64, u64)>,
    /// The newest opening that each member sent directly and that waits for its test, with its round.
    openings: BTreeMap<usize, (u64, Vec<u8>)>,
}

pub struct Member<S: Short> {
    me: usize,
    lines: Vec<Line<S>>,
}

/// What a member does with a request.
enum Verdict {
    /// It waits for the chain.
    Hold,
    Refuse,
    /// The run serves it. An Open brings terms and signers, a Finish a vouch, and a Reveal binds the nonce.
    Serve {
        opened: Option<(Terms, Vec<usize>)>,
        finish: bool,
        bound: bool,
    },
}

impl<S: Short> Member<S> {
    pub fn new(me: usize, n: usize) -> Self {
        let mut lines = Vec::new();
        for _ in 0..n {
            lines.push(Line::new());
        }
        Self { me, lines }
    }

    /// The number of runs in memory.
    pub fn runs(&self) -> usize {
        let mut count = 0;
        for j in 0..self.lines.len() {
            count += self.lines[j].runs.len();
        }
        count
    }

    /// Ends the runs whose time is over.
    pub fn expire(&mut self, view: &View, now: u64) {
        for j in 0..self.lines.len() {
            self.lines[j].runs.retain(|run| run.lives(view, now));
        }
    }

    /// Serves what waited for the chain.
    pub fn advance(&mut self, view: &View, short: &S, voter: &impl Voter, io: &mut Io<impl Coins>) {
        for from in 0..self.lines.len() {
            self.lines[from].advance(view, short, voter, self.me, from, io);
        }
    }

    pub fn invite(
        &mut self,
        view: &View,
        short: &S,
        from: usize,
        serial: u64,
        slot: u64,
        keep: &[u64],
        io: &mut Io<impl Coins>,
    ) {
        self.lines[from].invite(view, short, self.me, from, serial, slot, keep, io);
    }

    pub fn request(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        from: usize,
        serial: u64,
        round: u64,
        height: u64,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        self.lines[from].request(view, short, voter, self.me, from, serial, round, height, body, io);
    }

    /// Takes an opening that a signer sent directly, and answers once all have passed their test.
    pub fn opening(
        &mut self,
        short: &S,
        from: usize,
        coordinator: u64,
        round: u64,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        if coordinator < self.lines.len() as u64 && body.len() <= OPENING {
            let to = coordinator as usize;
            self.lines[to].opening(short, from, to, round, body, io);
        }
    }
}

impl<S: Short> Line<S> {
    fn new() -> Self {
        Self {
            runs: Vec::new(),
            offers: [Budget::default(); 2],
            attempts: [Budget::default(); 2],
            invite: None,
            openings: BTreeMap::new(),
        }
    }

    /// The first run with this name.
    fn named(&self, serial: u64) -> Option<usize> {
        let mut found = None;
        let mut at = self.runs.len();
        while at > 0 {
            at -= 1;
            if self.runs[at].serial == serial {
                found = Some(at);
            }
        }
        found
    }

    /// The first run that has served a Reveal in this round.
    fn bound_in(&self, round: u64) -> Option<usize> {
        let mut found = None;
        let mut at = self.runs.len();
        while at > 0 {
            at -= 1;
            if self.runs[at].bound && self.runs[at].round == round {
                found = Some(at);
            }
        }
        found
    }

    fn advance(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        me: usize,
        from: usize,
        io: &mut Io<impl Coins>,
    ) {
        if let Some((serial, slot)) = self.invite.take() {
            self.offer(view, short, me, from, serial, slot, io);
        }
        for at in 0..self.runs.len() {
            self.resume(view, short, voter, me, from, at, io);
        }
    }

    /// Reads the Reveal again that the run at `at` holds.
    fn resume(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        me: usize,
        from: usize,
        at: usize,
        io: &mut Io<impl Coins>,
    ) {
        if let Some((round, height, body)) = self.runs[at].held.take() {
            let serial = self.runs[at].serial;
            self.request(view, short, voter, me, from, serial, round, height, body, io);
        }
    }

    fn invite(
        &mut self,
        view: &View,
        short: &S,
        me: usize,
        from: usize,
        serial: u64,
        slot: u64,
        keep: &[u64],
        io: &mut Io<impl Coins>,
    ) {
        self.runs.retain(|run| run.serial == serial || keep.contains(&run.serial));
        match self.named(serial) {
            Some(at) => self.runs[at].repeat(from, 0, io),
            None => self.offer(view, short, me, from, serial, slot, io),
        }
    }

    fn offer(
        &mut self,
        view: &View,
        short: &S,
        me: usize,
        from: usize,
        serial: u64,
        slot: u64,
        io: &mut Io<impl Coins>,
    ) {
        if slot > view.slot(from) {
            self.invite = Some((serial, slot));
            return;
        }
        if slot + 1 < view.slot(from) || !by_parity(&mut self.offers, slot, view.config.offers) {
            return io.send(&[from], Message::Refuse { serial, round: 0 });
        }
        let (state, body) = short.offer(me, &io.seed());
        let reply = Message::Reply { serial, round: 0, vouch: None, body };
        io.send(&[from], reply.clone());
        if self.runs.len() >= view.config.runs {
            self.runs.remove(0);
        }
        self.runs.push(Run {
            serial,
            born: io.now,
            state,
            opened: None,
            round: 0,
            reply,
            repeats: 0,
            revealed: None,
            bound: false,
            tested: BTreeMap::new(),
            held: None,
        });
    }

    fn request(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        me: usize,
        from: usize,
        serial: u64,
        round: u64,
        height: u64,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        let Some(at) = self.named(serial) else {
            return io.send(&[from], Message::Refuse { serial, round });
        };
        if round <= self.runs[at].round || round == u64::MAX {
            return self.runs[at].repeat(from, round, io);
        }
        match self.judge(view, short.ask(&body), me, from, at, height) {
            Verdict::Hold => self.runs[at].held = Some((round, height, body)),
            Verdict::Refuse => io.send(&[from], Message::Refuse { serial, round }),
            Verdict::Serve { opened, finish, bound } => {
                self.runs[at].serve(view, short, voter, from, round, &body, opened, finish, bound, io);
            }
        }
    }

    /// The approval of a request to the run at `at`.
    fn judge(
        &mut self,
        view: &View,
        ask: Option<Ask>,
        me: usize,
        from: usize,
        at: usize,
        height: u64,
    ) -> Verdict {
        match ask {
            Some(Ask::Open { signers, terms }) => match Terms::decode(&terms) {
                Some(terms)
                    if view.admits(from, &terms)
                        && signers.len() == view.signers
                        && signers.contains(&from)
                        && signers.contains(&me)
                        && self.runs[at].opened.is_none() =>
                {
                    Verdict::Serve { opened: Some((terms, signers)), finish: false, bound: false }
                }
                _ => Verdict::Refuse,
            },
            Some(Ask::Finish) => Verdict::Serve { opened: None, finish: true, bound: false },
            Some(Ask::Reveal { message }) => self.attempt(view, at, height, &message),
            Some(Ask::Answer) => Verdict::Serve { opened: None, finish: false, bound: false },
            None => Verdict::Refuse,
        }
    }

    /// The approval of a Reveal.
    fn attempt(&mut self, view: &View, at: usize, height: u64, message: &[u8]) -> Verdict {
        if !self.runs[at].covers(view, height) {
            return Verdict::Refuse;
        }
        if early(view, height, message) {
            return Verdict::Hold;
        }
        let slot = height / view.n as u64;
        if approves(view, height, message) && by_parity(&mut self.attempts, slot, view.config.attempts) {
            Verdict::Serve { opened: None, finish: false, bound: true }
        } else {
            Verdict::Refuse
        }
    }

    fn opening(
        &mut self,
        short: &S,
        from: usize,
        coordinator: usize,
        round: u64,
        body: Vec<u8>,
        io: &mut Io<impl Coins>,
    ) {
        self.openings.insert(from, (round, body));
        let Some(at) = self.bound_in(round) else {
            return;
        };
        let signers = match &self.runs[at].opened {
            Some(opened) => opened.1.clone(),
            None => return,
        };
        for place in 0..signers.len() {
            self.test(short, at, place, signers[place], round);
        }
        self.runs[at].answer(short, &signers, coordinator, round, io);
    }

    fn has_opening(&self, signer: usize, round: u64) -> bool {
        match self.openings.get(&signer) {
            Some(held) => held.0 == round,
            None => false,
        }
    }

    /// One opening of each signer is tested.
    fn test(&mut self, short: &S, at: usize, place: usize, signer: usize, round: u64) {
        if self.has_opening(signer, round)
            && !self.runs[at].tested.contains_key(&signer)
            && let Some((_, opening)) = self.openings.remove(&signer)
        {
            let passed = short.accepts(&self.runs[at].state, place, &opening);
            self.runs[at].tested.insert(signer, passed.then_some(opening));
        }
    }
}

impl<S: Short> Run<S> {
    fn lives(&self, view: &View, now: u64) -> bool {
        now < self.born + view.config.life
            && match &self.opened {
                Some(opened) => opened.0.generation >= view.oldest(),
                None => true,
            }
    }

    fn covers(&self, view: &View, height: u64) -> bool {
        match &self.opened {
            Some(opened) => opened.0.cover(view.n, view.config.slots, height, &view.domain),
            None => false,
        }
    }

    fn serve(
        &mut self,
        view: &View,
        short: &S,
        voter: &impl Voter,
        from: usize,
        round: u64,
        request: &[u8],
        opened: Option<(Terms, Vec<usize>)>,
        finish: bool,
        bound: bool,
        io: &mut Io<impl Coins>,
    ) {
        let serial = self.serial;
        let Some(body) = short.serve(&mut self.state, request, &io.seed()) else {
            return io.send(&[from], Message::Refuse { serial, round });
        };
        if opened.is_some() {
            self.opened = opened;
        }
        let vouch = if finish { self.vouch(view, short, voter) } else { None };
        if vouch.is_some() == finish {
            self.reply(view, from, round, vouch, body, bound, io);
        } else {
            io.send(&[from], Message::Refuse { serial, round });
        }
    }

    /// Keeps and sends the reply to a request that was served.
    fn reply(
        &mut self,
        view: &View,
        from: usize,
        round: u64,
        vouch: Option<Vec<u8>>,
        body: Vec<u8>,
        bound: bool,
        io: &mut Io<impl Coins>,
    ) {
        self.round = round;
        self.repeats = 0;
        self.revealed = None;
        self.bound = bound;
        self.tested.clear();
        self.reply = Message::Reply { serial: self.serial, round, vouch, body: body.clone() };
        io.send(&[from], self.reply.clone());
        if bound
            && view.config.direct
            && let Some(opened) = &self.opened
        {
            io.send(&opened.1, Message::Opening { coordinator: from as u64, round, body });
        }
    }

    /// The member's vouch on the key that its run has formed.
    fn vouch(&self, view: &View, short: &S, voter: &impl Voter) -> Option<Vec<u8>> {
        let opened = self.opened.as_ref()?;
        let key = short.key(&self.state)?;
        let card = Card { terms: opened.0.clone(), members: view.n, signers: opened.1.clone(), key };
        voter.sign(&short.vouch(&card))
    }

    /// The openings of `signers` that have passed.
    fn passed(&self, signers: &[usize]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for place in 0..signers.len() {
            if let Some(Some(opening)) = self.tested.get(&signers[place]) {
                out.push(opening.clone());
            }
        }
        out
    }

    fn answer(&mut self, short: &S, signers: &[usize], to: usize, round: u64, io: &mut Io<impl Coins>) {
        let openings = self.passed(signers);
        if openings.len() < signers.len() {
            return;
        }
        self.bound = false;
        if let Some(body) = short.serve(&mut self.state, &short.answer(&openings), &io.seed()) {
            let reply = Message::Reply { serial: self.serial, round: round + 1, vouch: None, body };
            self.revealed = Some((std::mem::replace(&mut self.reply, reply), self.repeats));
            self.round = round + 1;
            self.repeats = 0;
            io.send(&[to], self.reply.clone());
        }
    }

    fn repeat(&mut self, to: usize, round: u64, io: &mut Io<impl Coins>) {
        if round == self.round {
            self.repeats = again(&self.reply, self.repeats, to, self.serial, round, io);
        } else if let Some((reply, repeats)) = self.revealed.take() {
            let due = round == self.round - 1;
            let repeats = if due { again(&reply, repeats, to, self.serial, round, io) } else { repeats };
            self.revealed = Some((reply, repeats));
        }
    }
}

/// Takes a unit from the budget of this slot.
fn by_parity(budgets: &mut [Budget], slot: u64, full: u32) -> bool {
    budgets[(slot % 2) as usize].take(slot, full)
}

/// Whether the message names a header of a height that is not final here yet.
fn early(view: &View, height: u64, message: &[u8]) -> bool {
    height > view.top && header_of(message).is_some()
}

/// The approval rule: the message names a header that this node holds as final.
fn approves(view: &View, height: u64, message: &[u8]) -> bool {
    match header_of(message) {
        Some(header) => view.holds(height, &header),
        None => false,
    }
}

/// Sends a reply again, or a refusal once it has been sent often enough, and gives the new count.
fn again(reply: &Message, repeats: u32, to: usize, serial: u64, round: u64, io: &mut Io<impl Coins>) -> u32 {
    if repeats < REPEATS {
        io.send(&[to], reply.clone());
        repeats + 1
    } else {
        io.send(&[to], Message::Refuse { serial, round });
        repeats
    }
}
