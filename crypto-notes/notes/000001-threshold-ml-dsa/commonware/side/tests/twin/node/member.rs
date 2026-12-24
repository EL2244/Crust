//! A member's side of short-lived keys: it approves final headers alone, within budgets.

use crate::alt::card::{Card, Terms, header_of};
use crate::alt::signer::{Ask, Short, Voter};
use crate::alt::view::{Budget, Io, View};
use crate::alt::wire::Message;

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
    /// A Reveal that waits for its header to be final here.
    held: Option<Message>,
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

impl<S: Short> Member<S> {
    pub fn new(me: usize, n: usize) -> Self {
        let line = || Line {
            runs: Vec::new(),
            offers: Default::default(),
            attempts: Default::default(),
            invite: None,
            openings: BTreeMap::new(),
        };
        Self { me, lines: (0..n).map(|_| line()).collect() }
    }

    /// The number of runs in memory.
    pub fn runs(&self) -> usize {
        self.lines.iter().map(|line| line.runs.len()).sum()
    }

    /// Ends the runs whose time is over.
    pub fn expire(&mut self, view: &View, now: u64) {
        for line in &mut self.lines {
            line.runs.retain(|run| {
                now < run.born + view.config.life
                    && run.opened.as_ref().is_none_or(|(terms, _)| terms.generation >= view.oldest())
            });
        }
    }

    /// Serves what waited for the chain.
    pub fn advance(&mut self, view: &View, short: &S, voter: &impl Voter, io: &mut Io) {
        for from in 0..self.lines.len() {
            if let Some((serial, slot)) = self.lines[from].invite.take() {
                self.offer(view, short, from, serial, slot, io);
            }
            let held: Vec<_> = self.lines[from].runs.iter_mut().filter_map(|run| run.held.take()).collect();
            for request in held {
                if let Message::Request { serial, round, height, body } = request {
                    self.request(view, short, voter, from, serial, round, height, body, io);
                }
            }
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
        io: &mut Io,
    ) {
        let line = &mut self.lines[from];
        line.runs.retain(|run| run.serial == serial || keep.contains(&run.serial));
        match line.runs.iter_mut().find(|run| run.serial == serial) {
            Some(run) => repeat(run, from, 0, io),
            None => self.offer(view, short, from, serial, slot, io),
        }
    }

    fn offer(&mut self, view: &View, short: &S, from: usize, serial: u64, slot: u64, io: &mut Io) {
        let line = &mut self.lines[from];
        if slot > view.slot(from) {
            line.invite = Some((serial, slot));
            return;
        }
        if slot + 1 < view.slot(from) || !line.offers[(slot % 2) as usize].take(slot, view.config.offers) {
            return io.send([from], Message::Refuse { serial, round: 0 });
        }
        let (state, body) = short.offer(self.me, &io.seed());
        let reply = Message::Reply { serial, round: 0, vouch: None, body };
        io.send([from], reply.clone());
        if line.runs.len() >= view.config.runs {
            line.runs.remove(0);
        }
        line.runs.push(Run {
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
        io: &mut Io,
    ) {
        let me = self.me;
        let line = &mut self.lines[from];
        let Some(run) = line.runs.iter_mut().find(|run| run.serial == serial) else {
            return io.send([from], Message::Refuse { serial, round });
        };
        if round <= run.round || round == u64::MAX {
            return repeat(run, from, round, io);
        }
        let mut opened = None;
        let mut finish = false;
        let mut bound = false;
        let approved = match short.ask(&body) {
            Some(Ask::Open { signers, terms }) => {
                let sized = signers.len() == view.signers && signers.contains(&from) && signers.contains(&me);
                opened = Terms::decode(terms).filter(|terms| view.admits(from, terms)).map(|t| (t, signers));
                sized && opened.is_some() && run.opened.is_none()
            }
            Some(Ask::Finish) => {
                finish = true;
                true
            }
            Some(Ask::Reveal { message }) => {
                let covered = run
                    .opened
                    .as_ref()
                    .is_some_and(|(terms, _)| terms.cover(view.n, view.config.slots, height, &view.domain));
                if covered && height > view.top && header_of(message).is_some() {
                    run.held = Some(Message::Request { serial, round, height, body });
                    return;
                }
                bound = true;
                let slot = height / view.n as u64;
                covered
                    && approves(view, height, message)
                    && line.attempts[(slot % 2) as usize].take(slot, view.config.attempts)
            }
            Some(Ask::Answer) => true,
            None => false,
        };
        let served = if approved { short.serve(&mut run.state, &body, &io.seed()) } else { None };
        let Some(body) = served else {
            return io.send([from], Message::Refuse { serial, round });
        };
        if opened.is_some() {
            run.opened = opened;
        }
        let vouch = if finish { vouch(view, short, voter, run) } else { None };
        if finish && vouch.is_none() {
            return io.send([from], Message::Refuse { serial, round });
        }
        run.round = round;
        run.repeats = 0;
        run.revealed = None;
        run.bound = bound;
        run.tested.clear();
        run.reply = Message::Reply { serial, round, vouch, body: body.clone() };
        io.send([from], run.reply.clone());
        if let (true, true, Some((_, signers))) = (bound, view.config.direct, &run.opened) {
            io.send(signers.clone(), Message::Opening { coordinator: from as u64, round, body });
        }
    }

    /// Takes an opening that a signer sent directly, and answers once all have passed their test.
    pub fn opening(
        &mut self,
        short: &S,
        from: usize,
        coordinator: u64,
        round: u64,
        body: Vec<u8>,
        io: &mut Io,
    ) {
        let Some(line) = usize::try_from(coordinator).ok().and_then(|j| self.lines.get_mut(j)) else {
            return;
        };
        if body.len() > OPENING {
            return;
        }
        line.openings.insert(from, (round, body));
        let Some(run) = line.runs.iter_mut().find(|run| run.bound && run.round == round) else {
            return;
        };
        let Some((_, signers)) = &run.opened else {
            return;
        };
        // One opening of each signer is tested.
        for (place, signer) in signers.iter().enumerate() {
            if !run.tested.contains_key(signer)
                && line.openings.get(signer).is_some_and(|(at, _)| *at == round)
                && let Some((_, opening)) = line.openings.remove(signer)
            {
                let passed = short.accepts(&run.state, place, &opening);
                run.tested.insert(*signer, passed.then_some(opening));
            }
        }
        let openings: Vec<_> = signers.iter().filter_map(|i| run.tested.get(i).cloned().flatten()).collect();
        if openings.len() < signers.len() {
            return;
        }
        run.bound = false;
        if let Some(body) = short.serve(&mut run.state, &short.answer(&openings), &io.seed()) {
            let reply = Message::Reply { serial: run.serial, round: round + 1, vouch: None, body };
            run.revealed = Some((std::mem::replace(&mut run.reply, reply), run.repeats));
            run.round = round + 1;
            run.repeats = 0;
            io.send([coordinator as usize], run.reply.clone());
        }
    }
}

/// The approval rule: the message names a header that this node holds as final.
fn approves(view: &View, height: u64, message: &[u8]) -> bool {
    header_of(message).is_some_and(|header| view.holds(height, &header))
}

/// The member's vouch on the key that its run has formed.
fn vouch<S: Short>(view: &View, short: &S, voter: &impl Voter, run: &Run<S>) -> Option<Vec<u8>> {
    let (terms, signers) = run.opened.clone()?;
    let card = Card { terms, members: view.n, signers, key: short.key(&run.state)? };
    voter.sign(&short.vouch(&card))
}

fn repeat<S: Short>(run: &mut Run<S>, to: usize, round: u64, io: &mut Io) {
    let (reply, repeats) = match &mut run.revealed {
        _ if round == run.round => (&run.reply, &mut run.repeats),
        Some((reply, repeats)) if round == run.round - 1 => (&*reply, repeats),
        _ => return,
    };
    if *repeats < REPEATS {
        *repeats += 1;
        io.send([to], reply.clone());
    } else {
        io.send([to], Message::Refuse { serial: run.serial, round });
    }
}
