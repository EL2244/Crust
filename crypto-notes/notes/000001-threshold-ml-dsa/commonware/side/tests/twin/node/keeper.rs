//! Batches of cards and the jobs of the root key: what is approved, who coordinates it, and when.

use crate::alt::card::{self, ENROL, endorsement, on_batch, on_turn, statement};
use crate::alt::engine::{Done, Work};
use crate::alt::signer::{Job, Progress, Root, Upkeep, Voter};
use crate::alt::view::{Budget, Io, Out, Rooting, View};
use crate::alt::wire::Message;
use chain_core::committee::{faults, quorum};
use chain_core::{Digest, list};
use std::collections::{BTreeMap, BTreeSet};

/// Cards of one coordinator in a batch.
pub const BATCHED: usize = 2;
/// The calls for moves in a window. The coordinator makes half as many calls.
pub const ORDERS: u64 = 8;
/// The longest enrolment that is kept.
const ENROLMENT: usize = 4096;

/// A signature and what it is on.
type Enrolment = (Vec<u8>, Vec<u8>);

/// The job that the coordinator of a window asks for, as a party sees it.
struct Asked {
    from: usize,
    job: Job,
    /// A request that waits for the window.
    request: Option<Vec<u8>>,
}

/// A batch that this member is asked to endorse, with the cards that have not passed here yet.
struct Shown {
    from: usize,
    message: Vec<u8>,
    missing: BTreeSet<Digest>,
}

/// What a session gathers before the root runs.
enum Gather {
    Nothing,
    Endorsements(Vec<u8>, BTreeMap<usize, Vec<u8>>),
    Enrolments(u64, BTreeMap<usize, Enrolment>),
}

/// The job that this node coordinates.
struct Session {
    window: u64,
    cards: Vec<Digest>,
    deadline: u64,
    /// The time before the step whose requests have just left.
    sent: Option<u64>,
    gather: Gather,
    /// The budget of its runs.
    budget: (usize, u32),
}

pub struct Keeper<R: Root> {
    pub root: Option<R>,
    /// The jobs and the batches of the windows next to the chain's.
    asked: BTreeMap<u64, Asked>,
    shown: BTreeMap<u64, Shown>,
    session: Option<Session>,
    /// Jobs that are read and runs that are served, for each of three windows in a row.
    jobs: [Budget; 3],
    runs: [Budget; 3],
    /// On listed keys, runs of moves and of proofs that are served. Then runs of each kind that are started.
    listed: [[Budget; 3]; 2],
    started: [Budget; 3],
    /// Sessions that this node starts: batches, and moves with proofs.
    batches: Budget,
    upkeep: Budget,
    /// The window from which new members are greeted again, and the gap after it.
    greet: (u64, u64),
    /// The time of the next request for a lacking share, and the gap before it.
    ask: (u64, u64),
    /// The time at which the state of a session that has gone quiet is erased.
    rest: Option<u64>,
    /// Whether the last session was a batch.
    batched: bool,
    /// The window in which a node with a part of the root entered above the height that opened the term. It may
    /// have lost its counts, so it starts nothing in it.
    quiet: Option<u64>,
    /// The time before which no session starts, after one that the root could not begin.
    pause: u64,
    replay: Option<Work>,
    released: bool,
}

/// What the root signs for `cards`. An empty batch stands for the turn that opened the term.
pub fn root_message(view: &View, cards: &[Digest]) -> Option<Vec<u8>> {
    match view.config.rooting {
        Rooting::Turns => cards.is_empty().then(|| on_turn(&view.domain)),
        Rooting::Cards if cards.len() > BATCHED * view.n || cards.contains(&chain_core::NONE) => None,
        Rooting::Cards => Some(on_batch(card::depth(cards.len()), &card::climb(cards, 0)?.0)),
    }
}

/// The budget from which a run of this job draws, and its size.
fn budget(view: &View, root: &impl Root, job: &Job) -> (usize, u32) {
    match job {
        Job::Move { .. } if root.lists() => (1, root.tries()),
        Job::Prove if root.lists() => (2, runs(view)),
        _ => (0, runs(view)),
    }
}

/// The number of the move that is called as `order`.
fn number(view: &View, order: u64) -> Option<u64> {
    crate::alt::signer::number(view.opened, view.opened / view.config.window * ORDERS, order)
}

/// The move on listed keys that is called as `order`.
fn listed_move(view: &View, order: u64) -> Option<Job> {
    Job::listed(view.opened, view.opened / view.config.window * ORDERS, order)
}

/// The runs of the root that a party serves in a window.
fn runs(view: &View) -> u32 {
    faults(view.n) as u32 + 6
}

/// The members whose signatures on `body` are listed, if these are `count` and all pass.
pub fn listed(voter: &impl Voter, body: &[u8], count: usize, bytes: &[u8]) -> Option<Vec<usize>> {
    let n = voter.committee().size();
    let who = list::signers(n, count, bytes)?;
    let passes = |(j, i): (usize, &usize)| voter.verify(*i, body, list::signature(n, bytes, j));
    who.iter().enumerate().all(passes).then_some(who)
}

fn enrolled(voter: &impl Voter, member: usize, order: u64, (signature, body): &Enrolment) -> bool {
    let signed = statement(ENROL, &card::enrolment(order, body));
    member < voter.committee().size() && body.len() <= ENROLMENT && voter.verify(member, &signed, signature)
}

impl<R: Root> Keeper<R> {
    pub fn new(root: Option<R>, view: &View) -> Self {
        Self {
            quiet: (root.is_some() && view.top > view.opened).then(|| view.window().0),
            root,
            asked: BTreeMap::new(),
            shown: BTreeMap::new(),
            session: None,
            jobs: Default::default(),
            runs: Default::default(),
            listed: Default::default(),
            started: Default::default(),
            batches: Budget::default(),
            upkeep: Budget::default(),
            greet: (0, 1),
            ask: (0, 0),
            rest: None,
            batched: false,
            pause: 0,
            replay: None,
            released: false,
        }
    }

    pub fn deadline(&self) -> Option<u64> {
        self.session.as_ref().map(|session| session.sent.map_or(session.deadline, |at| at + 1))
    }

    /// A replay that is due.
    pub fn replay(&mut self) -> Option<Work> {
        self.replay.take()
    }

    /// The result of a replay.
    pub fn found(&mut self, view: &View, done: Done, io: &mut Io) {
        let progress = self.root.as_mut().map_or(Progress::Wait, |root| root.found(done, &io.seed()));
        let waits = self.session.as_ref().is_some_and(|session| session.deadline == u64::MAX);
        if waits && !matches!(progress, Progress::Wait) {
            self.progress(view, progress, io);
        }
    }

    /// Whether a batch that `from` has shown waits for this card.
    pub fn awaits(&self, from: usize, card: &Digest) -> bool {
        self.shown.values().any(|shown| shown.from == from && shown.missing.contains(card))
    }

    /// The vouches of this card have passed under the running domain.
    pub fn passed(&mut self, card: &Digest) {
        for shown in self.shown.values_mut() {
            shown.missing.remove(card);
        }
    }

    /// The record has changed, so greetings start anew after this window.
    pub fn greet_soon(&mut self, window: u64) {
        self.greet = (window + 1, 1);
    }

    /// Whether this node's own session holds this card.
    pub fn offers(&self, card: &Digest) -> bool {
        self.session.as_ref().is_some_and(|session| session.cards.contains(card))
    }

    /// Takes a message. `held` says which cards have passed here. It gives a batch with its list once
    /// a quorum of endorsements has passed.
    pub fn handle(
        &mut self,
        view: &View,
        voter: &impl Voter,
        held: impl Fn(&Digest) -> bool,
        from: usize,
        message: Message,
        io: &mut Io,
    ) -> Option<(Vec<Digest>, Vec<u8>)> {
        let window = match message {
            Message::Batch { window, .. } | Message::Sealed { window, .. } | Message::Prove { window } => {
                window
            }
            Message::Call { order } | Message::Move { order, .. } => order / ORDERS,
            Message::RootRequest { window, body } => {
                self.asked.get_mut(&window).filter(|asked| asked.from == from)?.request = Some(body);
                return None;
            }
            Message::RootReply { window, body } => {
                self.session
                    .as_ref()
                    .filter(|s| s.window == window && matches!(s.gather, Gather::Nothing))?;
                let progress = self.root.as_mut()?.take(from, &body, &io.seed());
                // A reply that changes nothing moves no deadline.
                if !matches!(progress, Progress::Wait) {
                    self.progress(view, progress, io);
                }
                return None;
            }
            Message::Endorse { window, signature } => {
                let session = self.session.as_mut().filter(|session| session.window == window)?;
                if let Gather::Endorsements(message, got) = &mut session.gather
                    && from < view.n
                    && voter.verify(from, &endorsement(message), &signature)
                {
                    got.insert(from, signature);
                }
                return None;
            }
            Message::Enrol { order, signature, body } => {
                let enrolment = (signature, body);
                if let Gather::Enrolments(called, got) = &mut self.session.as_mut()?.gather
                    && *called == order
                    && enrolled(voter, from, order, &enrolment)
                {
                    got.insert(from, enrolment);
                }
                return None;
            }
            _ => return None,
        };
        if from != card::coordinator(view.n, window)
            || window.abs_diff(view.window().0) > 1
            || !self.jobs[(window % 3) as usize].take(window, 3 * runs(view))
        {
            return None;
        }
        let mut sealed = None;
        let job = match message {
            Message::Batch { cards, .. } if cards.is_empty() => Job::Sign(root_message(view, &cards)?),
            Message::Batch { cards, .. } => {
                let message = root_message(view, &cards).filter(|_| voter.me().is_some())?;
                let missing: BTreeSet<Digest> = cards.into_iter().filter(|card| !held(card)).collect();
                missing.iter().for_each(|card| io.send([from], Message::Want { card: *card }));
                self.shown.insert(window, Shown { from, message, missing });
                return None;
            }
            Message::Sealed { cards, list, .. } => {
                let message = root_message(view, &cards).filter(|_| !cards.is_empty())?;
                listed(voter, &endorsement(&message), quorum(view.n), &list)?;
                sealed = Some((cards, list));
                Job::Sign(message)
            }
            Message::Call { order } => {
                let running = view.window().0;
                let served = window == running || (window < running && !self.asked.contains_key(&running));
                let root = self.root.as_mut().filter(|_| served)?;
                let body = root.enrol(number(view, order)?, &io.seed())?;
                let signature = voter.sign(&statement(ENROL, &card::enrolment(order, &body)))?;
                self.rest = Some(io.now + 4 * view.config.root_wait);
                io.send([from], Message::Enrol { order, signature, body });
                return None;
            }
            Message::Move { order, .. } if self.root.as_ref()?.lists() => listed_move(view, order)?,
            Message::Move { order, enrolments } => {
                let signed = enrolments.iter().enumerate().all(|(i, e)| enrolled(voter, i, order, e));
                let keys = enrolments.into_iter().map(|enrolment| enrolment.1).collect::<Vec<_>>();
                (signed && keys.len() == view.n).then_some(Job::Move { order: number(view, order)?, keys })?
            }
            _ => Job::Prove,
        };
        self.asked.insert(window, Asked { from, job, request: None });
        sealed
    }

    /// Endorses and serves what is approved, greets peers, and starts or drives this node's session.
    /// `pending` is the batch that waits for a certificate.
    pub fn plan(
        &mut self,
        view: &View,
        voter: &impl Voter,
        pending: Option<Vec<Digest>>,
        barred: &[usize],
        io: &mut Io,
    ) {
        let (window, coordinator) = view.window();
        self.asked.retain(|at, _| at + 1 >= window);
        self.shown.retain(|at, _| at + 1 >= window);
        for (at, shown) in self.shown.extract_if(..=window, |_, shown| shown.missing.is_empty()) {
            if let Some(signature) = voter.sign(&endorsement(&shown.message)) {
                io.send([shown.from], Message::Endorse { window: at, signature });
            }
        }
        // A member that has lost its vote key keeps its place.
        let left = io.me.is_none_or(|i| i >= view.n);
        self.serve(view, left, io);
        let holds = self.root.as_ref().is_some_and(Root::holds);
        if left && !holds && !std::mem::replace(&mut self.released, true) {
            io.out.push(Out::Released);
        }
        self.session = self.session.take().filter(|session| session.window + 1 >= window);
        let Some(session) = &mut self.session else {
            // A root that does not know its record yet can begin nothing.
            let knows = self.root.as_ref().is_none_or(Root::knows);
            if voter.me() == Some(coordinator) && self.quiet != Some(window) && knows && io.now >= self.pause
            {
                self.start(view, pending, barred, io);
            }
            return;
        };
        // The step that made the requests took time, so the wait counts from the first time after it.
        if session.sent.take_if(|at| io.now > *at).is_some() {
            session.deadline = io.now + view.config.root_wait;
        }
        match std::mem::replace(&mut session.gather, Gather::Nothing) {
            Gather::Endorsements(message, got) if got.len() >= quorum(view.n) => {
                let (who, signatures): (Vec<_>, Vec<_>) = got.into_iter().take(quorum(view.n)).unzip();
                let list =
                    [list::encode_head(view.n, &who).unwrap_or_default(), signatures.concat()].concat();
                let sealed = Message::Sealed { window: session.window, cards: session.cards.clone(), list };
                self.run(view, &Job::Sign(message), sealed, barred, io);
            }
            Gather::Enrolments(order, got) if got.len() == view.n => {
                let enrolments: Vec<_> = got.into_values().collect();
                let keys = enrolments.iter().map(|e| e.1.clone()).collect();
                let job = Job::Move { order: number(view, order).unwrap_or(0), keys };
                self.run(view, &job, Message::Move { order, enrolments }, barred, io);
            }
            // Parties may have turned to the next window, so silence then says nothing.
            Gather::Nothing if io.now >= session.deadline && session.window == window => {
                let progress = self.root.as_mut().map_or(Progress::Failed, |root| root.late(&io.seed()));
                self.progress(view, progress, io);
            }
            _ if io.now >= session.deadline => self.session = None,
            gather => session.gather = gather,
        }
    }

    /// The party's side. The job of the running window is served, and that of the window before until
    /// one comes. While the key has to move, or a leaver must stay, the part greets at gaps that double.
    fn serve(&mut self, view: &View, left: bool, io: &mut Io) {
        let (Some(root), window) = (&mut self.root, view.window().0) else {
            return;
        };
        if let Some((at, asked)) = self.asked.range_mut(..=window).next_back()
            && let Some(request) = asked.request.take()
            && (!root.opens(&request)
                || match budget(view, root, &asked.job) {
                    (0, full) => self.runs[(at % 3) as usize].take(*at, full),
                    (kind, full) => self.listed[kind - 1][(at % 3) as usize].take(*at, full),
                })
            && let Some(body) = root.serve(asked.from, &request, &asked.job, &io.seed())
        {
            // The new side of a move on listed keys hears nothing for five rounds.
            self.rest = Some(io.now + if root.lists() { 8 } else { 4 } * view.config.root_wait);
            io.send([asked.from], Message::RootReply { window: *at, body });
        }
        if self.rest.take_if(|at| io.now >= *at).is_some() {
            root.rest();
        }
        // A part that lacks a share asks for it at gaps that double.
        if io.now >= self.ask.0 {
            let requests = root.ask(&io.seed());
            let gap = if requests.is_empty() { 0 } else { (2 * self.ask.1).clamp(1, 64) };
            self.ask = (io.now + gap * view.config.root_wait, gap);
            let send = |(to, body)| Out::Send(vec![to], Message::Repair { body });
            io.out.extend(requests.into_iter().map(send));
        }
        let (next, gap) = self.greet;
        if window >= next && (root.lists() || root.upkeep().is_some() || left && root.holds()) {
            self.greet = (window + gap, (2 * gap).min(if root.lists() { 4 } else { 16 }));
            io.send_all(Message::Notice { body: root.greeting() });
        }
    }

    /// Certificates that clients wait for go first, and leave room for moves and proofs.
    fn start(&mut self, view: &View, pending: Option<Vec<Digest>>, barred: &[usize], io: &mut Io) {
        let (window, deadline) = (view.window().0, io.now + view.config.root_wait);
        let mut session = Session {
            window,
            cards: Vec::new(),
            deadline,
            sent: None,
            gather: Gather::Nothing,
            budget: (0, 0),
        };
        // On listed keys, batches and upkeep take turns.
        let due = |root: &R| root.lists() && root.upkeep().is_some();
        let yields = self.root.as_ref().is_some_and(due) && self.upkeep.has(window, ORDERS as u32 / 2);
        let yields = yields && std::mem::take(&mut self.batched);
        if let Some(cards) = pending.filter(|_| !yields)
            && let Some(message) = root_message(view, &cards)
            && self.batches.take(window, runs(view) - 3)
        {
            self.batched = true;
            if cards.is_empty() {
                self.session = Some(session);
                return self.run(view, &Job::Sign(message), Message::Batch { window, cards }, barred, io);
            }
            io.send(0..view.n, Message::Batch { window, cards: cards.clone() });
            (session.cards, session.gather) = (cards, Gather::Endorsements(message, BTreeMap::new()));
            self.session = Some(session);
        } else if let Some(upkeep) = self.root.as_ref().and_then(Root::upkeep)
            && self.upkeep.take(window, ORDERS as u32 / 2)
        {
            if upkeep == Upkeep::Prove {
                self.session = Some(session);
                return self.run(view, &Job::Prove, Message::Prove { window }, barred, io);
            }
            let order = (window + 1) * ORDERS - 1 - u64::from(self.upkeep.left());
            if self.root.as_ref().is_some_and(Root::lists) {
                let Some(job) = listed_move(view, order) else { return };
                self.session = Some(session);
                return self.run(view, &job, Message::Move { order, enrolments: Vec::new() }, barred, io);
            }
            session.gather = Gather::Enrolments(order, BTreeMap::new());
            self.session = Some(session);
            io.send(0..view.n, Message::Call { order });
        }
    }

    fn run(&mut self, view: &View, job: &Job, message: Message, barred: &[usize], io: &mut Io) {
        io.send_all(message);
        if let (Some(session), Some(root)) = (&mut self.session, &self.root) {
            session.budget = budget(view, root, job);
        }
        let progress =
            self.root.as_mut().map_or(Progress::Failed, |root| root.start(job, barred, &io.seed()));
        if self.root.is_some() && matches!(progress, Progress::Failed) {
            self.pause = io.now + view.config.root_wait;
        }
        self.progress(view, progress, io);
    }

    fn progress(&mut self, view: &View, progress: Progress, io: &mut Io) {
        let Some(session) = &mut self.session else {
            return;
        };
        // A coordinator starts no run that honest parties would refuse.
        let (kind, full) = session.budget;
        let mut within = |requests: &[(usize, Vec<u8>)]| {
            let opens = |root: &R| requests.iter().any(|(_, body)| root.opens(body));
            !self.root.as_ref().is_some_and(opens) || self.started[kind].take(session.window, full)
        };
        match progress {
            Progress::Send(requests) if !within(&requests) => {}
            Progress::Send(requests) => {
                (session.deadline, session.sent) = (io.now + view.config.root_wait, Some(io.now));
                for (to, body) in requests {
                    io.send([to], Message::RootRequest { window: session.window, body });
                }
                return;
            }
            Progress::Wait => {
                session.deadline = session.deadline.max(io.now + 1);
                return;
            }
            Progress::Replay(work) => {
                (session.deadline, session.sent, self.replay) = (u64::MAX, None, Some(work));
                return;
            }
            Progress::Signed(signature) => {
                io.send_all(Message::RootSigned { cards: std::mem::take(&mut session.cards), signature });
            }
            Progress::Done(Some(body)) => io.send_all(Message::Notice { body }),
            Progress::Done(None) | Progress::Failed => {}
        }
        self.session = None;
    }
}
