//! Batches of cards and the jobs of the root key: what is approved, who coordinates it, and when.

use crate::card::{self, ENROL, endorsement, on_batch, on_turn, statement};
use crate::ext::{Done, Work};
use crate::signer::{Coins, Job, Progress, Root, Upkeep, Voter};
use crate::view::{Budget, Io, Out, Rooting, View, place};
use crate::wire::Message;
use chain_core::committee::{faults, quorum};
use chain_core::{Digest, NONE, list};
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
    /// The message, and the endorsement of each member.
    Endorsements(Vec<u8>, Vec<Option<Vec<u8>>>),
    /// The call, and the enrolment of each member.
    Enrolments(u64, Vec<Option<Enrolment>>),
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
    moves: [Budget; 3],
    proofs: [Budget; 3],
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

/// What the root signs for `cards`. An empty batch stands for the turn that opened the term. Zero bytes pad
/// the tree, so a batch that holds them as a card is refused.
pub fn root_message(view: &View, cards: &[Digest]) -> Option<Vec<u8>> {
    match view.config.rooting {
        Rooting::Turns if cards.is_empty() => Some(on_turn(&view.domain)),
        Rooting::Cards if cards.len() <= BATCHED * view.n && place(cards, &NONE).is_none() => {
            Some(on_batch(card::depth(cards.len()), &card::climb(cards, 0)?.0))
        }
        _ => None,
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
    crate::signer::number(view.opened, view.opened / view.config.window * ORDERS, order)
}

/// The move on listed keys that is called as `order`.
fn listed_move(view: &View, order: u64) -> Option<Job> {
    Job::listed(view.opened, view.opened / view.config.window * ORDERS, order)
}

/// The runs of the root that a party serves in a window.
fn runs(view: &View) -> u32 {
    faults(view.n) as u32 + 6
}

/// Takes a unit from the budget at `at`.
fn take_at(budgets: &mut [Budget], at: usize, counter: u64, full: u32) -> bool {
    budgets[at].take(counter, full)
}

/// Takes a unit from the budget of this window, one of three in a row.
fn take_in(budgets: &mut [Budget], window: u64, full: u32) -> bool {
    take_at(budgets, (window % 3) as usize, window, full)
}

/// The members whose signatures on `body` are listed, if these are `count` and all pass.
pub fn listed(voter: &impl Voter, body: &[u8], count: usize, bytes: &[u8]) -> Option<Vec<usize>> {
    let n = voter.committee().size();
    let who = list::signers(n, count, bytes)?;
    let mut passes = true;
    for j in 0..who.len() {
        passes = passes && voter.verify(who[j], body, list::signature(n, bytes, j));
    }
    if passes { Some(who) } else { None }
}

fn enrolled(voter: &impl Voter, member: usize, order: u64, enrolment: &Enrolment) -> bool {
    let signed = statement(ENROL, &card::enrolment(order, &enrolment.1));
    member < voter.committee().size()
        && enrolment.1.len() <= ENROLMENT
        && voter.verify(member, &signed, &enrolment.0)
}

/// Whether the enrolment at each place is that member's.
fn all_enrolled(voter: &impl Voter, order: u64, enrolments: &[Enrolment]) -> bool {
    let mut signed = true;
    for i in 0..enrolments.len() {
        signed = signed && enrolled(voter, i, order, &enrolments[i]);
    }
    signed
}

/// What the members have enrolled.
fn keys_of(enrolments: &[Enrolment]) -> Vec<Vec<u8>> {
    let mut keys = Vec::new();
    for i in 0..enrolments.len() {
        keys.push(enrolments[i].1.clone());
    }
    keys
}

/// The number of members that have sent theirs.
fn count<T>(got: &[Option<T>]) -> usize {
    let mut count = 0;
    for i in 0..got.len() {
        count += usize::from(got[i].is_some());
    }
    count
}

/// All that was sent, in the order of the members.
fn sent(got: &[Option<Enrolment>]) -> Vec<Enrolment> {
    let mut out = Vec::new();
    for i in 0..got.len() {
        if let Some(enrolment) = &got[i] {
            out.push((enrolment.0.clone(), enrolment.1.clone()));
        }
    }
    out
}

/// The first `most` endorsements as a list over `n` members.
fn list_of(n: usize, got: &[Option<Vec<u8>>], most: usize) -> Vec<u8> {
    let (mut who, mut signatures) = (Vec::new(), Vec::new());
    for i in 0..got.len() {
        if let Some(signature) = &got[i]
            && who.len() < most
        {
            who.push(i);
            signatures.extend_from_slice(signature);
        }
    }
    let mut out = list::encode_head(n, &who).unwrap_or_default();
    out.extend_from_slice(&signatures);
    out
}

/// The cards that have not passed here.
fn lacking<T>(cards: &[Digest], held: &BTreeMap<Digest, T>) -> BTreeSet<Digest> {
    let mut missing = BTreeSet::new();
    for i in 0..cards.len() {
        if !held.contains_key(&cards[i]) {
            missing.insert(cards[i]);
        }
    }
    missing
}

/// The window of a message that shows a job.
fn window_of(message: &Message) -> Option<u64> {
    match message {
        Message::Batch { window, .. } | Message::Sealed { window, .. } | Message::Prove { window } => {
            Some(*window)
        }
        Message::Call { order } | Message::Move { order, .. } => Some(*order / ORDERS),
        _ => None,
    }
}

/// Whether one of the requests starts a run.
fn opens_any(root: &impl Root, requests: &[(usize, Vec<u8>)]) -> bool {
    let mut opens = false;
    for i in 0..requests.len() {
        opens = opens || root.opens(&requests[i].1);
    }
    opens
}

fn send_requests(window: u64, requests: &[(usize, Vec<u8>)], io: &mut Io<impl Coins>) {
    for i in 0..requests.len() {
        io.send(&[requests[i].0], Message::RootRequest { window, body: requests[i].1.clone() });
    }
}

fn send_repairs(requests: &[(Digest, Vec<u8>)], io: &mut Io<impl Coins>) {
    for i in 0..requests.len() {
        io.tell(requests[i].0, Message::Repair { body: requests[i].1.clone() });
    }
}

fn send_wants(to: usize, missing: &BTreeSet<Digest>, io: &mut Io<impl Coins>) {
    for card in missing {
        io.send(&[to], Message::Want { card: *card });
    }
}

impl Session {
    fn new(window: u64, cards: Vec<Digest>, deadline: u64, gather: Gather) -> Self {
        Self { window, cards, deadline, sent: None, gather, budget: (0, 0) }
    }

    /// The step that made the requests took time, so the wait counts from the first time after it.
    fn settle(&mut self, view: &View, now: u64) {
        if let Some(at) = self.sent
            && now > at
        {
            self.sent = None;
            self.deadline = now + view.config.root_wait;
        }
    }
}

impl<R: Root> Keeper<R> {
    pub fn new(root: Option<R>, view: &View) -> Self {
        Self {
            quiet: if root.is_some() && view.top > view.opened { Some(view.window().0) } else { None },
            root,
            asked: BTreeMap::new(),
            shown: BTreeMap::new(),
            session: None,
            jobs: [Budget::default(); 3],
            runs: [Budget::default(); 3],
            moves: [Budget::default(); 3],
            proofs: [Budget::default(); 3],
            started: [Budget::default(); 3],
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
        let session = self.session.as_ref()?;
        match session.sent {
            Some(at) => Some(at + 1),
            None => Some(session.deadline),
        }
    }

    /// A replay that is due.
    pub fn replay(&mut self) -> Option<Work> {
        self.replay.take()
    }

    /// The result of a replay.
    pub fn found(&mut self, view: &View, done: Done, io: &mut Io<impl Coins>) {
        let progress = match &mut self.root {
            Some(root) => root.found(done, &io.seed()),
            None => Progress::Wait,
        };
        let waits = match &self.session {
            Some(session) => session.deadline == u64::MAX,
            None => false,
        };
        if waits && !matches!(progress, Progress::Wait) {
            self.progress(view, progress, io);
        }
    }

    /// Whether a batch that `from` has shown waits for this card.
    pub fn awaits(&self, from: usize, card: &Digest) -> bool {
        let mut found = false;
        for shown in self.shown.values() {
            found = found || (shown.from == from && shown.missing.contains(card));
        }
        found
    }

    /// The vouches of this card have passed under the running domain.
    pub fn passed(&mut self, card: &Digest) {
        for (at, mut shown) in std::mem::take(&mut self.shown) {
            shown.missing.remove(card);
            self.shown.insert(at, shown);
        }
    }

    /// The record has changed, so greetings start anew after this window.
    pub fn greet_soon(&mut self, window: u64) {
        self.greet = (window + 1, 1);
    }

    /// Whether this node's own session holds this card.
    pub fn offers(&self, card: &Digest) -> bool {
        match &self.session {
            Some(session) => place(&session.cards, card).is_some(),
            None => false,
        }
    }

    fn lists(&self) -> bool {
        match &self.root {
            Some(root) => root.lists(),
            None => false,
        }
    }

    fn needs(&self) -> Option<Upkeep> {
        self.root.as_ref()?.upkeep()
    }

    /// Takes a message. `held` holds the cards that have passed here. It gives a batch with its list once
    /// a quorum of endorsements has passed.
    pub fn handle<T>(
        &mut self,
        view: &View,
        voter: &impl Voter,
        held: &BTreeMap<Digest, T>,
        from: usize,
        message: Message,
        io: &mut Io<impl Coins>,
    ) -> Option<(Vec<Digest>, Vec<u8>)> {
        if let Some(window) = window_of(&message) {
            let due = from == card::coordinator(view.n, window)
                && window.abs_diff(view.window().0) <= 1
                && take_in(&mut self.jobs, window, 3 * runs(view));
            return if due { self.job(view, voter, held, from, window, message, io) } else { None };
        }
        match message {
            Message::RootRequest { window, body } => self.requested(from, window, body),
            Message::RootReply { window, body } => self.replied(view, from, window, &body, io),
            Message::Endorse { window, signature } => self.endorsed(view, voter, from, window, signature),
            Message::Enrol { order, signature, body } => self.enrol(voter, from, order, (signature, body)),
            _ => {}
        }
        None
    }

    fn requested(&mut self, from: usize, window: u64, body: Vec<u8>) {
        if let Some(asked) = self.asked.get_mut(&window)
            && asked.from == from
        {
            asked.request = Some(body);
        }
    }

    fn replied(&mut self, view: &View, from: usize, window: u64, body: &[u8], io: &mut Io<impl Coins>) {
        let running = match &self.session {
            Some(session) => session.window == window && matches!(session.gather, Gather::Nothing),
            None => false,
        };
        if !running {
            return;
        }
        let progress = match &mut self.root {
            Some(root) => root.take(from, body, &io.seed()),
            None => Progress::Wait,
        };
        // A reply that changes nothing moves no deadline.
        if !matches!(progress, Progress::Wait) {
            self.progress(view, progress, io);
        }
    }

    fn endorsed(&mut self, view: &View, voter: &impl Voter, from: usize, window: u64, signature: Vec<u8>) {
        if let Some(session) = &mut self.session
            && session.window == window
            && let Gather::Endorsements(message, got) = &mut session.gather
            && from < view.n
            && voter.verify(from, &endorsement(message), &signature)
        {
            got[from] = Some(signature);
        }
    }

    fn enrol(&mut self, voter: &impl Voter, from: usize, order: u64, enrolment: Enrolment) {
        if let Some(session) = &mut self.session
            && let Gather::Enrolments(called, got) = &mut session.gather
            && *called == order
            && enrolled(voter, from, order, &enrolment)
        {
            got[from] = Some(enrolment);
        }
    }

    /// Reads a job that the coordinator of `window` shows.
    fn job<T>(
        &mut self,
        view: &View,
        voter: &impl Voter,
        held: &BTreeMap<Digest, T>,
        from: usize,
        window: u64,
        message: Message,
        io: &mut Io<impl Coins>,
    ) -> Option<(Vec<Digest>, Vec<u8>)> {
        let (job, sealed) = match message {
            Message::Batch { cards, .. } if cards.is_empty() => {
                (Job::Sign(root_message(view, &cards)?), None)
            }
            Message::Batch { cards, .. } => {
                self.show(view, voter, held, from, window, &cards, io);
                return None;
            }
            Message::Sealed { cards, list, .. } => {
                (Job::Sign(sealed(view, voter, &cards, &list)?), Some((cards, list)))
            }
            Message::Call { order } => {
                self.called(view, voter, from, window, order, io);
                return None;
            }
            Message::Move { order, enrolments } => (self.moved(view, voter, order, &enrolments)?, None),
            _ => (Job::Prove, None),
        };
        self.asked.insert(window, Asked { from, job, request: None });
        sealed
    }

    /// A batch that this member is to endorse.
    fn show<T>(
        &mut self,
        view: &View,
        voter: &impl Voter,
        held: &BTreeMap<Digest, T>,
        from: usize,
        window: u64,
        cards: &[Digest],
        io: &mut Io<impl Coins>,
    ) {
        if let Some(message) = root_message(view, cards)
            && voter.me().is_some()
        {
            let missing = lacking(cards, held);
            send_wants(from, &missing, io);
            self.shown.insert(window, Shown { from, message, missing });
        }
    }

    /// Whether a call of `window` counts. Those of the window before count until the running one has an approved job.
    fn hears(&self, view: &View, window: u64) -> bool {
        let running = view.window().0;
        window == running || (window < running && !self.asked.contains_key(&running))
    }

    /// A call for enrolments.
    fn called(
        &mut self,
        view: &View,
        voter: &impl Voter,
        from: usize,
        window: u64,
        order: u64,
        io: &mut Io<impl Coins>,
    ) {
        if !self.hears(view, window) {
            return;
        }
        if let Some(body) = self.enrolment(view, order, io)
            && let Some(signature) = voter.sign(&statement(ENROL, &card::enrolment(order, &body)))
        {
            self.rest = Some(io.now + 4 * view.config.root_wait);
            io.send(&[from], Message::Enrol { order, signature, body });
        }
    }

    fn enrolment(&mut self, view: &View, order: u64, io: &mut Io<impl Coins>) -> Option<Vec<u8>> {
        match (&mut self.root, number(view, order)) {
            (Some(root), Some(number)) => root.enrol(number, &io.seed()),
            _ => None,
        }
    }

    /// The move that is shown, if it is approved.
    fn moved(&self, view: &View, voter: &impl Voter, order: u64, enrolments: &[Enrolment]) -> Option<Job> {
        if self.root.as_ref()?.lists() {
            return listed_move(view, order);
        }
        let order_number = number(view, order)?;
        if all_enrolled(voter, order, enrolments) && enrolments.len() == view.n {
            Some(Job::Move { order: order_number, keys: keys_of(enrolments) })
        } else {
            None
        }
    }

    /// Endorses and serves what is approved, greets peers, and starts or drives this node's session.
    /// `pending` is the batch that waits for a certificate.
    pub fn plan(
        &mut self,
        view: &View,
        voter: &impl Voter,
        pending: Option<Vec<Digest>>,
        barred: &[usize],
        io: &mut Io<impl Coins>,
    ) {
        let (window, coordinator) = view.window();
        let oldest = window.saturating_sub(1);
        self.asked = self.asked.split_off(&oldest);
        self.endorse(voter, oldest, window, io);
        // A member that has lost its vote key keeps its place.
        let left = match io.me {
            Some(i) => i >= view.n,
            None => true,
        };
        self.serve(view, io);
        self.upkeep_part(view, left, io);
        if left && !self.holds() && !self.released {
            self.released = true;
            io.out.push(Out::Released);
        }
        match self.session.take() {
            Some(session) if session.window >= oldest => self.drive(view, session, barred, io),
            _ => {
                if voter.me() == Some(coordinator)
                    && self.quiet != Some(window)
                    && self.knows()
                    && io.now >= self.pause
                {
                    self.start(view, pending, barred, io);
                }
            }
        }
    }

    fn holds(&self) -> bool {
        match &self.root {
            Some(root) => root.holds(),
            None => false,
        }
    }

    /// A root that does not know its record yet can begin nothing.
    fn knows(&self) -> bool {
        match &self.root {
            Some(root) => root.knows(),
            None => true,
        }
    }

    /// Endorses the batches up to `window` whose cards have all passed, and drops those below `oldest`.
    fn endorse(&mut self, voter: &impl Voter, oldest: u64, window: u64, io: &mut Io<impl Coins>) {
        for (at, shown) in std::mem::take(&mut self.shown).split_off(&oldest) {
            self.endorse_one(voter, window, at, shown, io);
        }
    }

    fn endorse_one(
        &mut self,
        voter: &impl Voter,
        window: u64,
        at: u64,
        shown: Shown,
        io: &mut Io<impl Coins>,
    ) {
        if at > window || !shown.missing.is_empty() {
            self.shown.insert(at, shown);
        } else if let Some(signature) = voter.sign(&endorsement(&shown.message)) {
            io.send(&[shown.from], Message::Endorse { window: at, signature });
        }
    }

    /// Drives this node's session.
    fn drive(&mut self, view: &View, mut session: Session, barred: &[usize], io: &mut Io<impl Coins>) {
        session.settle(view, io.now);
        let late = io.now >= session.deadline;
        match std::mem::replace(&mut session.gather, Gather::Nothing) {
            Gather::Endorsements(message, got) if count(&got) >= quorum(view.n) => {
                let list = list_of(view.n, &got, quorum(view.n));
                let sealed = Message::Sealed { window: session.window, cards: session.cards.clone(), list };
                self.run(view, session, &Job::Sign(message), sealed, barred, io);
            }
            Gather::Enrolments(order, got) if count(&got) == view.n => {
                let enrolments = sent(&got);
                let job = Job::Move { order: number(view, order).unwrap_or(0), keys: keys_of(&enrolments) };
                self.run(view, session, &job, Message::Move { order, enrolments }, barred, io);
            }
            // Parties may have turned to the next window, so silence then says nothing.
            Gather::Nothing if late && session.window == view.window().0 => {
                self.session = Some(session);
                self.late(view, io);
            }
            gather => {
                session.gather = gather;
                self.session = if late { None } else { Some(session) };
            }
        }
    }

    fn late(&mut self, view: &View, io: &mut Io<impl Coins>) {
        let progress = match &mut self.root {
            Some(root) => root.late(&io.seed()),
            None => Progress::Failed,
        };
        self.progress(view, progress, io);
    }

    /// The party's side. The job of the running window is served, and that of the window before until
    /// one comes.
    fn serve(&mut self, view: &View, io: &mut Io<impl Coins>) {
        let window = view.window().0;
        let at = if self.asked.contains_key(&window) { window } else { window.saturating_sub(1) };
        if self.root.is_some()
            && let Some(mut asked) = self.asked.remove(&at)
        {
            if let Some(request) = asked.request.take() {
                self.answer(view, at, &asked, &request, io);
            }
            self.asked.insert(at, asked);
        }
    }

    /// Whether a request of window `at` is within the runs that a party serves.
    fn within(&mut self, view: &View, at: u64, job: &Job, request: &[u8]) -> bool {
        let (kind, full) = match &self.root {
            Some(root) if root.opens(request) => budget(view, root, job),
            _ => return true,
        };
        match kind {
            0 => take_in(&mut self.runs, at, full),
            1 => take_in(&mut self.moves, at, full),
            _ => take_in(&mut self.proofs, at, full),
        }
    }

    fn answer(&mut self, view: &View, at: u64, asked: &Asked, request: &[u8], io: &mut Io<impl Coins>) {
        if self.within(view, at, &asked.job, request)
            && let Some(root) = &mut self.root
            && let Some(body) = root.serve(asked.from, request, &asked.job, &io.seed())
        {
            // The new side of a move on listed keys hears nothing for five rounds.
            let waits = if self.lists() { 8 } else { 4 };
            self.rest = Some(io.now + waits * view.config.root_wait);
            io.send(&[asked.from], Message::RootReply { window: at, body });
        }
    }

    /// The part rests, asks for a lacking share and greets.
    fn upkeep_part(&mut self, view: &View, left: bool, io: &mut Io<impl Coins>) {
        self.rest(io.now);
        self.mend(view, io);
        self.greet(view, left, io);
    }

    fn rest(&mut self, now: u64) {
        if let Some(root) = &mut self.root
            && let Some(at) = self.rest
            && now >= at
        {
            self.rest = None;
            root.rest();
        }
    }

    /// A part that lacks a share asks for it at gaps that double.
    fn mend(&mut self, view: &View, io: &mut Io<impl Coins>) {
        if let Some(root) = &mut self.root
            && io.now >= self.ask.0
        {
            let requests = root.ask(&io.seed());
            let gap = if requests.is_empty() { 0 } else { (2 * self.ask.1).clamp(1, 64) };
            self.ask = (io.now + gap * view.config.root_wait, gap);
            send_repairs(&requests, io);
        }
    }

    /// While the key has to move, or a leaver must stay, the part greets at gaps that double.
    fn greet(&mut self, view: &View, left: bool, io: &mut Io<impl Coins>) {
        let (window, (next, gap)) = (view.window().0, self.greet);
        if let Some(root) = &self.root
            && window >= next
            && (root.lists() || root.upkeep().is_some() || left && root.holds())
        {
            let most = if root.lists() { 4 } else { 16 };
            let body = root.greeting();
            self.greet = (window + gap, (2 * gap).min(most));
            io.send_all(Message::Notice { body });
        }
    }

    /// On listed keys, batches and upkeep take turns.
    fn yields(&mut self, window: u64) -> bool {
        let due = self.lists() && self.needs().is_some() && self.upkeep.has(window, ORDERS as u32 / 2);
        due && std::mem::take(&mut self.batched)
    }

    /// Certificates that clients wait for go first, and leave room for moves and proofs.
    fn start(
        &mut self,
        view: &View,
        pending: Option<Vec<Digest>>,
        barred: &[usize],
        io: &mut Io<impl Coins>,
    ) {
        let window = view.window().0;
        if !self.yields(window)
            && let Some(cards) = pending
            && let Some(message) = root_message(view, &cards)
            && self.batches.take(window, runs(view) - 3)
        {
            self.start_batch(view, cards, message, barred, io);
        } else if let Some(upkeep) = self.needs()
            && self.upkeep.take(window, ORDERS as u32 / 2)
        {
            self.start_upkeep(view, upkeep, barred, io);
        }
    }

    fn start_batch(
        &mut self,
        view: &View,
        cards: Vec<Digest>,
        message: Vec<u8>,
        barred: &[usize],
        io: &mut Io<impl Coins>,
    ) {
        let (window, deadline) = (view.window().0, io.now + view.config.root_wait);
        self.batched = true;
        if cards.is_empty() {
            let session = Session::new(window, Vec::new(), deadline, Gather::Nothing);
            return self.run(
                view,
                session,
                &Job::Sign(message),
                Message::Batch { window, cards },
                barred,
                io,
            );
        }
        io.send_first(view.n, Message::Batch { window, cards: cards.clone() });
        let gather = Gather::Endorsements(message, vec![None; view.n]);
        self.session = Some(Session::new(window, cards, deadline, gather));
    }

    fn start_upkeep(&mut self, view: &View, upkeep: Upkeep, barred: &[usize], io: &mut Io<impl Coins>) {
        let (window, deadline) = (view.window().0, io.now + view.config.root_wait);
        let mut session = Session::new(window, Vec::new(), deadline, Gather::Nothing);
        if upkeep == Upkeep::Prove {
            return self.run(view, session, &Job::Prove, Message::Prove { window }, barred, io);
        }
        let order = (window + 1) * ORDERS - 1 - u64::from(self.upkeep.left());
        if self.lists() {
            if let Some(job) = listed_move(view, order) {
                self.run(view, session, &job, Message::Move { order, enrolments: Vec::new() }, barred, io);
            }
            return;
        }
        session.gather = Gather::Enrolments(order, vec![None; view.n]);
        self.session = Some(session);
        io.send_first(view.n, Message::Call { order });
    }

    fn run(
        &mut self,
        view: &View,
        mut session: Session,
        job: &Job,
        message: Message,
        barred: &[usize],
        io: &mut Io<impl Coins>,
    ) {
        io.send_all(message);
        let progress = match &mut self.root {
            Some(root) => {
                session.budget = budget(view, root, job);
                root.start(job, barred, &io.seed())
            }
            None => Progress::Failed,
        };
        self.session = Some(session);
        if self.root.is_some() && matches!(progress, Progress::Failed) {
            self.pause = io.now + view.config.root_wait;
        }
        self.progress(view, progress, io);
    }

    /// A coordinator starts no run that honest parties would refuse.
    fn may_send(&mut self, session: &Session, requests: &[(usize, Vec<u8>)]) -> bool {
        let opens = match &self.root {
            Some(root) => opens_any(root, requests),
            None => false,
        };
        !opens || take_at(&mut self.started, session.budget.0, session.window, session.budget.1)
    }

    fn progress(&mut self, view: &View, progress: Progress, io: &mut Io<impl Coins>) {
        let Some(mut session) = self.session.take() else {
            return;
        };
        match progress {
            Progress::Send(requests) => {
                if self.may_send(&session, &requests) {
                    (session.deadline, session.sent) = (io.now + view.config.root_wait, Some(io.now));
                    send_requests(session.window, &requests, io);
                    self.session = Some(session);
                }
            }
            Progress::Wait => {
                session.deadline = session.deadline.max(io.now + 1);
                self.session = Some(session);
            }
            Progress::Replay(work) => {
                (session.deadline, session.sent, self.replay) = (u64::MAX, None, Some(work));
                self.session = Some(session);
            }
            Progress::Signed(signature) => {
                io.send_all(Message::RootSigned { cards: session.cards, signature });
            }
            Progress::Done(Some(body)) => io.send_all(Message::Notice { body }),
            Progress::Done(None) | Progress::Failed => {}
        }
    }
}

/// The root's message on a batch with a quorum of endorsements.
fn sealed(view: &View, voter: &impl Voter, cards: &[Digest], list: &[u8]) -> Option<Vec<u8>> {
    if cards.is_empty() {
        return None;
    }
    let message = root_message(view, cards)?;
    listed(voter, &endorsement(&message), quorum(view.n), list)?;
    Some(message)
}
