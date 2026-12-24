//! An honest coordinator. It holds no share, but coins that stay hidden until it sends them. It runs one batch, list or
//! dispute at a time, names a holder whose lie shows, and counts most that miss a deadline as late (see round).
mod after;
mod run;
mod trial;

use crate::Abort;
use crate::Group;
use crate::Holders;
use crate::audit;
use crate::holder;
use crate::items::Name;
use crate::items::Order;
use crate::letter;
use crate::party::MOST_HELD;
use crate::stock::begins;
use crate::watch::Kept;
use crate::watch::Next;
use crate::watch::Stored;
use crate::watch::Watch;
use after::Stage;
pub use frazil::coordinator::Schedule;
use frazil::items::MOST;
use frazil::profile::MOST_POSITIONS;
use frazil::view;
use mldsa::Set::MlDsa65;
use mldsa::verify::PublicKey;
use moulin_core::pick::OffsetTable;
use run::Run;
use seed_engine::Set;
use seed_engine::firm::claims::Roster;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::keys::Terms;
use seed_engine::program::members;
use trial::Exhibit;
use trial::Trial;
use zeroize::Zeroizing;

/// The letters of one round.
pub struct Letters {
    /// Their number, which goes beside each letter and its answer.
    pub number: u64,
    /// The holders, rising, with their letters.
    pub to: Vec<(usize, Vec<u8>)>,
}

/// An answer, with the sender and the number that its link has authenticated.
pub struct Answer {
    /// The sender.
    pub from: usize,
    /// The number of the letter that it answers.
    pub number: u64,
    /// The bytes.
    pub bytes: Vec<u8>,
}

/// What the coordinator does next.
pub enum Turn {
    /// It sends these letters, and takes the answers in round.
    Send(Letters),
    /// A batch, or a resume for certificates, has ended. It sends these letters, which need no answer.
    Deliver(Letters),
    /// The signature, and letters that need no answer. They show the pass, so they go out before any timer ends.
    Signed(Vec<u8>, Letters),
    /// It needs a batch.
    Empty,
}

/// Counts since new.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Lists, masked positions and bodies of one signer.
    pub lists: u64,
    /// See lists.
    pub masked: u64,
    /// See lists.
    pub bodies: u64,
    /// Opened positions, those that passed, and releases that Verify refused.
    pub tested: u64,
    /// See tested.
    pub passed: u64,
    /// See tested.
    pub refused: u64,
    /// Spent attempts, kits and coins.
    pub spent: [u64; 3],
    /// Disputes on lists, rounds of accounts, events and lost batches.
    pub disputes: u64,
    /// See disputes.
    pub trials: u64,
    /// See disputes.
    pub events: u64,
    /// See disputes.
    pub lost: u64,
}

/// What the caller chooses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    /// The holders that it asks to prepare, and those that it asks first to sign.
    pub preparers: Set,
    /// See preparers.
    pub signers: Set,
    /// The attempts of a batch that it audits, from 1 to 8.
    pub audited: usize,
    /// Whether it asks for certificates.
    pub certify: bool,
}

/// Named and late holders.
#[derive(Clone, Copy, Default)]
struct Blame {
    named: Set,
    late: Set,
}

impl Blame {
    /// Names holder j if its answer came, and else counts it as late.
    fn fault(&mut self, j: usize, came: bool) {
        if came {
            self.named |= 1 << j;
        } else {
            self.late |= 1 << j;
        }
    }

    fn any(&self) -> Set {
        self.named | self.late
    }
}

/// The answers of a round, by holder.
type Got = Vec<Option<Vec<u8>>>;

enum Job {
    None,
    Salts(Order, Set),
    Batch(Box<Watch>),
    List(Box<Run>),
    After(Box<Run>, Stage),
    Trial(Box<Trial>),
    Exhibit(Exhibit),
}

/// The coordinator's state.
pub struct Coordinator {
    group: Group,
    terms: Terms,
    roster: Roster,
    table: OffsetTable,
    verifier: PublicKey,
    schedule: Schedule,
    coins: (Box<Zeroizing<Key>>, u64),
    /// Whether more than f holders were to be named, or a plan was refused, which shows a fault outside the model.
    broken: bool,
    named: Set,
    late: Vec<usize>,
    stays: Vec<u64>,
    /// The batches, each with the count of its items that are not spent and the preparers that no event has hit since,
    /// and the free attempts, kits and coins.
    batches: Vec<(Stored, usize, Set)>,
    free: [Vec<Name>; 3],
    /// Parts for the next letter to each holder. Step and Lanes, put here just before send, have answers.
    owed: Vec<Vec<(u8, Vec<u8>)>>,
    /// The number of the last letters, the holders with a letter out, and the count of answers in each.
    number: u64,
    asked: Set,
    counted: Vec<usize>,
    /// The holders for which it has formed a letter since new.
    written: Set,
    job: Job,
    /// The list beside (Z1), with the answers to it.
    beside: Option<(Box<Run>, Got)>,
    task: Option<Digest>,
    /// Whether a list follows the job in work.
    signing: bool,
    /// The calls for certificates that are due.
    docket: Vec<Exhibit>,
    /// The parts with no answer in the letters that are out, and those but take and abandon in letters that needed no answer.
    riding: Vec<Vec<(u8, Vec<u8>)>>,
    again: Vec<Vec<(u8, Vec<u8>)>>,
    choice: Choice,
    certificates: Vec<(Set, Vec<u8>)>,
    counts: Counts,
    /// The rank of a prover whose public rows the next call for accounts loses.
    #[cfg(feature = "lab")]
    pub lost: Option<usize>,
}

fn fits(s: &Schedule) -> bool {
    let steps = 0 < s.width && s.width <= MOST_POSITIONS && s.ahead <= MOST_POSITIONS;
    steps && 0 < s.least && s.least <= s.length && s.length <= MOST_POSITIONS
}

/// The short name of an item, and three strings that follow it.
fn body(name: &Name, a: &[u8], b: &[u8], c: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    name.put(8, &mut out);
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.extend_from_slice(c);
    out
}

/// A byte and what follows it.
fn led(first: u8, rest: &[u8]) -> Vec<u8> {
    let mut out = vec![first];
    out.extend_from_slice(rest);
    out
}

/// The answer of holder j, or no bytes.
fn bytes(got: &[Option<Vec<u8>>], j: usize) -> &[u8] {
    if let Some(x) = &got[j] { x } else { Default::default() }
}

/// The body for the holder with rank i, among one body for each or one for all.
fn body_for(bodies: &[Vec<u8>], i: usize) -> Vec<u8> {
    bodies[if bodies.len() == 1 { 0 } else { i }].clone()
}

/// The count of parts that have an answer, and the others.
fn sorted(parts: &[(u8, Vec<u8>)]) -> (usize, Vec<(u8, Vec<u8>)>) {
    let (mut count, mut riding) = (0, Vec::new());
    for k in 0..parts.len() {
        if letter::answered(parts[k].0) {
            count += 1;
        } else {
            riding.push(parts[k].clone());
        }
    }
    (count, riding)
}

/// Appends the parts that ride once more.
fn repeat(parts: &[(u8, Vec<u8>)], again: &mut Vec<(u8, Vec<u8>)>) {
    for k in 0..parts.len() {
        if parts[k].0 > letter::ABANDON {
            again.push(parts[k].clone());
        }
    }
}

/// Whether one of the parts has this kind.
fn holds(parts: &[(u8, Vec<u8>)], kind: u8) -> bool {
    let mut out = false;
    for k in 0..parts.len() {
        out |= parts[k].0 == kind;
    }
    out
}

/// The place of the first answer of holder j under a number, or the count of answers.
fn place(answers: &[Answer], j: usize, number: u64) -> usize {
    let mut at = 0;
    while at < answers.len() && (answers[at].from != j || answers[at].number != number) {
        at += 1;
    }
    at
}

/// Whether an answer came with no bytes.
fn empty(answer: &Option<Vec<u8>>) -> bool {
    match answer {
        Some(x) => x.is_empty(),
        None => false,
    }
}

/// Drops an empty answer.
fn unless_empty(answer: &mut Option<Vec<u8>>) {
    if empty(answer) {
        *answer = None;
    }
}

/// Counts empty answers as missing.
fn drop_empty(got: &mut [Option<Vec<u8>>]) {
    for j in 0..got.len() {
        unless_empty(&mut got[j]);
    }
}

/// The salt in an answer.
fn salt(x: &[u8]) -> Option<[u8; 64]> {
    if x.len() != 64 {
        return None;
    }
    let mut out = [0; 64];
    out.copy_from_slice(x);
    Some(out)
}

/// The salts of these holders, and those with none.
fn salts(got: &[Option<Vec<u8>>], all: &[usize]) -> (Vec<[u8; 64]>, Blame) {
    let (mut out, mut blame) = (Vec::new(), Blame::default());
    for i in 0..all.len() {
        match salt(bytes(got, all[i])) {
            Some(x) => out.push(x),
            None => blame.fault(all[i], got[all[i]].is_some()),
        }
    }
    (out, blame)
}

/// Appends the names of count items of a batch.
fn name_all(free: &mut Vec<Name>, digest: &Digest, count: usize) {
    for index in 0..count {
        free.push(Name { batch: *digest, index });
    }
}

/// Appends those of the attempts that are kept, and gives their count.
fn name_kept(free: &mut Vec<Name>, stored: &Stored) -> usize {
    let mut count = 0;
    for index in 0..stored.source.order.attempts {
        if stored.attempts[index].is_some() {
            free.push(Name { batch: stored.digest, index });
            count += 1;
        }
    }
    count
}

/// The holders of a queue that are not named.
fn unnamed(late: &[usize], named: Set) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..late.len() {
        if (named >> late[i]) & 1 == 0 {
            out.push(late[i]);
        }
    }
    out
}

/// The place of the first holder of a queue with the fewest stays.
fn fewest(late: &[usize], stays: &[u64]) -> usize {
    let mut out = 0;
    for k in 0..late.len() {
        if stays[late[k]] < stays[late[out]] {
            out = k;
        }
    }
    out
}

/// Lets holders leave the queue until room are left.
fn trim(late: &mut Vec<usize>, stays: &[u64], room: usize) {
    while late.len() > room {
        let out = fewest(late, stays);
        late.remove(out);
    }
}

impl Coordinator {
    /// From the group, the terms of its set-up, the keys for claims and 32 fresh secret bytes, which give all its
    /// coins. Order unless they fit.
    pub fn new(
        (group, terms): (&Group, &Terms),
        claims: &Holders,
        schedule: Schedule,
        fresh: &[u8; 32],
    ) -> Result<Coordinator, Abort> {
        let Some(verifier) = PublicKey::expand(MlDsa65, group.pk()) else { return Err(Abort::Malformed) };
        let (roster, all) = (holder::roster(group, terms, claims)?, group.profile.all());
        if !fits(&schedule) {
            return Err(Abort::Order);
        }
        Ok(Coordinator {
            group: group.clone(),
            terms: *terms,
            roster,
            table: view::offsets(group),
            verifier,
            schedule,
            coins: (Box::new(Zeroizing::new(*fresh)), 0),
            broken: false,
            named: 0,
            late: Vec::new(),
            stays: vec![0; terms.n],
            batches: Vec::new(),
            free: [Vec::new(), Vec::new(), Vec::new()],
            owed: vec![Vec::new(); terms.n],
            number: 0,
            asked: 0,
            counted: vec![0; terms.n],
            written: 0,
            job: Job::None,
            beside: None,
            task: None,
            signing: false,
            docket: Vec::new(),
            riding: vec![Vec::new(); terms.n],
            again: vec![Vec::new(); terms.n],
            choice: Choice { preparers: all, signers: all, audited: 1, certify: false },
            certificates: Vec::new(),
            counts: Counts::default(),
            #[cfg(feature = "lab")]
            lost: None,
        })
    }

    /// Takes another schedule for later steps. Order unless it fits the longest list.
    pub fn reschedule(&mut self, schedule: Schedule) -> Result<(), Abort> {
        if !fits(&schedule) {
            return Err(Abort::Order);
        }
        self.schedule = schedule;
        Ok(())
    }

    /// The choice in force. At first all holders prepare and sign, one attempt is audited, and nothing is certified.
    pub fn choice(&self) -> Choice {
        self.choice
    }

    /// Takes another choice. Order if work is open, or unless it names holders and a count in bounds.
    pub fn choose(&mut self, c: Choice) -> Result<(), Abort> {
        let among = (c.preparers | c.signers) & !self.group.profile.all() == 0;
        if self.busy() || !among || c.audited == 0 || c.audited > audit::MOST {
            return Err(Abort::Order);
        }
        self.choice = c;
        Ok(())
    }

    /// The counts since new.
    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// Hands over the certificates that it has collected, each with the holders that it names.
    pub fn certificates(&mut self) -> Vec<(Set, Vec<u8>)> {
        core::mem::take(&mut self.certificates)
    }

    /// Whether it has stopped for good (see round).
    pub fn stopped(&self) -> bool {
        self.broken
    }

    /// The named holders.
    pub fn named(&self) -> Set {
        self.named
    }

    /// Names the holders that a certificate names, as a new coordinator does before its first letter. Order if work is
    /// open. Test if the certificate does not hold, or if more than f would be named, which stopped tells apart.
    pub fn name(&mut self, certificate: &[u8]) -> Result<Set, Abort> {
        if self.busy() {
            return Err(Abort::Order);
        }
        let named = crate::certificate::judged(&self.group, &self.terms, &self.roster, certificate)?;
        self.settle(Blame { named, late: 0 });
        if self.broken { Err(Abort::Test) } else { Ok(named) }
    }

    /// A new process of a holder has opened a link. Nothing changes if no letter was formed for it yet. Else Order if
    /// work is open or there is no such holder, and otherwise it counts as late and is struck from all items in stock.
    pub fn relink(&mut self, holder: usize) -> Result<(), Abort> {
        if holder < self.terms.n && (self.written >> holder) & 1 == 0 {
            return Ok(());
        }
        if self.busy() || holder >= self.terms.n {
            return Err(Abort::Order);
        }
        self.settle(Blame { named: 0, late: 1 << holder });
        Ok(())
    }

    /// The holders that are neither named nor late.
    pub fn active(&self) -> Set {
        let mut out = self.group.profile.all() & !self.named;
        for i in 0..self.late.len() {
            out &= !(1 << self.late[i]);
        }
        out
    }

    /// The free attempts, kits and coins.
    pub fn free(&self) -> [usize; 3] {
        [self.free[0].len(), self.free[1].len(), self.free[2].len()]
    }

    /// Forgets all work and all items, as the holders do at discard. Names stay.
    pub fn discard(&mut self) {
        (self.job, self.task, self.batches, self.docket) = (Job::None, None, Vec::new(), Vec::new());
        self.beside = None;
        (self.free, self.owed) = ([Vec::new(), Vec::new(), Vec::new()], vec![Vec::new(); self.terms.n]);
        (self.riding, self.again) = (self.owed.clone(), self.owed.clone());
    }

    /// Whether work is open, or it has stopped.
    fn busy(&self) -> bool {
        self.broken || !matches!(self.job, Job::None)
    }

    /// The next 32 bytes of its coins, which also read values of the step that they serve.
    fn draw(&mut self, on: &[u8]) -> [u8; 32] {
        self.coins.1 += 1;
        hash::short(&self.coins.0, "frazil-robust/coins", &[&self.coins.1.to_le_bytes(), on])
    }

    fn owe(&mut self, to: Set, kind: u8, body: &[u8]) {
        for j in 0..self.owed.len() {
            if (to >> j) & 1 == 1 {
                self.owed[j].push((kind, body.to_vec()));
            }
        }
    }

    /// Owes Abandon once, so that a holder that was away for long gets it ahead of the next call for a salt.
    fn owe_abandon(&mut self, to: Set) {
        for j in 0..self.owed.len() {
            if (to >> j) & 1 == 1 && !holds(&self.owed[j], letter::ABANDON) {
                self.owed[j].push((letter::ABANDON, Vec::new()));
            }
        }
    }

    /// The letter to holder j, with what is owed and one part.
    fn letter(&mut self, j: usize, kind: u8, body: Vec<u8>) -> Vec<u8> {
        let mut parts = core::mem::take(&mut self.again[j]);
        parts.append(&mut self.owed[j]);
        let room = parts.len().min(letter::MOST_PARTS - 1);
        self.owed[j] = parts.split_off(room);
        parts.push((kind, body));
        (self.counted[j], self.riding[j]) = sorted(&parts);
        letter::seal(&parts)
    }

    /// Letters with what is owed and one part, which has one body for each holder or one for all.
    fn send(&mut self, job: Job, to: Set, kind: u8, bodies: &[Vec<u8>]) -> Turn {
        let (all, mut out) = (members(to), Vec::new());
        for i in 0..all.len() {
            out.push((all[i], self.letter(all[i], kind, body_for(bodies, i))));
        }
        (self.job, self.asked, self.number) = (job, to, self.number + 1);
        self.written |= to;
        Turn::Send(Letters { number: self.number, to: out })
    }

    /// The free items of a kind whose preparers hold this set.
    fn usable(&self, kind: usize, signers: Set) -> Vec<Name> {
        let mut out = Vec::new();
        for i in 0..self.free[kind].len() {
            if signers & !self.left(&self.free[kind][i]) == 0 {
                out.push(self.free[kind][i]);
            }
        }
        out
    }

    /// T members of a set, the chosen signers first.
    fn pick(&self, among: Set) -> Set {
        let (mut all, mut out) = (members(among & self.choice.signers), 0);
        all.extend_from_slice(&members(among & !self.choice.signers));
        for i in 0..self.group.profile.t.min(all.len()) {
            out |= 1 << all[i];
        }
        out
    }

    /// Starts a batch among the active preparers, with the kits and coins that its attempts are expected to use. Order
    /// if work is open, too few are active, one of them holds 64 batches, or no attempt is left beside the audited ones.
    pub fn prepare(&mut self, attempts: usize, short: bool) -> Result<Turn, Abort> {
        let (order, to) = self.order(attempts, short)?;
        self.signing = false;
        self.owe_abandon(to);
        Ok(self.send(Job::Salts(order, to), to, letter::SALT, &[Vec::new()]))
    }

    /// The batches that holder j has prepared.
    fn held(&self, j: usize) -> usize {
        let mut out = 0;
        for b in 0..self.batches.len() {
            out += (self.batches[b].0.source.preparers() as usize >> j) & 1;
        }
        out
    }

    /// Whether each of these holders has room for a batch.
    fn room(&self, all: &[usize]) -> bool {
        let mut out = true;
        for i in 0..all.len() {
            out &= self.held(all[i]) < MOST_HELD;
        }
        out
    }

    /// The counts and the preparers of this batch.
    pub fn order(&self, attempts: usize, short: bool) -> Result<(Order, Set), Abort> {
        let (to, p, s) = (self.choice.preparers & self.active(), self.group.profile, self.schedule);
        let sizes = self.choice.audited < attempts && attempts <= MOST[0] && self.room(&members(to));
        if self.busy() || (to.count_ones() as usize) < p.t || !sizes {
            return Err(Abort::Order);
        }
        let (slots, signers) = (to.count_ones() as usize - 2 * p.f, self.pick(to));
        let free =
            [self.usable(0, signers).len(), self.usable(1, signers).len(), self.usable(2, signers).len()];
        let used = (attempts - self.choice.audited + free[0] + 1).saturating_sub(s.least);
        let kits = ((used * 5 * (s.width + s.ahead)).div_ceil(8) + s.least).saturating_sub(free[1]);
        let kits = (kits.div_ceil(slots) * slots).min(MOST[1] / slots * slots);
        let coins = (used * 5).div_ceil(8).max(1).saturating_sub(free[2]).min(MOST[2]);
        let order = Order { attempts, kits, coins, short, late: [0; 32] };
        if order.fits() { Ok((order, to)) } else { Err(Abort::Order) }
    }

    /// Starts on a message. Order if work is open.
    pub fn begin(&mut self, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let Some(mu) = mldsa::hash::mu(self.group.tr(), ctx, message) else { return Err(Abort::Malformed) };
        if self.busy() {
            return Err(Abort::Order);
        }
        self.task = Some(mu);
        self.resume()
    }

    /// Goes on with the message in work, as after a batch, or asks for certificates that are due after a signature.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        if self.busy() || (self.task.is_none() && self.docket.is_empty()) {
            return Err(Abort::Order);
        }
        self.signing = true;
        Ok(self.next())
    }

    /// What follows the end of a job.
    fn next(&mut self) -> Turn {
        self.job = Job::None;
        if let Some(exhibit) = self.docket.pop() {
            let (to, body) = (self.group.profile.all() & !self.named, exhibit.body.clone());
            return self.send(Job::Exhibit(exhibit), to, letter::SEAL, &[body]);
        }
        if self.signing
            && let Some(mu) = self.task
        {
            return self.list(&mu);
        }
        Turn::Deliver(self.rest())
    }

    /// The letter with what is owed to holder j.
    fn owed_to(&mut self, j: usize) -> Vec<u8> {
        let mut parts = core::mem::take(&mut self.owed[j]);
        let room = parts.len().min(letter::MOST_PARTS);
        self.owed[j] = parts.split_off(room);
        repeat(&parts, &mut self.again[j]);
        self.written |= 1 << j;
        letter::seal(&parts)
    }

    /// The letters with what is owed to active holders, which need no answer. There are none while work is open.
    pub fn rest(&mut self) -> Letters {
        let (all, mut out, free) = (members(self.active()), Vec::new(), matches!(self.job, Job::None));
        for i in 0..if free { all.len() } else { 0 } {
            if !self.owed[all[i]].is_empty() {
                out.push((all[i], self.owed_to(all[i])));
            }
        }
        self.number += free as u64;
        Letters { number: self.number, to: out }
    }

    /// Takes the first answer of each holder under the last number. A holder with none is late, but not at
    /// seal or at a key that names someone. Test if more than f holders would be named: it then names none of
    /// the new ones, and stops for good. If this round gives the signature, later calls give Order.
    pub fn round(&mut self, answers: &[Answer]) -> Result<Turn, Abort> {
        if matches!(self.job, Job::None) {
            return Err(Abort::Order);
        }
        let got = self.gather(answers);
        let job = core::mem::replace(&mut self.job, Job::None);
        let turn = self.go(job, &got);
        if self.broken && !matches!(turn, Turn::Signed(..)) {
            self.job = Job::None;
            return Err(Abort::Test);
        }
        Ok(turn)
    }

    /// Takes the first and the last part of the answer of holder j, or lets the parts of its letter ride again.
    fn hear_from(&mut self, answers: &[Answer], j: usize, first: &mut Got, last: &mut Got) {
        let at = place(answers, j, self.number);
        if at < answers.len() {
            let parts = self.parts(&answers[at]);
            first[j] = Some(parts[0].clone());
            last[j] = Some(parts[parts.len() - 1].clone());
        } else {
            // The letter may be lost, and these parts do nothing when they come twice.
            let mut again = core::mem::take(&mut self.riding[j]);
            again.append(&mut self.owed[j]);
            self.owed[j] = again;
        }
    }

    /// The answers for the job in work. Those to a list beside it wait there.
    fn gather(&mut self, answers: &[Answer]) -> Got {
        let (all, mut first, mut last) =
            (members(self.asked), vec![None; self.terms.n], vec![None; self.terms.n]);
        for i in 0..all.len() {
            self.hear_from(answers, all[i], &mut first, &mut last);
        }
        let Some(beside) = &mut self.beside else { return last };
        drop_empty(&mut last);
        beside.1 = last;
        first
    }

    fn go(&mut self, job: Job, got: &Got) -> Turn {
        match job {
            Job::Salts(order, to) => self.request(order, to, got),
            Job::Batch(watch) => self.watched(watch, got),
            Job::List(run) => self.step(run, got),
            Job::After(run, stage) => self.after(run, stage, got),
            Job::Trial(trial) => self.try_on(trial, got),
            Job::Exhibit(exhibit) => self.sealed(&exhibit, got),
            Job::None => Turn::Empty,
        }
    }

    fn watched(&mut self, mut watch: Box<Watch>, got: &Got) -> Turn {
        let open = self.group.profile.all() & !self.named;
        let next = watch.round((&self.group, &self.roster), open, got);
        self.follow(watch, next)
    }

    /// The parts of an answer, or one empty part if it is malformed. The answer to a step ahead of another part is empty.
    fn parts(&self, answer: &Answer) -> Vec<Vec<u8>> {
        let Ok(parts) = letter::split(&answer.bytes, self.counted[answer.from]) else {
            return vec![Vec::new()];
        };
        if self.beside.is_none() && parts.len() > 1 && !parts[0].is_empty() {
            vec![Vec::new()]
        } else {
            parts
        }
    }

    fn request(&mut self, order: Order, to: Set, got: &Got) -> Turn {
        let (salts, blame) = salts(got, &members(to));
        let coins = Zeroizing::new(self.draw(salts.as_flattened()));
        if blame.any() == 0
            && let Ok((watch, request)) =
                Watch::new((&self.group, &self.terms), (to, &salts), (&order, self.choice.audited), &coins)
        {
            return self.send(Job::Batch(Box::new(watch)), to, letter::JOIN, &[request]);
        }
        self.broken |= blame.any() == 0;
        self.settle(blame);
        self.next()
    }

    /// Whether a batch in stock has the short name of this digest, which is set.
    fn repeats(&self, digest: &Digest) -> bool {
        let mut out = false;
        for b in 0..if *digest == [0; 64] { 0 } else { self.batches.len() } {
            out |= begins(&self.batches[b].0.digest, &digest[..8]);
        }
        out
    }

    /// Holds the items of a batch as free.
    fn store(&mut self, stored: Stored, preparers: Set) {
        let order = stored.source.order;
        let kept = name_kept(&mut self.free[0], &stored);
        name_all(&mut self.free[1], &stored.digest, order.kits);
        name_all(&mut self.free[2], &stored.digest, order.coins);
        self.batches.push((stored, kept + order.kits + order.coins, preparers));
    }

    fn follow(&mut self, mut watch: Box<Watch>, next: Next) -> Turn {
        let preparers = watch.source.preparers();
        if self.repeats(&watch.digest) {
            watch.digest = [0; 64];
            return self.lose(&watch, Blame::default());
        }
        match next {
            Next::Send(kind, to, bodies) => self.send(Job::Batch(watch), to, kind, &bodies),
            Next::After(before, kind, to, bodies) => {
                self.before(preparers, &before);
                if kind == letter::KEY && self.choice.certify {
                    self.file(&bodies[0]);
                }
                self.send(Job::Batch(watch), to, kind, &bodies)
            }
            Next::Accounts(before, inquiry) => self.summon(&before, *inquiry, trial::Then::Batch(watch)),
            Next::End(named, late) => self.lose(&watch, Blame { named, late }),
            Next::Done(stored, commitments) => {
                self.store(*stored, preparers);
                self.owe(preparers, letter::TAKE, &commitments);
                self.next()
            }
        }
    }

    /// Gives up a batch. Holders that may be ready drop its kits and coins.
    fn lose(&mut self, watch: &Watch, blame: Blame) -> Turn {
        self.counts.lost += 1;
        self.owe_abandon(watch.source.preparers());
        if watch.digest != [0; 64] {
            let name = Name { batch: watch.digest, index: 0 };
            self.owe(watch.source.preparers(), letter::SPEND, &body(&name, &[3], &[], &[]));
        }
        self.settle(blame);
        self.next()
    }

    /// The place of a batch, or the number of batches.
    fn find(&self, digest: &Digest) -> usize {
        let mut b = 0;
        while b < self.batches.len() && self.batches[b].0.digest != *digest {
            b += 1;
        }
        b
    }

    fn stored(&self, name: &Name) -> Option<&Stored> {
        let b = self.find(&name.batch);
        if b < self.batches.len() { Some(&self.batches[b].0) } else { None }
    }

    /// What is kept of an attempt.
    fn attempt(&self, name: &Name) -> Option<&Kept> {
        self.stored(name)?.attempts[name.index].as_ref()
    }

    /// The holders that may sign on an item.
    fn left(&self, name: &Name) -> Set {
        let b = self.find(&name.batch);
        if b < self.batches.len() { self.batches[b].2 } else { 0 }
    }

    /// Counts an item as spent. The preparers are told to drop a batch that is used up.
    fn spend(&mut self, kind: usize, name: &Name) {
        let b = self.find(&name.batch);
        if b < self.batches.len() {
            self.counts.spent[kind] += 1;
            self.batches[b].1 -= 1;
            if self.batches[b].1 == 0 {
                let to = self.batches.remove(b).0.source.preparers();
                self.owe(to, letter::SPEND, &body(name, &[3], &[], &[]));
            }
        }
    }

    /// Puts these holders into the queue, which has room for f less the named ones.
    fn queue(&mut self, new: &[usize]) {
        let room = self.terms.f.saturating_sub(self.named.count_ones() as usize);
        self.late = unnamed(&self.late, self.named);
        for i in 0..new.len() {
            trim(&mut self.late, &self.stays, room);
            self.stays[new[i]] += 1;
            self.late.push(new[i]);
        }
        trim(&mut self.late, &self.stays, room);
    }

    /// Keeps a free item, or spends it if too few preparers are left.
    fn keep(&mut self, kind: usize, name: &Name) {
        if self.left(name).count_ones() as usize >= self.group.profile.t {
            self.free[kind].push(*name);
        } else {
            self.spend(kind, name);
        }
    }

    /// The same for all free items of a kind.
    fn sift(&mut self, kind: usize) {
        let all = core::mem::take(&mut self.free[kind]);
        for i in 0..all.len() {
            self.keep(kind, &all[i]);
        }
    }

    /// Forgets what is owed to named holders.
    fn forget(&mut self) {
        for j in 0..self.owed.len() {
            if (self.named >> j) & 1 == 1 {
                self.owed[j].clear();
                self.again[j].clear();
            }
        }
    }

    /// Names and queues holders, strikes them from all batches, and drops the items that have too few preparers left.
    fn settle(&mut self, blame: Blame) {
        let (hit, f) = (blame.any() & self.active(), self.terms.f);
        if (self.named | blame.named).count_ones() as usize > f {
            self.broken = true;
            return;
        }
        self.named |= blame.named;
        self.queue(&members(hit & !self.named));
        self.counts.events += hit.count_ones() as u64;
        for b in 0..self.batches.len() {
            self.batches[b].2 &= !blame.any();
        }
        self.sift(0);
        self.sift(1);
        self.sift(2);
        self.forget();
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// The attempts that the next dealt batch audits are those of told. It takes the answers of Party::dealt by rank.
    pub fn dealt(&mut self, told: &crate::ideal::Public, answers: &[Vec<u8>]) -> Turn {
        let coins = self.draw(&told.digest);
        let mut watch = Box::new(Watch::dealt(&self.terms, told, &coins));
        let next = watch.dealt_round(&self.group, answers);
        self.signing = false;
        self.follow(watch, next)
    }

    /// Zeroes the first eight bytes of the digests in stock.
    pub fn blank(&mut self) {
        self.batches.iter_mut().for_each(|b| b.0.digest[..8].fill(0));
    }

    /// What is kept of an attempt.
    pub fn kept(&self, name: &Name) -> Option<&Kept> {
        self.attempt(name)
    }

    /// Takes all free attempts (kind 0), kits (1) or coins (2) out of the stock, for lists by hand.
    pub fn take(&mut self, kind: usize) -> Vec<Name> {
        core::mem::take(&mut self.free[kind])
    }

    /// Pick on an attempt at a position.
    pub fn picked(
        &self,
        on: (&Digest, &[u8], &Digest),
        position: usize,
        name: &Name,
    ) -> Option<view::Picked> {
        view::picked((&self.group, &self.table), on, position, &self.kept(name)?.w)
    }
}
