//! The coordinator for one set of preparers. It holds no secret.
use crate::Abort;
use crate::batch::Watch;
use crate::give::unflatten;
use crate::items::Name;
use crate::items::Named;
use crate::items::New;
use crate::items::Order;
use crate::items::Origin;
use crate::items::Seen;
use crate::key::Group;
use crate::party::CLOSE;
use crate::party::MOST_DROPPED;
use crate::party::MOST_HELD;
use crate::party::REPLY;
use crate::party::digests;
use crate::pool::State;
use crate::pool::put_short;
use crate::profile::Code;
use crate::profile::Kind;
use crate::profile::MOST;
use crate::profile::MOST_AT_ONCE;
use crate::profile::Profile;
use crate::rule::Limits;
use crate::sign;
use crate::sign::Facts;
use crate::sign::Flow;
use crate::sign::Script;
use crate::sign::Stage;
use mldsa::PublicKey;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::relay::Relay;

/// A part K, or a free part F.
#[derive(Clone, Copy)]
struct Known {
    name: Name,
    origin: Origin,
    kind: Kind,
    new: New,
    /// The slot of its bits.
    bits: usize,
    state: State,
}

#[derive(Clone, Copy)]
struct Ready {
    name: Name,
    kept: Name,
    facts: Facts,
}

struct Work {
    watch: Option<Watch>,
    order: Order,
}

struct Live {
    request: sign::Request,
    name: Digest,
    kept: Vec<Name>,
    script: Script,
    relay: Relay,
    asks: bool,
    /// The gates that are spent, one bit for each.
    spent: u32,
}

/// Counts of what signing has used.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Runs.
    pub runs: u64,
    /// Attempts that started.
    pub started: u64,
    /// Parts K that were spent.
    pub kept: u64,
    /// Gates that were spent.
    pub gates: u64,
    /// Rounds of Band.
    pub bands: u64,
    /// Releases.
    pub released: u64,
    /// Attempts that their batch closed.
    pub void: u64,
}

/// What follows a round of signing.
pub enum Turn {
    /// A message for each online party.
    Send(Vec<Vec<u8>>),
    /// The signature.
    Signed(Vec<u8>),
    /// No attempt or no gate is ready. If a run has just closed, it holds a Close for each online party, which needs no
    /// answer. After a batch, resume goes on.
    Empty(Vec<Vec<u8>>),
}

/// The coordinator's state.
pub struct Coordinator {
    group: Group,
    key: PublicKey,
    terms: Terms,
    setup: Digest,
    limits: Limits,
    preparers: Set,
    parts: Vec<Known>,
    gates: Vec<Name>,
    ready: Vec<Ready>,
    /// Names that some preparers may still hold, with these preparers.
    stale: Vec<(Name, Set)>,
    /// How many of them the last call for salts listed.
    asked: usize,
    /// The batch that ended last, until signing or a new call for salts goes on from it.
    ended: Option<(Digest, Order)>,
    work: Option<Work>,
    message: Option<([u8; 64], Digest)>,
    live: Option<Box<Live>>,
    approved: Option<Digest>,
    /// The turn of the next leaders, among turns with equal loads.
    turn: usize,
    online: Set,
    approvers: Set,
    /// The attempts of a run.
    pub at_once: usize,
    /// Whether batches make the parts of later batches.
    pub ahead: bool,
    /// What signing has used so far.
    pub counts: Counts,
}

/// The class with the least load, the first from turn on.
fn least(load: &[usize], turn: usize) -> usize {
    let mut out = turn % load.len();
    for i in 0..load.len() {
        if load[(turn + i) % load.len()] < load[out] {
            out = (turn + i) % load.len();
        }
    }
    out
}

fn lesser(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// The least multiple of step that is not under n.
fn whole(n: usize, step: usize) -> usize {
    n.div_ceil(step) * step
}

fn total(list: &[usize]) -> usize {
    let mut out = 0;
    for i in 0..list.len() {
        out += list[i];
    }
    out
}

/// The attempts that each class can serve from free parts, up to most for a class and size in all.
fn served(free: &[Vec<Vec<usize>>; 2], ahead: bool, most: usize, size: usize) -> Vec<usize> {
    let (mut load, mut sum) = (Vec::with_capacity(free[0].len()), 0);
    for c in 0..free[0].len() {
        let both = if ahead { lesser(free[0][c].len(), free[1][c].len()) } else { free[0][c].len() };
        load.push(lesser(lesser(both, most), size - sum));
        sum += load[c];
    }
    load
}

/// For each class the parts that its attempts lack, and the free parts that they leave.
fn gaps(load: &[usize], free: &[Vec<usize>]) -> (Vec<usize>, Vec<usize>) {
    let (mut new, mut left) = (Vec::with_capacity(load.len()), Vec::with_capacity(load.len()));
    for c in 0..load.len() {
        new.push(load[c].saturating_sub(free[c].len()));
        left.push(free[c].len().saturating_sub(load[c]));
    }
    (new, left)
}

/// The parts K that attempts free: two of three.
fn freed(load: &[usize]) -> usize {
    let mut out = 0;
    for c in 0..load.len() {
        out += 2 * load[c] / 3;
    }
    out
}

/// The salts, or Malformed if one has another length.
fn take_salts(salts: &[Vec<u8>]) -> Result<Vec<Digest>, Abort> {
    let (mut out, mut good) = (vec![[0; 64]; salts.len()], true);
    for i in 0..salts.len() {
        if salts[i].len() == 64 {
            out[i].copy_from_slice(&salts[i]);
        } else {
            good = false;
        }
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// The names that a preparer should drop, among the first count.
fn listed(stale: &[(Name, Set)], count: usize, j: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..count {
        if (stale[i].1 >> j) & 1 == 1 {
            put_short(&mut out, &stale[i].0);
        }
    }
    out
}

/// The new items from the last one on, and then the old ones.
fn ahead_of<T: Copy>(new: &[T], old: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(new.len() + old.len());
    for i in 0..new.len() {
        out.push(new[new.len() - 1 - i]);
    }
    out.extend_from_slice(old);
    out
}

/// Whether one of these names belongs to the batch.
fn any_within(names: &[Name], batch: &Option<Digest>) -> bool {
    let mut out = false;
    for i in 0..names.len() {
        out |= within(&names[i], batch);
    }
    out
}

/// Whether a name belongs to the batch, if there is one.
fn within(name: &Name, batch: &Option<Digest>) -> bool {
    match batch {
        Some(batch) => name.batch == *batch,
        None => false,
    }
}

fn carries(carried: &[(Name, Kind)], part: &Known) -> bool {
    let mut out = false;
    for i in 0..carried.len() {
        out |= (carried[i].0 == part.name) & (carried[i].1 == part.kind);
    }
    out
}

/// Whether each answer has one MAC for each other online party, or none from a helper.
fn sized(all: &[usize], approvers: Set, answers: &[Vec<u8>]) -> bool {
    let mut good = true;
    for j in 0..all.len() {
        good &= answers[j].len() == 32 * ((approvers >> all[j]) & 1) as usize * (all.len() - 1);
    }
    good
}

/// Adds the MACs of the party with rank j to the sums toward the others.
fn add_macs(out: &mut [Vec<u8>], j: usize, answer: &[u8]) {
    for b in 0..answer.len() {
        out[b / 32 + (b / 32 >= j) as usize][b % 32] ^= answer[b];
    }
}

/// The replies, each after the byte of its kind.
fn marked(replies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(replies.len());
    for i in 0..replies.len() {
        let mut one = Vec::with_capacity(1 + replies[i].len());
        one.push(REPLY);
        one.extend_from_slice(&replies[i]);
        out.push(one);
    }
    out
}

/// Whether T preparers are online and n_S of these approve.
fn fit(p: &Profile, preparers: Set, online: Set, approvers: Set) -> bool {
    let sizes = online.count_ones() as usize == p.t && approvers.count_ones() as usize == p.approvers;
    sizes && online & !preparers == 0 && approvers & !online == 0
}

impl Coordinator {
    /// For a key, a set-up with its name, and the parties. Order if they do not fit.
    pub fn new(
        group: &Group,
        terms: &Terms,
        setup: &Digest,
        preparers: Set,
        online: Set,
        approvers: Set,
    ) -> Result<Coordinator, Abort> {
        let key = PublicKey::with_matrix(mldsa::Set::MlDsa65, &group.pk, &group.a, &group.tr);
        let (p, Some(key)) = (&group.profile, key) else { return Err(Abort::Order) };
        let sets = preparers.count_ones() as usize == p.m && fit(p, preparers, online, approvers);
        if !p.valid() || !p.fits(terms) || !sets || preparers >> p.n != 0 {
            return Err(Abort::Order);
        }
        Ok(Coordinator {
            group: group.clone(),
            key,
            terms: *terms,
            setup: *setup,
            limits: Limits::ALL,
            preparers,
            parts: Vec::new(),
            gates: Vec::new(),
            ready: Vec::new(),
            stale: Vec::new(),
            asked: 0,
            ended: None,
            work: None,
            message: None,
            live: None,
            approved: None,
            turn: 0,
            online,
            approvers,
            at_once: 1,
            ahead: false,
            counts: Counts::default(),
        })
    }

    /// The online parties and the approvers.
    pub fn sets(&self) -> (Set, Set) {
        (self.online, self.approvers)
    }

    /// Takes other sets for later runs. Order if they do not fit, while a run or a batch is in work, and for another
    /// online set under a fixed profile while it knows items, since these keep theirs.
    pub fn choose(&mut self, online: Set, approvers: Set) -> Result<(), Abort> {
        let (p, held) = (&self.group.profile, self.parts.len() + self.gates.len() + self.ready.len());
        let moves = p.fixed & (online != self.online) & (held > 0);
        if !fit(p, self.preparers, online, approvers) | moves | self.live.is_some() | self.work.is_some() {
            return Err(Abort::Order);
        }
        (self.online, self.approvers, self.approved) = (online, approvers, None);
        Ok(())
    }

    /// The call for salts, for each preparer, with the names that it should drop. The lists are forgotten once all
    /// salts are in.
    pub fn ask(&mut self) -> Vec<Vec<u8>> {
        let (all, mut out) = (members(self.preparers), Vec::new());
        (self.asked, self.ended) = (lesser(self.stale.len(), MOST_DROPPED), None);
        for j in 0..all.len() {
            out.push(listed(&self.stale, self.asked, all[j]));
        }
        out
    }

    /// The classes of parts that go together, which are the turns of leaders or else the slots.
    fn classes(&self) -> (usize, bool) {
        let p = &self.group.profile;
        if let Code::Leaders(_) = p.code() { (p.m, true) } else { (p.slots, false) }
    }

    /// The free parts of a kind, class by class.
    fn free(&self, kind: Kind) -> Vec<Vec<usize>> {
        let (classes, leaders) = self.classes();
        let mut out = vec![Vec::new(); classes];
        for i in 0..self.parts.len() {
            let part = self.parts[i];
            let class = if leaders { part.new.turn } else { part.new.slot };
            if part.kind == kind && part.state == State::Free {
                out[class].push(i);
            }
        }
        out
    }

    /// Raises the loads by count in all, the least one first.
    fn spread(&mut self, load: &mut [usize], count: usize) {
        for _ in 0..count {
            let c = least(load, self.turn);
            load[c] += 1;
            self.turn = c + 1;
        }
    }

    /// How many attempts a class gets. With ahead, attempts take free parts only.
    fn loads(&mut self, size: usize, free: &[Vec<Vec<usize>>; 2], ahead: bool) -> Vec<usize> {
        let (classes, leaders) = self.classes();
        let most = if leaders { size } else { size / self.group.profile.slots };
        let mut load = served(free, ahead, most, size);
        if ahead && !leaders {
            load = vec![load[least(&load, 0)]; classes];
        }
        if !ahead {
            let more = size - total(&load);
            self.spread(&mut load, more);
        }
        load
    }

    /// How many new parts K (side 0) or F a class gets. Parts for later fill the slots evenly, and go where few are
    /// left.
    fn parts_for(
        &mut self,
        size: usize,
        load: &[usize],
        free: &[Vec<usize>],
        ahead: bool,
        side: usize,
    ) -> Vec<usize> {
        let ((mut new, mut left), slots) = (gaps(load, free), self.group.profile.slots);
        let (count, have) = (total(&new), total(&left) + (1 - side) * freed(load));
        let goal = if ahead { (size + (1 - side) * load.len()).saturating_sub(have) } else { count };
        for _ in count..lesser(whole(goal, slots), MOST / slots * slots) {
            let c = least(&left, self.turn);
            left[c] += 1;
            new[c] += 1;
            self.turn = c + 1;
        }
        new
    }

    /// How many attempts and how many new parts of each kind a class gets.
    fn shares(
        &mut self,
        size: usize,
        free: &[Vec<Vec<usize>>; 2],
        ahead: bool,
    ) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
        let load = self.loads(size, free, ahead);
        let kept = self.parts_for(size, &load, &free[0], ahead, 0);
        let fresh = self.parts_for(size, &load, &free[1], ahead, 1);
        (load, kept, fresh)
    }

    /// Part i of a class: a free part, which it locks, or else a new one, where the new ones start at first.
    fn pick(&mut self, free: &[usize], i: usize, first: usize) -> Named {
        if i < free.len() {
            self.parts[free[i]].state = State::Locked;
            Named::Carried(self.parts[free[i]].name)
        } else {
            Named::New(first + i - free.len())
        }
    }

    /// Adds count attempts on the free parts of a class and on new ones.
    fn attempts(
        &mut self,
        order: &mut Order,
        count: usize,
        kept: &[usize],
        fresh: &[usize],
        first: [usize; 2],
    ) {
        for i in 0..count {
            let k = self.pick(kept, i, first[0]);
            let f = self.pick(fresh, i, first[1]);
            order.attempts.push([k, f]);
        }
    }

    /// The parts and attempts of the next batch, which carries free parts.
    fn parts(&mut self, size: usize) -> Order {
        let p = self.group.profile;
        let free = [self.free(Kind::Kept), self.free(Kind::Fresh)];
        let mut shares = self.shares(size, &free, self.ahead);
        // Free parts K and F may lie in different classes.
        if total(&shares.0) + total(&shares.1) + total(&shares.2) == 0 {
            shares = self.shares(size, &free, false);
        }
        let ((load, kept, fresh), (classes, leaders)) = (shares, self.classes());
        let online = if p.fixed && p.t < p.m { self.online } else { 0 };
        let mut order = Order { online, kept: Vec::new(), fresh: Vec::new(), attempts: Vec::new(), gates: 0 };
        for c in 0..classes {
            let new = if leaders { New { turn: c, slot: 0 } } else { New { turn: 0, slot: c } };
            let first = [order.kept.len(), order.fresh.len()];
            order.kept.resize(first[0] + kept[c], new);
            order.fresh.resize(first[1] + fresh[c], new);
            self.attempts(&mut order, load[c], &free[0][c], &free[1][c], first);
        }
        order
    }

    /// The order of the next batch and the request.
    fn order(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<(Order, Request), Abort> {
        let (p, lacking) = (self.group.profile, attempts.saturating_sub(self.ready.len()));
        if self.work.is_some() | (attempts == 0) | (lacking > MOST) {
            return Err(Abort::Order);
        }
        let size = whole(if lacking == 0 { 1 } else { lacking }, p.slots);
        if size > MOST || self.ready.len() > MOST_HELD / 4 - size {
            return Err(Abort::Order);
        }
        let list = take_salts(salts)?;
        if list.len() != p.m {
            return Err(Abort::Malformed);
        }
        self.stale = self.stale[self.asked..].to_vec();
        self.asked = 0;
        let mut order = self.parts(size);
        // One attempt in five spends a gate, or one in three if Mark on K and F stands beside the Verdict that does. The
        // pool holds more, so that gates seldom run out first.
        let (all, share) = (self.ready.len() + order.attempts.len(), if p.flat && !p.fixed { 3 } else { 4 });
        let wanted = all.div_ceil(share) + all / (3 * share);
        order.gates = lesser(wanted.saturating_sub(self.gates.len()), MOST);
        let (kid, setup, preparers) = (self.group.kid, self.setup, self.preparers);
        let request = Request { kid, setup, preparers, outsiders: 0, body: order.encode(), salts: list };
        Ok((order, request))
    }

    fn find(&self, name: &Name) -> Option<usize> {
        let mut out = None;
        for i in 0..self.parts.len() {
            if self.parts[i].name == *name {
                out = Some(i);
            }
        }
        out
    }

    fn carried(&self, order: &Order) -> Vec<(Origin, New)> {
        let (names, mut out) = (order.carried(), Vec::new());
        for i in 0..names.len() {
            if let Some(at) = self.find(&names[i].0) {
                out.push((self.parts[at].origin, self.parts[at].new));
            }
        }
        out
    }

    /// The request for a batch that brings the ready attempts up to this many, in whole slots, from the salts of all
    /// preparers. It makes one attempt at the least, or with ahead parts for later. Order if more than MOST_HELD / 4
    /// attempts would be ready, which leaves room for their parts and gates at parties that hold no other pool.
    pub fn request(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (order, request) = self.order(attempts, salts)?;
        match Watch::new(&self.group, &self.terms, &request, &order, &self.carried(&order)) {
            Ok(watch) => {
                self.work = Some(Work { watch: Some(watch), order });
                Ok(request.encode())
            }
            Err(why) => {
                self.fail();
                Err(why)
            }
        }
    }

    /// Takes the messages of all preparers. It gives the replies, and whether they are those to Verdict. It then counts
    /// the batch as passed, until the caller reports with fail that a preparer did not pass. An error fails the batch.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some(Work { watch: Some(watch), .. }) = &mut self.work else { return Err(Abort::Order) };
        let replies = match watch.round(messages) {
            Ok(replies) => replies,
            Err(why) => {
                self.fail();
                return Err(why);
            }
        };
        match watch.seen() {
            Some(seen) => self.end(seen, replies),
            None => Ok((replies, false)),
        }
    }

    /// Whether the run in work names an item of this batch.
    fn runs_on(&self, batch: &Option<Digest>) -> bool {
        match &self.live {
            Some(live) => any_within(&live.request.attempts, batch) | any_within(&live.request.gates, batch),
            None => false,
        }
    }

    /// Whether a part, a gate or an attempt of the batch with this last digest is known.
    fn knows(&self, batch: &Option<Digest>) -> bool {
        let mut out = any_within(&self.gates, batch) | self.runs_on(batch);
        for i in 0..self.parts.len() {
            out |= within(&self.parts[i].name, batch);
        }
        for i in 0..self.ready.len() {
            out |= within(&self.ready[i].name, batch);
        }
        out
    }

    /// The pass. Used if the batch came before, so that its names are taken.
    fn end(&mut self, seen: Seen, replies: Vec<Vec<u8>>) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        if self.knows(&Some(seen.digest)) {
            self.fail();
            return Err(Abort::Used);
        }
        self.pass(seen);
        Ok((replies, true))
    }

    /// Notes the new parts of a kind that give an output, as locked.
    fn note_parts(&mut self, order: &Order, seen: &Seen, kind: Kind, list: &[New], made: &[bool]) {
        for i in 0..list.len() {
            let (bits, index) = (self.group.profile.bit_slot(i, list.len()), order.index(kind, i));
            let origin = Origin { rid: seen.rid, index, preparers: self.preparers, online: order.online };
            let (name, state) = (Name { batch: seen.digest, index }, State::Locked);
            if made[i] {
                self.parts.push(Known { name, origin, kind, new: list[i], bits, state });
            }
        }
    }

    /// Takes a part out.
    fn take_part(&mut self, name: &Name) -> Option<Known> {
        match self.find(name) {
            Some(at) => Some(self.parts.swap_remove(at)),
            None => None,
        }
    }

    /// Attempt k takes its F and binds its K, or gives None.
    fn bind(&mut self, order: &Order, seen: &Seen, k: usize) -> Option<Ready> {
        let name = Name { batch: seen.digest, index: order.index(Kind::Low, k) };
        let (first, fresh) =
            (order.name(&seen.digest, k, 0), self.take_part(&order.name(&seen.digest, k, 1)));
        if let (true, Some(fresh), Some(at)) = (seen.attempts[k], fresh, self.find(&first)) {
            let kept = self.parts[at];
            let index = [name.index, kept.name.index, fresh.name.index];
            let bits = [self.group.profile.bit_slot(k, order.attempts.len()), kept.bits, fresh.bits];
            let facts = Facts { rid: seen.rid, index, bits, long: [kept.new.slot, fresh.new.slot] };
            self.parts[at].state = State::Bound(name);
            Some(Ready { name, kept: first, facts })
        } else {
            None
        }
    }

    /// The attempts that are ready, in the order of the batch.
    fn bind_all(&mut self, order: &Order, seen: &Seen) -> Vec<Ready> {
        let mut out = Vec::with_capacity(order.attempts.len());
        for k in 0..order.attempts.len() {
            match self.bind(order, seen, k) {
                Some(ready) => out.push(ready),
                None => self.counts.void += 1,
            }
        }
        out
    }

    fn free_locked(&mut self) {
        for i in 0..self.parts.len() {
            if self.parts[i].state == State::Locked {
                self.parts[i].state = State::Free;
            }
        }
    }

    fn pass(&mut self, seen: Seen) {
        let Some(Work { order, .. }) = self.work.take() else { return };
        self.note_parts(&order, &seen, Kind::Kept, &order.kept, &seen.kept);
        self.note_parts(&order, &seen, Kind::Fresh, &order.fresh, &seen.fresh);
        let (ready, mut gates) = (self.bind_all(&order, &seen), Vec::with_capacity(order.gates));
        self.ready = ahead_of(&ready, &self.ready);
        self.free_locked();
        for i in 0..order.gates {
            gates.push(Name { batch: seen.digest, index: order.gate(i) });
        }
        self.gates = ahead_of(&gates, &self.gates);
        self.ended = Some((seen.digest, order));
    }

    /// Lists the first count names of a batch for all preparers to drop.
    fn give_up(&mut self, batch: &Digest, count: usize) {
        for index in 0..count {
            self.stale.push((Name { batch: *batch, index }, self.preparers));
        }
    }

    /// Drops the locked and the carried parts, which all preparers should drop too, and those of the batch.
    fn drop_parts(&mut self, batch: &Option<Digest>, carried: &[(Name, Kind)]) {
        let parts = core::mem::take(&mut self.parts);
        for i in 0..parts.len() {
            if parts[i].state == State::Locked || carries(carried, &parts[i]) {
                self.stale.push((parts[i].name, self.preparers));
            } else if !within(&parts[i].name, batch) {
                self.parts.push(parts[i]);
            }
        }
    }

    fn drop_gates(&mut self, batch: &Option<Digest>) {
        let gates = core::mem::take(&mut self.gates);
        for i in 0..gates.len() {
            if !within(&gates[i], batch) {
                self.gates.push(gates[i]);
            }
        }
    }

    fn drop_ready(&mut self, batch: &Option<Digest>) {
        let ready = core::mem::take(&mut self.ready);
        for i in 0..ready.len() {
            if !within(&ready[i].name, batch) {
                self.ready.push(ready[i]);
            }
        }
    }

    /// Counts the batch in work as failed, which drops the parts that it carried. After the replies to Verdict, and
    /// before the next ask, begin, resume or round, it takes the pass back and drops what the batch names.
    pub fn fail(&mut self) {
        self.work = None;
        let (mut batch, mut carried) = (None, Vec::new());
        if let Some((digest, order)) = self.ended.take() {
            (batch, carried) = (Some(digest), order.carried());
            self.give_up(&digest, order.gate(order.gates));
        }
        self.drop_parts(&batch, &carried);
        self.drop_gates(&batch);
        self.drop_ready(&batch);
    }

    /// Forgets all items and attempts, as when the parties discard theirs.
    pub fn discard(&mut self) {
        (self.work, self.live, self.message, self.ended, self.approved) = (None, None, None, None, None);
        self.parts.clear();
        self.gates.clear();
        self.ready.clear();
        self.stale.clear();
        self.asked = 0;
    }

    /// Frees a part K of a run that closes, or takes it out and lists it as gone.
    fn release_part(&mut self, name: &Name, fault: bool, gone: &mut Vec<Name>) {
        if let Some(at) = self.find(name) {
            if fault || self.parts[at].state == State::Spent {
                gone.push(self.parts.swap_remove(at).name);
            } else {
                self.parts[at].state = State::Free;
            }
        }
    }

    fn release_parts(&mut self, kept: &[Name], fault: bool, gone: &mut Vec<Name>) {
        for a in 0..kept.len() {
            self.release_part(&kept[a], fault, gone);
        }
    }

    /// The same for its gates, of which spent marks some.
    fn release_gates(&mut self, gates: &[Name], spent: u32, fault: bool, gone: &mut Vec<Name>) {
        for g in 0..gates.len() {
            if fault || (spent >> g) & 1 == 1 {
                gone.push(gates[g]);
            } else {
                self.gates.push(gates[g]);
            }
        }
    }

    /// Lists names for these preparers to drop.
    fn list(&mut self, gone: &[Name], to: Set) {
        for i in 0..gone.len() {
            if to != 0 {
                self.stale.push((gone[i], to));
            }
        }
    }

    /// Closes the run in work. After a fault all preparers drop what it names, and else those that were offline drop
    /// what it has used.
    fn close(&mut self, fault: bool) {
        let Some(live) = self.live.take() else { return };
        let to = if fault { self.preparers } else { self.preparers & !live.request.online };
        let mut gone = live.request.attempts.clone();
        self.release_parts(&live.kept, fault, &mut gone);
        self.release_gates(&live.request.gates, live.spent, fault, &mut gone);
        self.list(&gone, to);
        if fault {
            self.approved = None;
        }
    }

    /// Gives up the run in work, as after a timeout or a refusal. resume or begin may follow.
    pub fn abandon(&mut self) {
        self.close(true);
    }

    /// Begins on a message, which the approvers' callers approve. It gives up a run in work, whose last replies may not
    /// have arrived. Malformed for a context above 255 bytes.
    pub fn begin(&mut self, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let Some(both) = digests(&self.group, ctx, message) else { return Err(Abort::Malformed) };
        let closes = self.live.is_some();
        self.close(true);
        (self.message, self.approved) = (Some(both), None);
        self.start(closes)
    }

    /// Starts the next run on the message.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        self.start(false)
    }

    /// Takes the next count attempts, which are ready: their names, what all know of them, and their parts K.
    fn next(&mut self, count: usize) -> (Vec<Name>, Vec<Facts>, Vec<Name>) {
        let (mut names, mut facts, mut kept, all) = (Vec::new(), Vec::new(), Vec::new(), self.ready.len());
        for i in 0..count {
            let next = self.ready[all - 1 - i];
            names.push(next.name);
            facts.push(next.facts);
            kept.push(next.kept);
        }
        self.ready.truncate(all - count);
        (names, facts, kept)
    }

    /// Starts the next run on the message. closes says that the parties still hold a run.
    fn start(&mut self, closes: bool) -> Result<Turn, Abort> {
        let (Some((mu, message)), None) = (self.message, &self.live) else { return Err(Abort::Order) };
        self.ended = None;
        let wanted = if self.at_once == 0 { 1 } else { lesser(self.at_once, MOST_AT_ONCE) };
        let count = lesser(wanted, self.ready.len());
        // A second gate serves if the first attempt closes at the count, and a third one would almost never.
        let gates = lesser(lesser(self.gates.len(), count), 2);
        if gates == 0 {
            return Ok(Turn::Empty(vec![vec![CLOSE]; closes as usize * self.group.profile.t]));
        }
        let (online, approvers, approved) = (self.online, self.approvers, self.approved);
        let (left, (attempts, facts, kept)) = (self.gates.len() - gates, self.next(count));
        let named = self.gates[left..].to_vec();
        self.gates.truncate(left);
        let request = sign::Request { online, approvers, mu, message, approved, attempts, gates: named };
        let (script, plan) = Script::new(&self.group, &self.terms, &request, &facts, self.limits)?;
        let (name, out) = (request.name(&self.group.kid, &self.setup), request.start());
        let (relay, asks) = (Relay::open(plan, &name), self.group.profile.approval & approved.is_none());
        self.live = Some(Box::new(Live { request, name, kept, script, relay, asks, spent: 0 }));
        self.counts.runs += 1;
        self.counts.started += count as u64;
        Ok(Turn::Send(vec![out; online.count_ones() as usize]))
    }

    /// The sums of the MACs of approval.
    fn sums(request: &sign::Request, answers: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let all = members(request.online);
        let mut out = vec![vec![0; 32]; all.len()];
        if answers.len() != all.len() || !sized(&all, request.approvers, answers) {
            return Err(Abort::Malformed);
        }
        for j in 0..all.len() {
            add_macs(&mut out, j, &answers[j]);
        }
        Ok(out)
    }

    /// Takes the answers of all online parties. An error gives up the run, and resume or begin may follow.
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let turn = self.take(answers);
        if turn.is_err() {
            self.close(true);
        }
        turn
    }

    /// Marks the part K with this name as spent.
    fn spend_part(&mut self, name: &Name) {
        for i in 0..self.parts.len() {
            if self.parts[i].name == *name {
                self.parts[i].state = State::Spent;
                self.counts.kept += 1;
            }
        }
    }

    /// Marks and counts what the next messages spend.
    fn spend(&mut self, live: &mut Live) {
        if live.script.spend_gate && (live.spent >> live.script.gate()) & 1 == 0 {
            live.spent |= 1 << live.script.gate();
            self.counts.gates += 1;
        }
        self.counts.bands += (live.script.stage == Stage::Band) as u64;
        for k in 0..live.script.spend.len() {
            self.spend_part(&live.kept[live.script.spend[k]]);
        }
    }

    /// The replies of a round, and whether the run goes on, closes or has released.
    fn relay(&mut self, live: &mut Live, answers: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, Flow), Abort> {
        if live.asks {
            let replies = Coordinator::sums(&live.request, answers)?;
            (live.asks, self.approved) = (false, Some(live.name));
            return Ok((replies, Flow::Send(None)));
        }
        let replies = live.relay.round(answers)?;
        match live.script.next(&self.group, &live.relay)? {
            Flow::Send(None) => {}
            Flow::Send(Some(plan)) => live.relay.grow(*plan)?,
            other => return Ok((replies, other)),
        }
        self.spend(live);
        Ok((replies, Flow::Send(None)))
    }

    fn take(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let Some(mut live) = self.live.take() else { return Err(Abort::Order) };
        let out = self.relay(&mut live, answers);
        self.live = Some(live);
        match out? {
            (replies, Flow::Send(_)) => Ok(Turn::Send(marked(&replies))),
            (_, Flow::Close) => {
                self.close(false);
                self.start(true)
            }
            (_, Flow::Released) => self.finish(),
        }
    }

    /// The signature on the response, and whether Verify accepts it.
    fn signature(&self, live: &Live) -> (Vec<u8>, bool) {
        let (t, mut z) = (&live.script.tries[live.script.current], [[0; 256]; 5]);
        unflatten(&live.script.opened(&live.relay), &mut z);
        let mut sig = vec![0; mldsa::Set::MlDsa65.sig_len()];
        let made = self.key.assemble_for(&t.c, &t.c_tilde, &z, &t.w1, &mut sig);
        let good = made && self.key.verify_mu(&live.request.mu, &sig);
        (sig, good)
    }

    /// The signature, if Verify accepts it.
    fn finish(&mut self) -> Result<Turn, Abort> {
        let Some(live) = &self.live else { return Err(Abort::Order) };
        let (sig, good) = self.signature(live);
        self.counts.released += 1;
        self.close(!good);
        self.approved = None;
        if !good {
            return Err(Abort::Test);
        }
        self.message = None;
        Ok(Turn::Signed(sig))
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// Changes the rules and the bound on hints.
    pub fn set_limits(&mut self, limits: Limits) {
        self.limits = limits;
    }

    /// The request for a batch that a trusted party runs, with its order.
    pub fn request_ideal(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<(Vec<u8>, Order), Abort> {
        let (order, request) = self.order(attempts, salts)?;
        self.work = Some(Work { watch: None, order: order.clone() });
        Ok((request.encode(), order))
    }

    /// Ends such a batch.
    pub fn pass_ideal(&mut self, seen: Seen) {
        self.pass(seen);
    }

    /// The attempts that are ready and the gates that are free, the next ones last.
    pub fn ready(&self) -> (Vec<Name>, &[Name]) {
        (self.ready.iter().map(|r| r.name).collect(), &self.gates)
    }

    /// The request, the script and the relay of the run in work.
    pub fn live(&self) -> Option<(&sign::Request, &Script, &Relay)> {
        self.live.as_ref().map(|l| (&l.request, &l.script, &l.relay))
    }
}
