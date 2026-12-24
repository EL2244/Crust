//! What a party holds in memory between batches, under the rules on items. An item that is not held counts as spent.
use crate::Abort;
use crate::items::Gate;
use crate::items::Low;
use crate::items::Made;
use crate::items::Name;
use crate::items::Near;
use crate::items::Order;
use crate::items::Part;
use crate::profile::Kind;
use crate::rule;
use crate::rule::Limits;
use seed_engine::Set;
use seed_engine::hash::Digest;

/// The state of a held part or gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    /// It may join a batch or a run.
    Free,
    /// The batch in work names the part, or the run in work names the gate.
    Locked,
    /// The part is bound to this attempt.
    Bound(Name),
    /// The run in work reads it, and erases it when it closes.
    Spent,
}

/// A held part or gate.
pub struct Held<T> {
    pub name: Name,
    pub item: T,
    pub state: State,
}

/// An attempt that is not closed.
pub struct Attempt {
    pub name: Name,
    pub low: Low,
    pub kept: Name,
    pub fresh: Part,
    /// Whether it has left ready.
    pub started: bool,
}

/// Parts, gates and attempts.
#[derive(Default)]
pub struct Pool {
    pub parts: Vec<Held<Part>>,
    pub gates: Vec<Held<Gate>>,
    pub attempts: Vec<Attempt>,
    /// Whether the run in work has lost an attempt or an item, so that it must close.
    pub broken: bool,
}

/// The place of an item.
pub fn find<T>(list: &[Held<T>], name: &Name) -> Option<usize> {
    let mut out = None;
    for i in 0..list.len() {
        if list[i].name == *name {
            out = Some(i);
        }
    }
    out
}

/// Whether ten bytes, the first eight of the digest and the index, fit a name.
pub fn fits(name: &Name, short: &[u8]) -> bool {
    name.batch[..8] == short[..8] && name.index == short[8] as usize + 256 * short[9] as usize
}

/// These ten bytes.
pub fn put_short(out: &mut Vec<u8>, name: &Name) {
    out.extend_from_slice(&name.batch[..8]);
    out.extend_from_slice(&(name.index as u16).to_le_bytes());
}

fn near_bits(near: &Near) -> usize {
    10 * (near.a.len() + near.b.len() + near.zeta.len())
        + 64 * (near.lambda.len() + near.high.len() + near.low.len())
}

fn part_bits(part: &Part) -> usize {
    23 * (part.y.len() * (1 + part.summands.len()) + part.own.len()) + near_bits(&part.near)
}

fn low_bits(low: &Low) -> usize {
    let mut bits = near_bits(&low.near);
    for s in 0..low.w1.len() {
        bits += 64 * low.w1[s].len();
    }
    bits
}

impl Pool {
    /// Bytes of all values, packed.
    pub fn bytes(&self) -> usize {
        let mut bits = 0;
        for i in 0..self.parts.len() {
            bits += part_bits(&self.parts[i].item);
        }
        for i in 0..self.gates.len() {
            bits += 23 * self.gates[i].item.m.len();
        }
        for i in 0..self.attempts.len() {
            bits += part_bits(&self.attempts[i].fresh) + low_bits(&self.attempts[i].low);
        }
        bits / 8
    }

    /// The place of the first attempt that fits these ten bytes.
    pub fn first_attempt(&self, short: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.attempts.len() {
            if out.is_none() && fits(&self.attempts[i].name, short) {
                out = Some(i);
            }
        }
        out
    }

    /// The place of the first gate that fits.
    pub fn first_gate(&self, short: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.gates.len() {
            if out.is_none() && fits(&self.gates[i].name, short) {
                out = Some(i);
            }
        }
        out
    }

    /// Whether an item, an attempt or its K has a name in the batch with this last digest.
    pub fn knows(&self, batch: &Digest) -> bool {
        let mut out = false;
        for i in 0..self.parts.len() {
            out |= self.parts[i].name.batch == *batch;
        }
        for i in 0..self.gates.len() {
            out |= self.gates[i].name.batch == *batch;
        }
        for i in 0..self.attempts.len() {
            out |= (self.attempts[i].name.batch == *batch) | (self.attempts[i].kept.batch == *batch);
        }
        out
    }

    /// The place of an attempt.
    pub fn attempt(&self, name: &Name) -> Option<usize> {
        let mut out = None;
        for i in 0..self.attempts.len() {
            if self.attempts[i].name == *name {
                out = Some(i);
            }
        }
        out
    }

    /// Closes an attempt, which erases its F and frees its K if this is still bound.
    fn close(&mut self, at: usize) {
        let gone = self.attempts.swap_remove(at);
        self.broken |= gone.started;
        self.unbind(gone.name);
    }

    fn unbind(&mut self, attempt: Name) {
        for i in 0..self.parts.len() {
            if self.parts[i].state == State::Bound(attempt) {
                self.parts[i].state = State::Free;
            }
        }
    }

    fn close_named(&mut self, name: &Name) {
        if let Some(at) = self.attempt(name) {
            self.close(at);
        }
    }

    fn close_holder(&mut self, state: State) {
        self.broken |= state == State::Spent;
        if let State::Bound(name) = state {
            self.close_named(&name);
        }
    }

    fn close_started(&mut self) {
        let mut at = 0;
        while at < self.attempts.len() {
            if self.attempts[at].started {
                self.close(at);
            } else {
                at += 1;
            }
        }
    }

    fn erase_spent_parts(&mut self) {
        let mut at = 0;
        while at < self.parts.len() {
            if self.parts[at].state == State::Spent {
                self.parts.swap_remove(at);
            } else {
                at += 1;
            }
        }
    }

    fn erase_spent_gates(&mut self) {
        let mut at = 0;
        while at < self.gates.len() {
            if self.gates[at].state == State::Spent {
                self.gates.swap_remove(at);
            } else {
                self.gates[at].state = State::Free;
                at += 1;
            }
        }
    }

    /// Closes the run in work: its attempts close, spent items are erased and locked gates are free.
    pub fn close_run(&mut self) {
        self.close_started();
        self.erase_spent_parts();
        self.erase_spent_gates();
        self.broken = false;
    }

    fn drop_parts(&mut self, short: &[u8]) {
        let mut at = 0;
        while at < self.parts.len() {
            if fits(&self.parts[at].name, short) {
                let gone = self.parts.swap_remove(at);
                self.close_holder(gone.state);
            } else {
                at += 1;
            }
        }
    }

    fn drop_gates(&mut self, short: &[u8]) {
        let mut at = 0;
        while at < self.gates.len() {
            if fits(&self.gates[at].name, short) {
                let gone = self.gates.swap_remove(at);
                self.broken |= gone.state != State::Free;
            } else {
                at += 1;
            }
        }
    }

    fn drop_attempts(&mut self, short: &[u8]) {
        let mut at = 0;
        while at < self.attempts.len() {
            if fits(&self.attempts[at].name, short) {
                self.close(at);
            } else {
                at += 1;
            }
        }
    }

    /// Drops all parts and gates and closes all attempts that fit these ten bytes.
    pub fn drop_named(&mut self, short: &[u8]) {
        self.drop_parts(short);
        self.drop_gates(short);
        self.drop_attempts(short);
    }

    /// Whether the part at this place may be carried as one of this kind.
    fn serves(&self, limits: &Limits, at: usize, kind: Kind, preparers: Set, online: Set) -> bool {
        let (origin, state) = (self.parts[at].item.origin, self.parts[at].state);
        let sets = (origin.preparers == preparers) & (origin.online == online);
        let open = !matches!(state, State::Locked | State::Spent);
        (self.parts[at].item.kind == kind) & (sets | !limits.holds(rule::SETS)) & open
    }

    /// The places of the carried parts of an order, in its order. It changes nothing.
    pub fn admits(&self, limits: &Limits, order: &Order, preparers: Set) -> Result<Vec<usize>, Abort> {
        let (carried, mut out, mut good) = (order.carried(), Vec::new(), true);
        for k in 0..carried.len() {
            match find(&self.parts, &carried[k].0) {
                Some(i) => {
                    good &= self.serves(limits, i, carried[k].1, preparers, order.online);
                    out.push(i);
                }
                None => good = false,
            }
        }
        if good { Ok(out) } else { Err(Abort::Used) }
    }

    /// Locks these parts, and closes the attempts to which they were bound.
    pub fn lock(&mut self, limits: &Limits, places: &[usize]) {
        for i in 0..places.len() {
            if limits.holds(rule::LOCK) {
                self.close_holder(self.parts[places[i]].state);
                self.parts[places[i]].state = State::Locked;
            }
        }
    }

    /// Fail: drops the locked parts.
    pub fn fail(&mut self, limits: &Limits) {
        let mut at = 0;
        while at < self.parts.len() {
            if self.parts[at].state != State::Locked {
                at += 1;
            } else if limits.holds(rule::DROP_AT_FAIL) {
                self.parts.swap_remove(at);
            } else {
                self.parts[at].state = State::Free;
            }
        }
    }

    /// Holds new gates, whose indexes start at first.
    fn hold_gates(&mut self, batch: &Digest, first: usize, mut list: Vec<Gate>) {
        while let Some(item) = list.pop() {
            let name = Name { batch: *batch, index: first + list.len() };
            self.gates.push(Held { name, item, state: State::Free });
        }
    }

    fn hold_part(&mut self, name: Name, part: Option<Part>) {
        if let Some(item) = part {
            self.parts.push(Held { name, item, state: State::Locked });
        }
    }

    /// Holds the new parts that give an output, whose indexes start at first.
    fn hold_parts(&mut self, batch: &Digest, first: usize, mut list: Vec<Option<Part>>) {
        while let Some(part) = list.pop() {
            self.hold_part(Name { batch: *batch, index: first + list.len() }, part);
        }
    }

    /// Takes a part out.
    fn take(&mut self, name: &Name) -> Option<Held<Part>> {
        match find(&self.parts, name) {
            Some(i) => Some(self.parts.swap_remove(i)),
            None => None,
        }
    }

    /// The place of a part that may be bound. With one batch in work, each named part that is held is locked.
    fn locked(&self, limits: &Limits, name: &Name) -> Option<usize> {
        match find(&self.parts, name) {
            Some(i) if self.parts[i].state == State::Locked || !limits.holds(rule::LOCK) => Some(i),
            _ => None,
        }
    }

    /// An attempt takes its F and binds its K, or is closed.
    fn bind(&mut self, limits: &Limits, name: Name, kept: Name, fresh: Name, low: Option<Low>) {
        let fresh = self.take(&fresh);
        if let (Some(low), Some(fresh), Some(i)) = (low, fresh, self.locked(limits, &kept)) {
            self.parts[i].state = State::Bound(name);
            self.attempts.push(Attempt { name, low, kept, fresh: fresh.item, started: false });
        }
    }

    /// Pass: it holds the new items, binds each K to its attempt, and moves each F into its attempt. An attempt that
    /// gives no output or lacks a part is closed.
    pub fn pass(&mut self, limits: &Limits, order: &Order, made: Made) {
        let Made { digest, kept, fresh, mut attempts, gates } = made;
        self.hold_gates(&digest, order.gate(0), gates);
        self.hold_parts(&digest, order.index(Kind::Kept, 0), kept);
        self.hold_parts(&digest, order.index(Kind::Fresh, 0), fresh);
        while let Some(low) = attempts.pop() {
            let k = attempts.len();
            let name = Name { batch: digest, index: order.index(Kind::Low, k) };
            self.bind(limits, name, order.name(&digest, k, 0), order.name(&digest, k, 1), low);
        }
        self.free_locked();
    }

    fn free_locked(&mut self) {
        for i in 0..self.parts.len() {
            if self.parts[i].state == State::Locked {
                self.parts[i].state = State::Free;
            }
        }
    }
}
