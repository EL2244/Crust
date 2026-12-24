//! What a party holds in memory between batches, under the rules on items. An item that is spent or dropped is erased,
//! and an item that is not held counts as spent.
use crate::Abort;
use crate::items::Attempt;
use crate::items::Holds;
use crate::items::Item;
use crate::items::Made;
use crate::items::Name;
use crate::items::Order;
use crate::rule;
use crate::view::Limits;
use crate::view::View;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use zeroize::Zeroize;

/// The state of a held item.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum State {
    /// It may join a batch.
    Free,
    /// The batch in work names it.
    Locked,
    /// It is bound to the attempt with this batch and number.
    Bound(Digest, usize),
}

/// A held item.
pub struct Held {
    pub name: Name,
    pub item: Item,
    pub state: State,
}

impl Holds for Held {
    fn item(&self) -> &Item {
        &self.item
    }
}

/// An attempt that has left ready.
pub struct Flight {
    /// The digest of the formatted message.
    pub message: Digest,
    pub view: View,
    pub d: Digest,
    /// The last step that was sent, and whether its reply is due.
    pub sent: usize,
    pub waits: bool,
    /// The own terms of the tags, and the own dither of the nonce, once the nonce is spent.
    pub own: (F, K),
    pub u: Vec<u8>,
}

impl Drop for Flight {
    fn drop(&mut self) {
        self.own.0.zeroize();
        self.own.1.zeroize();
        self.u.zeroize();
    }
}

/// An attempt that is not closed.
pub struct Open {
    /// The last digest of its batch, and its number there.
    pub batch: Digest,
    pub k: usize,
    pub signers: Set,
    pub approvers: Set,
    /// The message for which the MACs of all approvers of its batch held.
    pub approved: Option<Digest>,
    pub names: Vec<Name>,
    pub data: Attempt,
    pub flight: Option<Box<Flight>>,
}

impl Open {
    /// Whether it names no approvers, or keeps this message.
    pub fn allows(&self, message: &Digest) -> bool {
        self.approvers == 0 || self.approved == Some(*message)
    }

    /// Whether it, or an item that it names, lies in the batch with this last digest.
    fn names_batch(&self, batch: &Digest) -> bool {
        let mut out = self.batch == *batch;
        for i in 0..self.names.len() {
            out |= self.names[i].batch == *batch;
        }
        out
    }
}

/// Items and attempts.
#[derive(Default)]
pub struct Pool {
    pub items: Vec<Held>,
    pub attempts: Vec<Open>,
}

impl Pool {
    /// Bytes of the values of items and attempts, without flights, packed: 23 bits for a residue, 3 for a digit of g
    /// or u, 9 for a mask, and the given width for D or J.
    pub fn bytes(&self, difference: usize) -> usize {
        let mut bits = 0;
        for i in 0..self.items.len() {
            let item = &self.items[i].item;
            bits += 23 * item.points.len() + 3 * (item.g.len() + item.own.len());
            for b in 0..item.bits.len() {
                bits += 64 * item.bits[b].len();
            }
        }
        for i in 0..self.attempts.len() {
            let data = &self.attempts[i].data;
            bits += difference * data.difference.len() + 23 * data.joint.len() + 9 * data.mask.len();
            bits += 64 * 4 * data.w[0].len() + 512 * (data.zeta.len() + 1);
        }
        bits / 8
    }

    /// The place of an item.
    pub fn find(&self, name: &Name) -> Option<usize> {
        let mut out = None;
        for i in 0..self.items.len() {
            if self.items[i].name == *name {
                out = Some(i);
            }
        }
        out
    }

    /// The place of an attempt, by the first bytes of its batch's last digest.
    pub fn attempt(&self, prefix: &[u8], k: usize) -> Option<usize> {
        let mut out = None;
        for i in 0..self.attempts.len() {
            if out.is_none() && self.attempts[i].k == k && self.attempts[i].batch[..prefix.len()] == *prefix {
                out = Some(i);
            }
        }
        out
    }

    /// Whether an item, an attempt or an item that an attempt names lies in the batch with this last digest.
    pub fn knows(&self, batch: &Digest) -> bool {
        let mut out = false;
        for i in 0..self.items.len() {
            out |= self.items[i].name.batch == *batch;
        }
        for i in 0..self.attempts.len() {
            out |= self.attempts[i].names_batch(batch);
        }
        out
    }

    /// Closes an attempt, and frees the items that are still bound to it.
    pub fn close(&mut self, at: usize) {
        let gone = self.attempts.swap_remove(at);
        for i in 0..self.items.len() {
            if self.items[i].state == State::Bound(gone.batch, gone.k) {
                self.items[i].state = State::Free;
            }
        }
    }

    /// Closes all attempts that have left ready.
    pub fn close_flights(&mut self) {
        let mut at = 0;
        while at < self.attempts.len() {
            if self.attempts[at].flight.is_some() {
                self.close(at);
            } else {
                at += 1;
            }
        }
    }

    fn close_holder(&mut self, state: State) {
        if let State::Bound(batch, k) = state
            && let Some(at) = self.attempt(&batch, k)
        {
            self.close(at);
        }
    }

    /// Drops an item, which closes the attempt that names it.
    pub fn drop_item(&mut self, at: usize) {
        let gone = self.items.swap_remove(at);
        self.close_holder(gone.state);
    }

    /// Drops all items and attempts.
    pub fn clear(&mut self) {
        self.items.clear();
        self.attempts.clear();
    }

    /// Takes the item of a part of an attempt out of memory, if it is bound to this attempt.
    pub fn spend(&mut self, at: usize, part: usize) -> Result<Held, Abort> {
        let open = &self.attempts[at];
        match self.find(&open.names[part]) {
            Some(i) if self.items[i].state == State::Bound(open.batch, open.k) => {
                Ok(self.items.swap_remove(i))
            }
            _ => Err(Abort::Used),
        }
    }

    /// The places of the carried items of an order, in its order, after the tests of rule (I2). It changes nothing.
    pub fn admits(&self, limits: &Limits, order: &Order, preparers: Set) -> Result<Vec<usize>, Abort> {
        let (mut out, mut good) = (Vec::new(), true);
        for k in 0..order.attempts.len() {
            for part in 0..order.attempts[k].len() {
                if let Some(name) = &order.attempts[k][part] {
                    match self.find(name) {
                        Some(i) => {
                            let (held, sets) = (&self.items[i], (order.signers, preparers));
                            good &= held.item.part == part || !limits.holds(rule::PART);
                            good &=
                                (held.item.signers, held.item.preparers) == sets || !limits.holds(rule::SETS);
                            // A second guard: join refuses while a batch is in work.
                            good &= held.state != State::Locked;
                            out.push(i);
                        }
                        None => good = false,
                    }
                }
            }
        }
        if good { Ok(out) } else { Err(Abort::Used) }
    }

    /// Locks these items, and closes the attempts to which they were bound.
    pub fn lock(&mut self, limits: &Limits, places: &[usize]) {
        for i in 0..places.len() {
            if limits.holds(rule::LOCK) {
                self.close_holder(self.items[places[i]].state);
                self.items[places[i]].state = State::Locked;
            }
        }
    }

    /// Fail: drops the locked items.
    pub fn fail(&mut self, limits: &Limits) {
        let mut at = 0;
        while at < self.items.len() {
            if self.items[at].state != State::Locked {
                at += 1;
            } else if limits.holds(rule::DROP_AT_FAIL) {
                self.items.swap_remove(at);
            } else {
                self.items[at].state = State::Free;
            }
        }
    }

    /// Binds a locked item, or drops it. False if the item is not held or not locked.
    fn bind(&mut self, limits: &Limits, name: &Name, to: State, drops: bool) -> bool {
        let Some(i) = self.find(name) else { return false };
        // A second guard: with one batch in work, each named item that is held is locked.
        if self.items[i].state != State::Locked && limits.holds(rule::LOCK) {
            return false;
        }
        if drops && limits.holds(rule::VOID) {
            self.items.swap_remove(i);
        } else {
            self.items[i].state = to;
        }
        true
    }

    /// Pass: holds the new items, and binds all items of each attempt at a signer. The blocks of a void attempt are
    /// dropped, and an attempt that is void or lacks an item is closed. At a helper all items are free.
    pub fn pass(&mut self, limits: &Limits, order: &Order, mut made: Made) {
        while let Some((index, item)) = made.items.pop() {
            self.items.push(Held { name: Name { batch: made.digest, index }, item, state: State::Locked });
        }
        while let Some(data) = made.attempts.pop() {
            let (k, mut names, mut whole) = (made.attempts.len(), Vec::new(), !data.void);
            let parts = order.attempts[k].len();
            for part in 0..parts {
                let name =
                    order.attempts[k][part].unwrap_or(Name { batch: made.digest, index: k * parts + part });
                whole &= self.bind(limits, &name, State::Bound(made.digest, k), data.void && part > 0);
                names.push(name);
            }
            self.attempts.push(Open {
                batch: made.digest,
                k,
                signers: order.signers,
                approvers: order.approvers,
                approved: None,
                names,
                data,
                flight: None,
            });
            if !whole {
                self.close(self.attempts.len() - 1);
            }
        }
        for i in 0..self.items.len() {
            if self.items[i].state == State::Locked {
                self.items[i].state = State::Free;
            }
        }
    }
}
