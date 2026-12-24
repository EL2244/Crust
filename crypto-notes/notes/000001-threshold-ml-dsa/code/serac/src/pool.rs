//! What a party holds in memory between batches, under the rules on items. An item that is spent or dropped is erased,
//! and an item that is not held counts as spent.
use crate::Abort;
use crate::answer::Statistic;
use crate::attempts::Attempt;
use crate::attempts::Block;
use crate::attempts::Made;
use crate::items::Blinds;
use crate::items::Kit;
use crate::items::Nonce;
use crate::order::Name;
use crate::rule;
use crate::view::Limits;
use crate::view::View;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use zeroize::Zeroize;

/// The state of a held block or nonce.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum State {
    /// It may join a batch.
    Free,
    /// The batch in work names it.
    Locked,
    /// It is bound to the attempt with this batch and number.
    Bound(Digest, usize),
}

/// An item that attempts name.
pub enum Item {
    /// The blocks of a stage.
    Block(Block),
    /// A nonce, with the pool that it names in the first kind.
    Nonce(Nonce, Option<Digest>),
}

/// A held item.
pub struct Held {
    pub name: Name,
    pub item: Item,
    pub state: State,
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
    /// The points of xi' - 16 c s_2 on the stages that have opened.
    pub rest: Vec<u32>,
    /// The spent kit, the weights of T(c) and the point of D.
    pub kit: Option<(Name, Box<Kit>, Statistic)>,
    pub point: u64,
    /// In the first kind the own terms of the tags, and the reply to Open.
    pub own: (F, K),
    pub opened: Vec<u8>,
}

impl Drop for Flight {
    fn drop(&mut self) {
        self.rest.zeroize();
        self.point.zeroize();
        self.own.zeroize();
    }
}

/// An attempt that is not closed.
pub struct Open {
    /// The last digest of its batch, and its number there.
    pub batch: Digest,
    pub k: usize,
    pub signers: Set,
    pub names: Vec<Name>,
    pub data: Attempt,
    pub flight: Option<Box<Flight>>,
}

impl Open {
    /// Whether it comes from this batch, or names an item or holds a kit of it.
    fn knows(&self, batch: &Digest) -> bool {
        let mut out = self.batch == *batch;
        for i in 0..self.names.len() {
            out |= self.names[i].batch == *batch;
        }
        if let Some(flight) = &self.flight
            && let Some(kit) = &flight.kit
        {
            out |= kit.0.batch == *batch;
        }
        out
    }
}

/// Items and attempts.
#[derive(Default)]
pub struct Pool {
    pub items: Vec<Held>,
    pub kits: Vec<(Name, Box<Kit>)>,
    /// In the first kind the pools, with their signers and blinds.
    pub pools: Vec<(Digest, Set, Box<Blinds>)>,
    pub attempts: Vec<Open>,
}

/// The index that names a pool itself in a list of dropped items.
pub const WHOLE: usize = 0xffff;

impl Pool {
    /// Bytes of all values, packed, without what a flight keeps. A point of a bit takes m bits, and a value of J' the
    /// given width.
    pub fn bytes(&self, m: usize, difference: usize) -> usize {
        let (pair, mut bits) = (6 * 49 + 256, 0);
        for i in 0..self.items.len() {
            bits += match &self.items[i].item {
                Item::Block(b) => 23 * b.points.len() + 64 * b.bits.len() * b.bits[0].len(),
                Item::Nonce(y, _) => 17 * y.share.len() + 49 * y.u.len(),
            };
        }
        for i in 0..self.kits.len() {
            let factors = self.kits[i].1.factors.len();
            bits += 49 + 63 * m + pair * (factors + (factors > 0) as usize);
        }
        for i in 0..self.attempts.len() {
            let data = &self.attempts[i].data;
            bits += difference * data.difference.len() + 64 * 4 * data.w[0].len() + 23 * data.y.len();
            bits += 512 * (data.zeta.len() + !data.zeta.is_empty() as usize);
        }
        (bits + pair * self.pools.len()).div_ceil(8)
    }

    /// The place of a block or nonce.
    pub fn find(&self, name: &Name) -> Option<usize> {
        let mut out = None;
        for i in 0..self.items.len() {
            if self.items[i].name == *name {
                out = Some(i);
            }
        }
        out
    }

    /// The place of a pool.
    pub fn pool(&self, name: &Digest) -> Option<usize> {
        let mut out = None;
        for i in 0..self.pools.len() {
            if self.pools[i].0 == *name {
                out = Some(i);
            }
        }
        out
    }

    /// Whether an item, kit, pool or open attempt bears this last digest.
    pub fn knows(&self, batch: &Digest) -> bool {
        let mut out = self.pool(batch).is_some();
        for i in 0..self.items.len() {
            out |= self.items[i].name.batch == *batch;
        }
        for i in 0..self.kits.len() {
            out |= self.kits[i].0.batch == *batch;
        }
        for i in 0..self.attempts.len() {
            out |= self.attempts[i].knows(batch);
        }
        out
    }

    /// The place of the first kit with this index whose pool's last digest begins with these bytes.
    pub fn kit(&self, prefix: &[u8], index: usize) -> Option<usize> {
        let mut out = None;
        for i in 0..self.kits.len() {
            if out.is_none() && self.kits[i].0.index == index && self.kits[i].0.batch[..8] == *prefix {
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

    fn drop_items(&mut self, prefix: &[u8], index: usize) {
        let mut at = 0;
        while at < self.items.len() {
            if self.items[at].name.batch[..8] == *prefix && self.items[at].name.index == index {
                let gone = self.items.swap_remove(at);
                self.close_holder(gone.state);
            } else {
                at += 1;
            }
        }
    }

    fn drop_kits(&mut self, prefix: &[u8], index: usize) {
        let mut at = 0;
        while at < self.kits.len() {
            if self.kits[at].0.batch[..8] == *prefix && (self.kits[at].0.index == index || index == WHOLE) {
                self.kits.swap_remove(at);
            } else {
                at += 1;
            }
        }
    }

    fn drop_pools(&mut self, prefix: &[u8], index: usize) {
        let mut at = 0;
        while at < self.pools.len() {
            if self.pools[at].0[..8] == *prefix && index == WHOLE {
                self.pools.swap_remove(at);
            } else {
                at += 1;
            }
        }
    }

    /// Drops all items and pools with this name, which closes the attempts that name them.
    pub fn drop_named(&mut self, prefix: &[u8], index: usize) {
        self.drop_items(prefix, index);
        self.drop_kits(prefix, index);
        self.drop_pools(prefix, index);
    }

    /// The place of the item of a part of an attempt, if it is bound to this attempt.
    pub fn bound(&self, at: usize, part: usize) -> Result<usize, Abort> {
        let open = &self.attempts[at];
        match self.find(&open.names[part]) {
            Some(i) if self.items[i].state == State::Bound(open.batch, open.k) => Ok(i),
            _ => Err(Abort::Used),
        }
    }

    /// Whether the item at place i may serve this part of an attempt.
    fn serves(&self, limits: &Limits, i: usize, part: usize, signers: Set) -> bool {
        let (sets, own) = match &self.items[i].item {
            Item::Block(b) => (b.signers, 1 + b.stage),
            Item::Nonce(y, _) => (y.signers, 0),
        };
        let fits = part == own || (part > 0 && own > 0 && !limits.holds(rule::STAGE));
        fits && (sets == signers || !limits.holds(rule::SETS)) && self.items[i].state != State::Locked
    }

    /// The places of the named items that this party must hold, in order, after the tests on them. It changes nothing.
    pub fn admits(
        &self,
        limits: &Limits,
        names: &[Vec<Option<Name>>],
        signers: Set,
        me: usize,
    ) -> Result<Vec<usize>, Abort> {
        let (mut out, mut good) = (Vec::new(), true);
        for k in 0..names.len() {
            for part in 1 - ((signers >> me) & 1) as usize..names[k].len() {
                if let Some(name) = &names[k][part] {
                    match self.find(name) {
                        Some(i) => {
                            good &= self.serves(limits, i, part, signers);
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
        for i in 0..if limits.holds(rule::LOCK) { places.len() } else { 0 } {
            self.close_holder(self.items[places[i]].state);
            self.items[places[i]].state = State::Locked;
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

    /// Binds an item, or drops it. False if the item is not held.
    fn bind(&mut self, limits: &Limits, name: &Name, to: State, drops: bool) -> bool {
        let Some(i) = self.find(name) else { return false };
        if drops && limits.holds(rule::VOID) {
            self.items.swap_remove(i);
        } else {
            self.items[i].state = to;
        }
        true
    }

    /// Pass: holds the new blocks, and binds all items of each attempt at a signer. The blocks of a void attempt are
    /// dropped, and an attempt that is void or lacks an item is closed. At a helper all blocks are free.
    pub fn pass(&mut self, limits: &Limits, order: &[Vec<Option<Name>>], signers: Set, mut made: Made) {
        while let Some((index, block)) = made.blocks.pop() {
            let name = Name { batch: made.digest, index };
            self.items.push(Held { name, item: Item::Block(block), state: State::Locked });
        }
        while let Some(data) = made.attempts.pop() {
            let (k, mut names, mut whole) = (made.attempts.len(), Vec::new(), !data.void);
            let stages = order[k].len() - 1;
            for part in 0..1 + stages {
                let name = order[k][part]
                    .unwrap_or(Name { batch: made.digest, index: (k * stages + part).max(1) - 1 });
                whole &= self.bind(limits, &name, State::Bound(made.digest, k), data.void && part > 0);
                names.push(name);
            }
            self.attempts.push(Open { batch: made.digest, k, signers, names, data, flight: None });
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

#[cfg(test)]
mod tests {
    use super::*;
    use seed_engine::prime::Six;

    #[test]
    fn a_batch_is_known_at_each_place_of_each_list() {
        let name = |b| Name { batch: [b; 64], index: 0 };
        let block = || Item::Block(Block { signers: 0, stage: 0, points: Vec::new(), bits: Vec::new() });
        let (products, screens) = ([0; 64], (Six::default(), K::ZERO));
        let kit =
            || Kit { signers: 0, preparers: 0, slot: 0, mask: 0, products, screens, factors: Vec::new() };
        let data = || {
            let (difference, w, y, zeta) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
            Attempt { void: false, difference, w, y, zeta, shown: (F::ZERO, K::ZERO) }
        };
        let open = |b: u8| {
            let names = vec![name(b + 1), name(b + 2)];
            Open { batch: [b; 64], k: 0, signers: 0, names, data: data(), flight: None }
        };
        let pool = Pool {
            items: [1, 2].map(|b| Held { name: name(b), item: block(), state: State::Free }).into(),
            kits: [3, 4].map(|b| (name(b), Box::new(kit()))).into(),
            pools: [5, 6].map(|b| ([b; 64], 0, Box::default())).into(),
            attempts: [7, 10].map(open).into(),
        };
        assert!((1..13).all(|b| pool.knows(&[b; 64])) && !pool.knows(&[0; 64]) && !pool.knows(&[13; 64]));
    }
}
