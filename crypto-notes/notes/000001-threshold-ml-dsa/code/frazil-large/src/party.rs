//! A holder: it prepares batches, keeps items and signs.
#[cfg(feature = "lab")]
mod lab;

use crate::Abort;
use crate::batch::Batch;
use crate::commit;
use crate::items::Items;
use crate::items::Made;
use crate::items::Order;
use crate::items::Seat;
use crate::key::Group;
use crate::key::Share;
use crate::list::List;
use crate::list::Position;
use crate::list::Signer;
use crate::profile::MOST_POSITIONS;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::stock::Attempt;
use crate::stock::Held;
use crate::stock::Kit;
use crate::stock::Load;
use crate::stock::Stock;
use crate::view;
use crate::view::COMMITMENT;
use crate::view::Name;
use large_engine::base::Planes;
use large_engine::base::Small;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::keys::Keys;
use large_engine::keys::Request;
use large_engine::keys::Salt;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// The most batches that a party holds, and the most open lists.
pub const MOST_HELD: usize = 64;
/// The most loads that a party holds.
pub const MOST_LOADS: usize = 8;
/// The most entries of a message.
pub const MOST_ENTRIES: usize = 1024;

/// The caller's approval of one list on a message, under one key and for one set of signers.
pub struct Approval {
    key: (Digest, [u8; 64]),
    set: Vec<u8>,
    mu: [u8; 64],
}

impl Approval {
    /// None for a context above 255 bytes, and unless the signers are T holders in rising order.
    pub fn new(group: &Group, signers: &[usize], ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let mu = mldsa::hash::mu(&group.tr, ctx, message)?;
        let set = group.profile.put_set(signers);
        if group.profile.signers(&set)? == signers {
            Some(Approval { key: (group.kid, group.tr), set, mu })
        } else {
            None
        }
    }
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    signer: Signer,
    salt: Option<Salt>,
    /// The bytes of the newest salt, also after Join, or zeros.
    drawn: Digest,
    /// The digest of the first half of the bytes that gave it, or zeros.
    seen: Zeroizing<Digest>,
    work: Option<Box<Batch>>,
    stock: Stock,
    /// Boxed, so that no copy stays behind when a list leaves.
    #[allow(clippy::vec_box)]
    lists: Vec<Box<List>>,
    used: u64,
}

fn index(b: &[u8]) -> usize {
    b[0] as usize + 256 * b[1] as usize
}

/// The load that a batch of attempts reads.
fn serving(s: &Signer, order: &Order, seat: &Seat) -> Result<Option<usize>, Abort> {
    if !order.attempts() {
        return Ok(None);
    }
    let Some(at) = s.load(&seat.load) else { return Err(Abort::Used) };
    let (from, to) = (&s.loads[at].profile, &seat.profile);
    if (from.terms.slots != to.terms.slots && s.holds(rule::LOAD_SLOTS)) || !from.holds(&to.members()) {
        return Err(Abort::Order);
    }
    Ok(Some(at))
}

/// The wires of the key in this load, or in the share.
fn ring(s: &Signer, load: Option<usize>) -> &Planes<Small> {
    match load {
        Some(at) => &s.loads[at].ring,
        None => &s.share.vectors.ring,
    }
}

/// Whether a list holds an item at this index.
fn holds<T>(items: &[Option<T>], index: usize) -> bool {
    index < items.len() && items[index].is_some()
}

/// Gives a held attempt its commitment, once.
fn commit_to(place: &mut Option<Box<Attempt>>, name: &Name, bytes: &[u8]) -> Result<(), Abort> {
    if let Some(x) = place
        && x.w.is_empty()
    {
        let values = wire::take_values(bytes, PLACES[1], 14)?;
        for i in 0..values.len() {
            x.w.push(values[i] as u16);
        }
        x.d = view::attempt(name, bytes);
    }
    Ok(())
}

/// Whether the short name of an item begins with these bytes.
fn named(name: &Name, first: &[u8]) -> bool {
    name.bytes(8)[..first.len()] == *first
}

/// Whether a list names an item whose short name begins with these bytes.
fn names(list: &List, first: &[u8]) -> bool {
    let mut out = named(&list.name, first);
    for k in 0..2 * list.positions.len() {
        out |= named(&list.positions[k / 2].names[k % 2], first);
    }
    out
}

/// Spends the item with this index, or all items.
fn erase(held: &mut Held, at: usize, all: bool) {
    for k in 0..held.attempts.len() + held.kits.len() {
        if (k == at || all) && held.kits.is_empty() {
            (held.attempts[k], held.coins[k]) = (None, None);
        } else if k == at || all {
            held.kits[k] = None;
        }
    }
}

/// The digest by which a party knows fresh bytes again.
fn seen(fresh: &[u8]) -> Zeroizing<Digest> {
    Zeroizing::new(hash::digest("frazil-large/seen", &[fresh]))
}

/// Whether an entry that closes, spends or shows starts at this byte.
fn settles(entries: &[u8], at: usize) -> bool {
    at < entries.len() && entries[at] >= view::CLOSE
}

impl Party {
    /// Order unless the share was made on these keys. It holds no item.
    pub fn new(share: Share, keys: Keys) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if share.group.profile.valid() && !share.group.profile.few && share.fits(&keys) {
                Ok(Party::of(share, keys))
            } else {
                Err(Abort::Order)
            }
        })
    }

    fn of(share: Share, keys: Keys) -> Party {
        let (stock, lists) = (Stock::default(), Vec::new());
        Party {
            signer: Signer::new(share, keys),
            salt: None,
            drawn: [0; 64],
            seen: Zeroizing::new([0; 64]),
            work: None,
            stock,
            lists,
            used: 0,
        }
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        &self.signer.share.group
    }

    /// The attempts and kits that it holds, and its open lists.
    pub fn held(&self) -> [usize; 3] {
        let mut out = [0, 0, self.lists.len()];
        for b in 0..self.stock.0.len() {
            (out[0], out[1]) = (out[0] + self.stock.count(b)[0], out[1] + self.stock.count(b)[1]);
        }
        out
    }

    /// The attempts of all batches that it has joined since new.
    pub fn used(&self) -> u64 {
        self.used
    }

    /// Takes entries that close, spend or show, fails the batch in work and gives its salt. Order on 64 zeros, and Used
    /// if the salt equals the one before.
    pub fn salt(&mut self, fresh: &[u8; 64], entries: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if self.settle(entries)? != entries.len() {
                return Err(Abort::Malformed);
            }
            self.work = None;
            if hash::same(fresh, &[0; 64]) {
                return Err(Abort::Order);
            }
            let salt = Salt::draw(&self.signer.keys, &self.signer.share.group.kid, fresh);
            let out = salt.bytes();
            if out == self.drawn {
                return Err(Abort::Used);
            }
            (self.salt, self.drawn, self.seen) = (Some(salt), out, seen(&fresh[..32]));
            Ok(out.to_vec())
        })
    }

    /// Joins the batch of a request, forgets the salt and gives the message of Deal. Used if the bytes began those of
    /// the salt.
    pub fn join(&mut self, fresh: &[u8; 32], request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let s = &self.signer;
            let (p, mut preparers) = (&s.share.group.profile, s.keys.terms().n);
            if p.absent && request.len() >= 136 + p.set_bytes() {
                preparers = Profile::take_set(&request[136..136 + p.set_bytes()]).len();
            }
            let request = Request::decode(request, preparers)?;
            let (order, seat) = Seat::read(p, &request.body)?;
            let full =
                if order.loads() { s.loads.len() >= MOST_LOADS } else { self.stock.0.len() >= MOST_HELD };
            if self.work.is_some() || full {
                return Err(Abort::Order);
            }
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            if hash::same(&seen(fresh)[..], &self.seen[..]) {
                return Err(Abort::Used);
            }
            let ring = ring(s, serving(s, &order, &seat)?);
            let (batch, out) =
                Batch::start((&s.share, &s.keys, ring), salt, &request, (&order, &seat), fresh)?;
            self.work = Some(Box::new(batch));
            self.used += order.count as u64 * !order.kits as u64;
            Ok(out)
        })
    }

    /// Takes a reply of the batch in work, and gives the next message. At a pass it holds what the batch has made and
    /// gives Commit, which is empty for kits and loads. Used if it knows the first eight bytes of the last digest. A
    /// refusal fails the batch. The bytes serve this call only.
    pub fn step(&mut self, fresh: &[u8; 48], reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some(mut batch) = self.work.take() else { return Err(Abort::Order) };
            let mut note = Zeroizing::new([0; 32]);
            note.copy_from_slice(&fresh[..32]);
            if let Some(out) = batch.step(reply, &note)? {
                self.work = Some(batch);
                return Ok(out);
            }
            let made = batch.made()?;
            if self.knows(&made.digest[..8]) {
                return Err(Abort::Used);
            }
            Ok(self.commit(made, fresh))
        })
    }

    /// Whether these bytes begin the last digest of a held batch or load, or the name of an item in an open list.
    fn knows(&self, first: &[u8]) -> bool {
        let mut out = self.stock.batch(first).is_some() | self.signer.load(first).is_some();
        for i in 0..self.lists.len() {
            out |= names(&self.lists[i], first);
        }
        out
    }

    fn commit(&mut self, made: Made, fresh: &[u8; 48]) -> Vec<u8> {
        let (s, count, mut out) = (&self.signer, made.order.count, Vec::new());
        let (p, mut attempts, mut coins, mut kits) = (&made.seat.profile, Vec::new(), Vec::new(), Vec::new());
        match &made.items {
            Items::Nonces(x) => {
                commit::send((&s.share, p), &s.layer, (&made.digest, x, count), fresh, &mut out);
                for a in 0..count {
                    let (mut attempt, coin) = Attempt::of(p, x, made.order.sets(p), a);
                    attempt.load = made.seat.load;
                    attempts.push(Some(Box::new(attempt)));
                    coins.push(Some(coin));
                }
            }
            Items::Kits(x) => {
                for y in 0..count {
                    kits.push(Some(Box::new(Kit::of(p, x, made.order.sets(p), y))));
                }
            }
            Items::Load(ring, turns) => {
                self.signer.loads.push(Load::new(made.digest, *p, ring.clone(), turns));
                return out;
            }
        }
        self.stock.0.push(Held { digest: made.digest, attempts, coins, kits });
        ct::open_slice(&out);
        out
    }

    /// Takes the commitments of a batch, once: eight bytes of its last digest, and then those of all its attempts.
    pub fn take(&mut self, message: &[u8]) -> Result<(), Abort> {
        if message.len() < 8 {
            return Err(Abort::Malformed);
        }
        let Some(b) = self.stock.batch(&message[..8]) else { return Err(Abort::Used) };
        let held = &mut self.stock.0[b];
        if message.len() != 8 + COMMITMENT * held.attempts.len() {
            return Err(Abort::Malformed);
        }
        let mut result = Ok(());
        for a in 0..held.attempts.len() {
            if result.is_ok() {
                let name = Name { batch: held.digest, index: a };
                result =
                    commit_to(&mut held.attempts[a], &name, &message[8 + COMMITMENT * a..][..COMMITMENT]);
            }
        }
        result
    }

    /// Fails the batch in work and forgets the salt, as after a timeout.
    pub fn abandon(&mut self) {
        (self.work, self.salt) = (None, None);
    }

    /// Closes all lists, as after a timeout or when the caller takes its approvals back.
    pub fn withdraw(&mut self) {
        self.lists.clear();
        self.sweep();
    }

    /// Fails the batch in work, forgets the salt and spends all items.
    pub fn discard(&mut self) {
        (self.work, self.salt, self.stock) = (None, None, Stock::default());
        self.lists.clear();
        if self.signer.share.group.profile.absent {
            self.signer.loads.clear();
        }
    }

    /// The open list on the coin that ten bytes name.
    fn list(&self, name: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.lists.len() {
            if out.is_none() && named(&self.lists[i].name, &name[..10]) {
                out = Some(i);
            }
        }
        out
    }

    /// Drops the batches that hold no attempt and no kit and have lent no attempt to an open list.
    fn sweep(&mut self) {
        let mut lent = Vec::new();
        for i in 0..self.lists.len() {
            for k in 0..self.lists[i].positions.len() {
                lent.push(self.lists[i].positions[k].names[0].batch);
            }
        }
        self.stock.sweep(&lent);
    }

    /// Spends an item with its coin, or all items of a batch or a load, and closes each list that names one of them.
    fn spend(&mut self, name: &[u8], all: bool) {
        let (len, mut i) = (if all { 8 } else { 10 }, 0);
        while i < self.lists.len() {
            if names(&self.lists[i], &name[..len]) {
                self.lists.remove(i);
            } else {
                i += 1;
            }
        }
        if let (Some(at), true) = (self.signer.load(&name[..8]), all && self.group().profile.absent) {
            self.signer.loads.remove(at);
        }
        if let Some(b) = self.stock.batch(&name[..8]) {
            erase(&mut self.stock.0[b], index(&name[8..]), all);
        }
    }

    /// Forgets a list. A true showing frees the attempts at later positions.
    fn show(&mut self, at: usize, position: usize, key: &[u8]) {
        let mut list = self.lists.remove(at);
        if !list.shown(&self.signer, position, key) {
            return;
        }
        #[cfg(feature = "lab")]
        if !self.signer.holds(rule::FORGET) {
            return self.remember(list, position);
        }
        while list.positions.len() > if self.signer.holds(rule::LATER) { position + 1 } else { 0 } {
            if let Some(x) = list.positions.pop()
                && let Some(b) = self.stock.batch(&x.names[0].batch)
            {
                self.stock.0[b].attempts[x.names[0].index] = Some(x.attempt);
            }
        }
    }

    /// Takes the entries that close, spend or show, and gives the place of the first other byte.
    fn settle(&mut self, entries: &[u8]) -> Result<usize, Abort> {
        let (mut at, mut count, mut good, mut more) = (0, 0, true, settles(entries, 0));
        while more {
            match self.entry(&entries[at..], count) {
                Some(len) => at += len,
                None => good = false,
            }
            count += 1;
            more = good && settles(entries, at);
        }
        if good { Ok(at) } else { Err(Abort::Malformed) }
    }

    /// Takes the first entry, after count others, and gives its length. None if it is malformed.
    fn entry(&mut self, b: &[u8], count: usize) -> Option<usize> {
        let (kind, name) = (b[0], &b[1..]);
        let len = if kind == view::SHOW { 43 } else { 10 };
        if kind > view::SHOW || name.len() < len || count == MOST_ENTRIES {
            return None;
        }
        match self.list(name) {
            Some(list) if kind == view::SHOW => self.show(list, name[10] as usize, &name[11..len]),
            Some(list) if kind == view::CLOSE => drop(self.lists.remove(list)),
            _ if kind == view::SPEND || kind == view::DROP => self.spend(name, kind == view::DROP),
            _ => {}
        }
        self.sweep();
        Some(1 + len)
    }

    /// Takes a message: entries that close, spend or show, and then at most one List, Number, Release or Next, whose
    /// answer it gives. A List takes the approval.
    pub fn sign(&mut self, approval: Option<Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (at, mut out) = (self.settle(message)?, Vec::new());
            if at + 11 <= message.len() {
                let (kind, b) = (message[at], &message[at + 1..]);
                let open = self.list(b);
                let result = match (kind, open, &approval) {
                    (view::LIST, None, Some(approval)) => self.start(approval, b, &mut out),
                    (view::LIST, _, _) => Err(Abort::Order),
                    (_, None, _) => Err(Abort::Used),
                    (view::NUMBER, Some(i), _) => self.lists[i].number(&self.signer, &b[10..], &mut out),
                    (view::RELEASE, Some(i), _) => self.lists[i].release(&self.signer, &b[10..], &mut out),
                    (_, Some(i), _) => self.lists[i].next(&self.signer, &b[10..], &mut out),
                };
                let ends = kind == view::RELEASE && !self.signer.share.group.profile.chain;
                if let (Some(i), true) = (open, result.is_err() || ends) {
                    self.lists.remove(i);
                }
                self.sweep();
                if result.is_err() {
                    out.zeroize();
                }
                result?;
            } else if at < message.len() {
                return Err(Abort::Malformed);
            }
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// The place in the stock and the name of the item that ten bytes name.
    fn find(&self, b: &[u8]) -> Result<(usize, Name), Abort> {
        let Some(at) = self.stock.batch(&b[..8]) else { return Err(Abort::Used) };
        Ok((at, Name { batch: self.stock.0[at].digest, index: index(&b[8..]) }))
    }

    /// Whether ten bytes name a free attempt or kit that is not among those found, which it joins.
    fn look(&self, b: &[u8], kit: bool, found: &mut Vec<(usize, Name)>) -> bool {
        let Ok((at, item)) = self.find(b) else { return false };
        let new = !found.contains(&(at, item));
        found.push((at, item));
        new & if kit { holds(&self.stock.0[at].kits, item.index) } else { self.holds_attempt(at, item.index) }
    }

    fn holds_attempt(&self, at: usize, index: usize) -> bool {
        match self.stock.0[at].attempts.get(index) {
            Some(Some(x)) => !x.w.is_empty() && self.signer.load(&x.load).is_some(),
            _ => false,
        }
    }

    /// Takes an attempt and a kit out of the stock.
    fn lend(&mut self, first: (usize, Name), second: (usize, Name), positions: &mut Vec<Position>) {
        let attempt = self.stock.0[first.0].attempts[first.1.index].take();
        if let (Some(attempt), Some(kit)) = (attempt, self.stock.0[second.0].kits[second.1.index].take()) {
            positions.push(Position { names: [first.1, second.1], attempt, kit });
        }
    }

    /// List: in a chain the short name of the coin, those of the attempt and the kit of each position, and the signers.
    /// A refusal spends nothing.
    fn start(&mut self, approval: &Approval, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (group, me) = (&self.signer.share.group, self.signer.share.me);
        let (p, head) = (group.profile, 10 * group.profile.chain as usize);
        let n = b.len().saturating_sub(head + p.set_bytes()) / 20;
        if n == 0 || n > if p.chain { MOST_POSITIONS } else { 1 } || b.len() != head + 20 * n + p.set_bytes()
        {
            return Err(Abort::Malformed);
        }
        let (items, set) = b[head..].split_at(20 * n);
        let Some(signers) = p.signers(set) else { return Err(Abort::Order) };
        let approved = approval.key == (group.kid, group.tr) && approval.set == set;
        if !approved || !signers.contains(&me) || self.lists.len() >= MOST_HELD {
            return Err(Abort::Order);
        }
        let ((from, name), mut found) = (self.find(b)?, Vec::with_capacity(2 * n));
        let mut free = holds(&self.stock.0[from].coins, name.index);
        for i in 0..2 * n {
            free &= self.look(&items[10 * i..], i % 2 == 1, &mut found);
        }
        let mut positions = Vec::with_capacity(n);
        for i in 0..if free { n } else { 0 } {
            self.lend(found[2 * i], found[2 * i + 1], &mut positions);
        }
        let coin = if free { self.stock.0[from].coins[name.index].take() } else { None };
        let Some(coin) = coin else { return Err(Abort::Used) };
        #[cfg(feature = "lab")]
        self.keep((from, name.index, &coin), &positions);
        out.reserve(32);
        let list = List::start(&self.signer, (signers, &approval.mu), (name, coin), positions, out);
        self.lists.push(Box::new(list));
        Ok(())
    }
}
