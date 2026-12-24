//! A holder that signs: salts, Take, marks and lists.
use crate::Abort;
use crate::hand;
use crate::key;
use crate::key::Record;
use crate::list::Attempt;
use crate::list::Lasting;
use crate::list::List;
use crate::list::Position;
use crate::list::Step;
use crate::order::Order;
use crate::pairs::Pairs;
use crate::profile::Holders;
use crate::profile::LONGEST;
use crate::profile::Profile;
use crate::rule;
use crate::view;
use crate::view::COMMITMENT;
use crate::view::Name;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::name::Request;
use seed_engine::wire;
use zeroize::Zeroizing;

const STACK: usize = 1 << 17;
/// The most batches that a signer holds, and the most open lists.
pub const MOST_HELD: usize = 64;
/// The most entries of a message.
pub const MOST_ENTRIES: usize = 256;

/// The caller's approval of one list on a message, under one record and for one set of signers.
pub struct Approval {
    record: Digest,
    signers: Holders,
    mu: Digest,
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(record: &Record, signers: Holders, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        Some(Approval { record: record.name, signers, mu: mldsa::hash::mu(record.group.tr(), ctx, message)? })
    }
}

/// The free items of a batch.
struct Held {
    rid: Digest,
    order: Order,
    attempts: Vec<Option<Box<Attempt>>>,
    kits: Vec<bool>,
    coins: Vec<Option<Vec<u8>>>,
}

impl Held {
    fn free(&self, kind: u8, index: usize) -> bool {
        match kind {
            view::ATTEMPT => index < self.attempts.len() && self.attempts[index].is_some(),
            view::KIT => index < self.kits.len() && self.kits[index],
            _ => index < self.coins.len() && self.coins[index].is_some(),
        }
    }

    /// Takes attempt i from the message of Take, unless an earlier one was refused.
    fn add(&mut self, before: Result<(), Abort>, each: usize, i: usize, message: &[u8]) -> Result<(), Abort> {
        before?;
        let at = i * (COMMITMENT + each) + COMMITMENT;
        let (bytes, mut w) = (&message[at - COMMITMENT..at], Vec::with_capacity(1536));
        let values = wire::take_values(bytes, 1536, 14)?;
        for k in 0..1536 {
            w.push(values[k] as u16);
        }
        let d = view::attempt(&Name { rid: self.rid, kind: view::ATTEMPT, index: i }, bytes);
        self.attempts.push(Some(Box::new(Attempt { w, d, shown: message[at..at + each].to_vec() })));
        Ok(())
    }

    /// Frees an attempt if it is of this batch, and else gives it back.
    fn free_attempt(&mut self, name: &Name, attempt: Option<Box<Attempt>>) -> Option<Box<Attempt>> {
        if self.rid == name.rid {
            self.attempts[name.index] = attempt;
            None
        } else {
            attempt
        }
    }

    /// Frees a kit if it is of this batch.
    fn free_kit(&mut self, name: &Name) {
        if self.rid == name.rid {
            self.kits[name.index] = true;
        }
    }
}

/// Appends the commitments on an item to those of its keepers.
fn sort(keepers: &[usize], shown: &[u8], by: &mut [Vec<u8>]) {
    for k in 0..keepers.len() {
        by[keepers[k]].extend_from_slice(&shown[64 * k..64 * (k + 1)]);
    }
}

/// The items in the message of Take, which has its length, and the commitments of each helper.
fn taken(p: &Profile, (rid, order): (Digest, Order), message: &[u8]) -> Result<(Held, Vec<Vec<u8>>), Abort> {
    let ([attempts, kits, coins], each, mut by) = (order.counts, 64 * p.keepers(), vec![Vec::new(); p.m]);
    let (first, second) = (Vec::with_capacity(attempts), Vec::with_capacity(coins));
    let mut held = Held { rid, order, attempts: first, kits: vec![true; kits], coins: second };
    let mut result = Ok(());
    for i in 0..attempts {
        sort(&p.keepers_of(order.turn, i), &message[i * (COMMITMENT + each) + COMMITMENT..], &mut by);
        result = held.add(result, each, i, message);
    }
    result?;
    for i in 0..coins {
        let at = attempts * COMMITMENT + (attempts + i) * each;
        sort(&p.keepers_of(order.turn, i), &message[at..], &mut by);
        held.coins.push(Some(message[at..at + each].to_vec()));
    }
    Ok((held, by))
}

/// A signer's state. It must never be copied or restored.
pub struct Signer {
    s: Lasting,
    salt: Option<Digest>,
    /// The bytes of the newest salt, also after Join.
    drawn: Vec<u8>,
    live: Option<(Digest, Order)>,
    stock: Vec<Held>,
    /// Boxed, so that no copy of shares stays behind when a list leaves.
    #[allow(clippy::vec_box)]
    lists: Vec<Box<List>>,
}

/// Bytes of an entry on a list after its kind, the short name of the coin and the position.
pub(crate) fn told_bytes(p: &Profile, kind: u8) -> usize {
    match kind {
        view::SEEDS => 32 * p.keepers(),
        view::OPEN => 7,
        view::ANSWER => 57,
        view::SHOW => 1 + 32 * p.keepers(),
        _ => 0,
    }
}

/// Bytes of the message of Take.
pub(crate) fn take_bytes(p: &Profile, order: &Order) -> usize {
    order.counts[0] * (COMMITMENT + 64 * p.keepers()) + order.counts[2] * 64 * p.keepers() + 32
}

fn index(b: &[u8]) -> usize {
    b[0] as usize + 256 * b[1] as usize
}

fn frees_attempt(s: &Lasting, step: Step) -> bool {
    step == Step::Listed || step == Step::Masked || step == Step::Opened || !s.holds(rule::FINAL)
}

fn frees_kit(s: &Lasting, step: Step) -> bool {
    step == Step::Listed || !s.holds(rule::KIT_MARK)
}

/// An entry of len bytes on an open list.
fn step(list: &mut List, s: &Lasting, b: &[u8], len: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
    let (kind, i) = (b[0], b[11] as usize);
    if b.len() < len || i >= list.positions.len() {
        return Err(Abort::Malformed);
    }
    match kind {
        view::SEEDS if i == 0 => list.seeds(s, &b[12..len]),
        view::MASK => list.mask(s, i, out),
        view::OPEN => list.open(s, i, &b[12..len], out),
        view::ANSWER => list.answer(s, i, &b[12..len], out),
        view::RESPOND => list.respond(s, i, out),
        view::SHOW => list.show(s, i, &b[12..len]),
        view::CLOSE if i == 0 => Ok(()),
        _ => Err(Abort::Malformed),
    }
}

/// Whether the list names an item of this kind, or with kind 3 an item of this batch.
fn names(list: &List, short: &[u8], kind: u8) -> bool {
    let len = if kind == 3 { 8 } else { 10 };
    let mut out = kind >= view::COIN && list.coin.short()[..len] == short[..len];
    for i in 0..2 * list.positions.len() {
        let name = &list.positions[i / 2].names[i % 2];
        out |= (kind == 3 || kind == name.kind) && name.short()[..len] == short[..len];
    }
    out
}

impl Signer {
    /// From a holder's pair keys and the message that Record::admit takes, which it tests again. It holds no item.
    pub fn new(pairs: &Pairs, told: &[u8]) -> Result<Signer, Abort> {
        ct::wiped!(STACK, {
            let record = Record::admit(pairs, told)?;
            let (layer, table) = (pairs.layer(&record.kid), frazil::view::offsets(&record.group));
            let s = Lasting { record, table, layer, me: pairs.me, without: 0 };
            Ok(Signer { s, salt: None, drawn: Vec::new(), live: None, stock: Vec::new(), lists: Vec::new() })
        })
    }

    /// The public part of the key.
    pub fn record(&self) -> &Record {
        &self.s.record
    }

    /// Its free attempts, kits and coins, and its open lists.
    pub fn held(&self) -> [usize; 4] {
        let mut out = [0, 0, 0, self.lists.len()];
        for b in 0..self.stock.len() {
            for kind in 0..3 {
                for i in 0..self.stock[b].order.counts[kind] {
                    out[kind] += self.stock[b].free(kind as u8, i) as usize;
                }
            }
        }
        out
    }

    /// Gives a salt from fresh bytes. Used if it equals the one before.
    pub fn salt(&mut self, fresh: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let input: [&[u8]; 3] = [fresh, &self.s.record.name, &[self.s.me as u8]];
            let salt = ct::open(hash::digest("frazil-outside/salt", &input));
            let out = salt.to_vec();
            if out == self.drawn {
                return Err(Abort::Used);
            }
            (self.salt, self.drawn) = (Some(salt), out.clone());
            Ok(out)
        })
    }

    /// Names the batch of a request, forgets the salt and makes the batch live, in place of an earlier one. A refusal
    /// changes nothing.
    pub fn join(&mut self, request: &[u8]) -> Result<(), Abort> {
        let Some(salt) = &self.salt else { return Err(Abort::Order) };
        let (request, p, group) = (Request::decode(request)?, &self.s.record.profile, &self.s.record.group);
        let (order, me) = (Order::decode(p, &request.body)?, self.s.me - p.m);
        let at = 16 + 64 * (order.signers & ((1 << me) - 1)).count_ones() as usize;
        let names = request.kid == self.s.record.kid && request.setup == group.setup;
        let sets =
            request.preparers == p.inner.all() && request.outsiders == 0 && (order.signers >> me) & 1 == 1;
        if !names || !sets || request.body[at..at + 64] != *salt || self.stock.len() >= MOST_HELD {
            return Err(Abort::Order);
        }
        (self.live, self.salt) = (Some((request.name(&[]), order)), None);
        Ok(())
    }

    /// Take. The batch stops being live before the tests. Used if a held batch has its short name.
    pub fn take(&mut self, message: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let live = if self.s.holds(rule::LIVE) { self.live.take() } else { self.live };
            let Some((rid, order)) = live else { return Err(Abort::Order) };
            if self.batch(&rid).is_some() {
                return Err(Abort::Used);
            }
            let p = &self.s.record.profile;
            if message.len() != take_bytes(p, &order) {
                return Err(Abort::Malformed);
            }
            let (held, by) = taken(p, (rid, order), message)?;
            let mut want = Zeroizing::new([0u8; 32]);
            for a in 0..p.m {
                let mac = hand::verdict(&self.s.layer[a], &rid, &by[a], (a, self.s.me), self.s.without);
                key::xor(&mut want[..], &mac);
            }
            if !hash::same(&want[..], &message[message.len() - 32..]) {
                return Err(Abort::Test);
            }
            self.stock.push(held);
            Ok(())
        })
    }

    /// Ends the live batch and forgets the salt, as at a timeout.
    pub fn abandon(&mut self) {
        (self.live, self.salt) = (None, None);
    }

    /// Closes all lists.
    pub fn withdraw(&mut self) {
        while !self.lists.is_empty() {
            self.close(0, LONGEST);
        }
    }

    /// Closes the lists of one set of signers.
    pub fn withdraw_from(&mut self, signers: Holders) {
        let (numbers, mut l) = (self.s.record.profile.numbers(signers), 0);
        while l < self.lists.len() {
            if self.lists[l].signers == numbers {
                self.close(l, LONGEST);
            } else {
                l += 1;
            }
        }
        self.sweep();
    }

    /// Spends all items.
    pub fn discard(&mut self) {
        self.withdraw();
        self.stock.clear();
    }

    /// Takes the entries of a message in order, and joins the answers. The approval serves one List of this call. At a
    /// refusal it sends nothing and closes the list that this call has opened, and other earlier entries stand.
    pub fn sign(&mut self, mut approval: Option<Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            // Room for the longest answer to each entry, so that no copy of an unsent answer stays behind.
            let room = (wire::bytes(1280, 23) + 20) * MOST_ENTRIES.min(message.len() / 12 + 1);
            let (mut out, mut at, mut count) = (Zeroizing::new(Vec::with_capacity(room)), 0, 0);
            let (mut end, mut opened) = (Ok(0), None);
            while end.is_ok() && at < message.len() {
                count += 1;
                end = if count > MOST_ENTRIES {
                    Err(Abort::Malformed)
                } else {
                    self.entry(&mut approval, &message[at..], &mut out)
                };
                if end.is_ok() && message[at] == view::LIST {
                    opened = Some(self.lists[self.lists.len() - 1].coin);
                }
                at += end.unwrap_or(0);
            }
            let last = self.lists.len().wrapping_sub(1);
            if end.is_err() && opened.is_some() && last < MOST_HELD && Some(self.lists[last].coin) == opened {
                self.close(last, LONGEST);
            }
            self.sweep();
            end?;
            ct::open_slice(&out);
            Ok(out.to_vec())
        })
    }

    /// One entry. It gives its length.
    fn entry(
        &mut self,
        approval: &mut Option<Approval>,
        b: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<usize, Abort> {
        if b[0] == view::LIST {
            return self.start(approval.take(), b, out);
        }
        if b.len() < 12 || b[0] > view::SPEND {
            return Err(Abort::Malformed);
        }
        if b[0] == view::SPEND {
            return self.spend(&b[1..11], b[11]);
        }
        let (len, i) = (12 + told_bytes(&self.s.record.profile, b[0]), b[11] as usize);
        let Some(l) = self.find(&b[1..11]) else {
            let idle = (b[0] == view::SHOW || b[0] == view::CLOSE) && b.len() >= len;
            return if idle { Ok(len) } else { Err(Abort::Order) };
        };
        let end = step(&mut self.lists[l], &self.s, b, len, out);
        if (end.is_err() && self.s.holds(rule::PASSED)) || b[0] == view::CLOSE {
            self.close(l, LONGEST);
        } else if b[0] == view::SHOW && b[12] == 1 {
            self.close(l, i + 1);
        }
        end?;
        Ok(len)
    }

    /// The first open list on a coin with this short name.
    fn find(&self, short: &[u8]) -> Option<usize> {
        let mut out = None;
        for l in 0..self.lists.len() {
            if out.is_none() && self.lists[l].coin.short() == *short {
                out = Some(l);
            }
        }
        out
    }

    /// The first held batch with this short name.
    fn batch(&self, short: &[u8]) -> Option<usize> {
        let mut out = None;
        for b in 0..self.stock.len() {
            if out.is_none() && self.stock[b].rid[..8] == short[..8] {
                out = Some(b);
            }
        }
        out
    }

    /// Ends a list. Its items from position from on are free again, but for masked kits, and all others are spent.
    fn close(&mut self, l: usize, from: usize) {
        let mut list = self.lists.remove(l);
        let from = if self.s.holds(rule::CLOSING) { from } else { 0 };
        while list.positions.len() > from {
            let Some(at) = list.positions.pop() else { return };
            self.release(at);
        }
    }

    /// Frees an attempt that has no answer, and a kit that is not masked.
    fn release(&mut self, at: Position) {
        let (first, second) = (frees_attempt(&self.s, at.step), frees_kit(&self.s, at.step));
        let (names, mut attempt, count) = (at.names, Some(at.attempt), self.stock.len());
        for b in 0..if first { count } else { 0 } {
            attempt = self.stock[b].free_attempt(&names[0], attempt);
        }
        for b in 0..if second { count } else { 0 } {
            self.stock[b].free_kit(&names[1]);
        }
    }

    /// Spends an item, or with kind 3 a batch, and closes each list that names it.
    fn spend(&mut self, short: &[u8], kind: u8) -> Result<usize, Abort> {
        if kind > 3 {
            return Err(Abort::Malformed);
        }
        let mut l = 0;
        while l < self.lists.len() {
            if names(&self.lists[l], short, kind) {
                self.close(l, LONGEST);
            } else {
                l += 1;
            }
        }
        if let Some(b) = self.batch(short) {
            let (held, i) = (&mut self.stock[b], index(&short[8..]));
            if kind == 3 {
                self.stock.remove(b);
            } else if held.free(kind, i) {
                match kind {
                    view::ATTEMPT => held.attempts[i] = None,
                    view::KIT => held.kits[i] = false,
                    _ => held.coins[i] = None,
                }
            }
        }
        Ok(12)
    }

    /// Drops batches with no free item and with no attempt or kit that an open list names.
    fn sweep(&mut self) {
        let mut b = 0;
        while b < self.stock.len() {
            if self.used(b) {
                b += 1;
            } else {
                self.stock.remove(b);
            }
        }
    }

    /// Whether batch number b has a free item, or an attempt or kit that an open list names.
    fn used(&self, b: usize) -> bool {
        let (held, mut out) = (&self.stock[b], false);
        for kind in 0..3 {
            for i in 0..held.order.counts[kind] {
                out |= held.free(kind as u8, i);
            }
        }
        for l in 0..self.lists.len() {
            for i in 0..2 * self.lists[l].positions.len() {
                out |= self.lists[l].positions[i / 2].names[i % 2].rid == held.rid;
            }
        }
        out
    }

    /// Appends item number i of a List and the place of its batch, unless an earlier item was refused.
    fn item(
        &self,
        before: Result<(), Abort>,
        (signers, i, short): (Holders, usize, &[u8]),
        names: &mut Vec<Name>,
        from: &mut Vec<usize>,
    ) -> Result<(), Abort> {
        before?;
        let kind = if i == 0 { view::COIN } else { 1 - i as u8 % 2 };
        let Some(at) = self.batch(short) else { return Err(Abort::Used) };
        let name = Name { rid: self.stock[at].rid, kind, index: index(&short[8..]) };
        let twice = names.contains(&name) && self.s.holds(rule::DISTINCT);
        if !self.stock[at].free(kind, name.index) || twice {
            return Err(Abort::Used);
        }
        if self.stock[at].order.signers != signers {
            return Err(Abort::Order);
        }
        names.push(name);
        from.push(at);
        Ok(())
    }

    /// Moves an attempt and a kit from these batches to a new position, unless an earlier one was refused.
    fn hold(
        &mut self,
        before: Result<(), Abort>,
        (names, from): ([Name; 2], [usize; 2]),
        positions: &mut Vec<Position>,
        digests: &mut Vec<(Digest, Name)>,
    ) -> Result<(), Abort> {
        before?;
        let Some(attempt) = self.stock[from[0]].attempts[names[0].index].take() else {
            return Err(Abort::Used);
        };
        self.stock[from[1]].kits[names[1].index] = false;
        digests.push((attempt.d, names[1]));
        let turns = [self.stock[from[0]].order.turn, self.stock[from[1]].order.turn];
        positions.push(Position::new(names, turns, attempt));
        Ok(())
    }

    /// List. A refusal changes nothing.
    fn start(&mut self, approval: Option<Approval>, b: &[u8], out: &mut Vec<u8>) -> Result<usize, Abort> {
        if b.len() < 2 || b[1] == 0 || b[1] as usize > LONGEST || b.len() < 12 + 20 * b[1] as usize {
            return Err(Abort::Malformed);
        }
        let Some(approval) = approval else { return Err(Abort::Order) };
        if approval.record != self.s.record.name || self.lists.len() >= MOST_HELD {
            return Err(Abort::Order);
        }
        let (count, mut names, mut from, mut result) = (b[1] as usize, Vec::new(), Vec::new(), Ok(()));
        for i in 0..2 * count + 1 {
            let short = &b[2 + 10 * i..12 + 10 * i];
            result = self.item(result, (approval.signers, i, short), &mut names, &mut from);
        }
        result?;
        self.open(&approval, &names, &from, out)?;
        Ok(12 + 20 * count)
    }

    /// Opens a list on a coin and the items of its positions.
    fn open(
        &mut self,
        approval: &Approval,
        names: &[Name],
        from: &[usize],
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let Some(commitments) = self.stock[from[0]].coins[names[0].index].take() else {
            return Err(Abort::Used);
        };
        let (count, mut result) = (names.len() / 2, Ok(()));
        let (mut positions, mut digests) = (Vec::with_capacity(count), Vec::with_capacity(count));
        for i in 0..count {
            let (a, k) = (2 * i + 1, 2 * i + 2);
            result =
                self.hold(result, ([names[a], names[k]], [from[a], from[k]]), &mut positions, &mut digests);
        }
        result?;
        let (s, signers, mu) = (&self.s, approval.signers, approval.mu);
        let list = Box::new(List {
            coin: names[0],
            turn: self.stock[from[0]].order.turn,
            signers: s.record.profile.numbers(signers),
            mu,
            first: view::list(&s.record, (signers, &mu), (&names[0], &commitments), &digests),
            commitments,
            seeds: None,
            key: hand::keyed(&s.record.profile, (&s.layer, s.me), &s.record.kid, signers),
            positions,
        });
        list.start(s, out);
        self.lists.push(list);
        Ok(())
    }

    /// Leaves some rules out.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64) {
        self.s.without = rules;
    }

    /// Makes a batch live under a name that the test gives.
    #[cfg(feature = "lab")]
    pub fn expect(&mut self, rid: &Digest, order: &Order) {
        self.live = Some((*rid, *order));
    }
}
