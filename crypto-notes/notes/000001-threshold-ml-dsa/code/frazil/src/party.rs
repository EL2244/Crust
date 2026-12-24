//! A holder: it prepares batches, keeps items under marks and signs.
#[cfg(feature = "lab")]
mod lab;
#[cfg(feature = "levers")]
mod levers;

use crate::Abort;
use crate::batch::Batch;
use crate::commit;
use crate::fixed::Moved;
use crate::garble;
use crate::items::Attempt;
use crate::items::Kit;
use crate::items::Made;
use crate::items::Order;
use crate::key::Group;
use crate::key::Share;
use crate::list::List;
use crate::list::Signer;
use crate::list::Waiting;
use crate::profile::Form;
use crate::profile::MOST_POSITIONS;
use crate::profile::PLACES;
use crate::rule;
use crate::stock::Held;
use crate::stock::Mark;
use crate::stock::Ready;
use crate::stock::Stock;
use crate::stock::begins;
use crate::stock::marked;
use crate::view;
use crate::view::COMMITMENT;
use crate::view::Name;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// The most batches that a party holds, and the most open lists.
pub const MOST_HELD: usize = 64;
/// The most entries of a message that show, close or spend. One List or Step may follow them.
pub const MOST_ENTRIES: usize = 1024;

/// The caller's approval of one list on a message, under one key and for one set of signers.
pub struct Approval {
    key: (Digest, [u8; 64]),
    signers: Set,
    mu: [u8; 64],
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, signers: Set, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let mu = mldsa::hash::mu(&group.tr, ctx, message)?;
        Some(Approval { key: (group.kid, group.tr), signers, mu })
    }
}

/// An announced message, which the caller admits and does not yet approve.
pub struct Announcement(Approval);

impl Announcement {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, signers: Set, ctx: &[u8], message: &[u8]) -> Option<Announcement> {
        Some(Announcement(Approval::new(group, signers, ctx, message)?))
    }
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    signer: Signer,
    salt: Option<Salt>,
    /// The bytes of the newest salt, also after Join.
    drawn: Vec<u8>,
    work: Option<Box<Batch>>,
    stock: Stock,
    /// Boxed, so that no copy of a chain stays behind when a list leaves.
    #[allow(clippy::vec_box)]
    lists: Vec<Box<List>>,
    used: u64,
    /// The signers that the batch in work names, or none.
    #[cfg(feature = "sealed")]
    named: Set,
    /// The sets that batches may name.
    #[cfg(feature = "sealed")]
    admitted: Vec<Set>,
    #[cfg(feature = "lab")]
    again: Vec<(Digest, Vec<crate::items::Nonce>)>,
}

fn index(b: &[u8]) -> usize {
    b[0] as usize + 256 * b[1] as usize
}

/// Whether the key signs in three rounds.
fn three(s: &Signer) -> bool {
    s.share.group.profile.form == Form::Three
}

/// Whether an entry that shows, closes or spends may start at this byte.
fn settles(entries: &[u8], at: usize) -> bool {
    #[cfg(feature = "levers")]
    if levers::answers(entries, at) {
        return false;
    }
    at < entries.len() && entries[at] >= view::SHOW
}

/// Whether a Spend hits this item. this says whether it has the kind of the entry.
fn hits(name: &Name, first: &[u8], kind: u8, at: usize, this: bool) -> bool {
    begins(&name.batch, first) && (kind == 3 || (this && name.index == at))
}

/// Whether a list names what a Spend hits.
fn names(list: &List, three: bool, first: &[u8], kind: u8, at: usize) -> bool {
    let mut out = hits(&list.coin, first, kind, at, kind == 2);
    for k in 0..list.positions.len() {
        out |= hits(&list.positions[k].0, first, kind, at, kind == 0);
        out |= three && hits(&list.positions[k].1, first, kind, at, kind == 1);
    }
    out
}

/// Frees or spends the items of one position. spends says whether an attempt that is not freed is spent.
fn leave(s: &Signer, stock: &mut Stock, pair: &(Name, Name), frees: bool, spends: bool) {
    let free = if frees { Some(Mark::Free) } else { None };
    let masked = marked(stock.kit_mark(&pair.1), Mark::Masked);
    let unmasked = if masked && s.holds(rule::KIT_MARK) { None } else { free };
    if spends || frees {
        stock.mark_attempt(&pair.0, free);
    }
    if three(s) {
        stock.mark_kit(&pair.1, unmasked);
    }
}

/// The attempt and the kit of each position, from the items that follow the coin.
fn pairs(names: &[Name], each: usize) -> Vec<(Name, Name)> {
    let mut out = Vec::new();
    for i in 0..(names.len() - 1) / each {
        out.push((names[1 + each * i], names[each * (i + 1)]));
    }
    out
}

/// Whether position i differs from the earlier ones in its attempt, and in its kit unless kits are loose.
fn distinct(positions: &[(Name, Name)], i: usize, loose: bool) -> bool {
    let mut out = true;
    for k in 0..i {
        let (attempt, kit) = (positions[k].0 != positions[i].0, positions[k].1 != positions[i].1);
        out &= attempt & (loose | kit);
    }
    out
}

/// d_a of an attempt that a list may name.
fn offered(s: &Signer, stock: &Stock, name: &Name) -> Option<Digest> {
    let x = stock.attempt(name)?.0;
    if x.mark == Mark::Free || (!s.holds(rule::FREE) && x.mark != Mark::Sent) { Some(x.d) } else { None }
}

/// Whether a list may name a kit with this mark.
fn serves(kit: Option<Mark>, three: bool, loose: bool) -> bool {
    match kit {
        Some(mark) => mark == Mark::Free || loose,
        None => !three,
    }
}

/// Whether all items of the positions are free and distinct. It appends d_a of each.
fn free(s: &Signer, stock: &Stock, positions: &[(Name, Name)], digests: &mut Vec<(Digest, Name)>) -> bool {
    let three = three(s);
    let (loose, mut out) = (!three || !s.holds(rule::KIT_MARK), true);
    for i in 0..positions.len() {
        match offered(s, stock, &positions[i].0) {
            Some(d) => digests.push((d, positions[i].1)),
            None => out = false,
        }
        out &= serves(stock.kit_mark(&positions[i].1), three, loose);
        out &= !s.holds(rule::DISTINCT) | distinct(positions, i, loose);
    }
    out
}

/// Takes the commitment of an attempt that waits for it. False if the bytes hold no such values.
fn take_one(place: &mut Option<Box<Ready>>, name: &Name, bytes: &[u8]) -> bool {
    let Some(ready) = place else { return true };
    if ready.mark != Mark::Sent {
        return true;
    }
    let Ok(values) = wire::take_values(bytes, PLACES[1], 14) else { return false };
    for i in 0..values.len() {
        ready.w.push(values[i] as u16);
    }
    (ready.d, ready.mark) = (view::attempt(name, bytes), Mark::Free);
    true
}

/// The same for all attempts of a batch, in order.
fn take_all(held: &mut Held, bytes: &[u8]) -> bool {
    let mut good = true;
    for a in 0..held.attempts.len() {
        let name = Name { batch: held.digest, index: a };
        good = good && take_one(&mut held.attempts[a], &name, &bytes[COMMITMENT * a..][..COMMITMENT]);
    }
    good
}

/// Moves a kit out. What stays behind is wiped with its batch.
fn moved(kit: &mut Kit) -> Kit {
    Kit { slot: kit.slot, mask: kit.mask, bits: core::mem::take(&mut kit.bits) }
}

/// Moves attempt a out, in two rounds with its kit and keys, in frames of its own that it wipes. So the padding of
/// Held takes no bytes of the keys along.
fn waiting(made: &mut Made, a: usize, three: bool, keys: &[[Digest; 2]]) -> Box<Ready> {
    ct::wiped!(1 << 12, {
        let from = &mut made.attempts[a];
        let (packed, u) = (core::mem::take(&mut from.packed), core::mem::take(&mut from.u));
        let (gamma, labels) = (core::mem::take(&mut from.gamma), core::mem::take(&mut from.labels));
        let data = Attempt { packed, u, gamma, labels };
        let (kit, keys) =
            if three { (None, [[0; 64]; 2]) } else { (Some(moved(&mut made.kits[a])), keys[a]) };
        Box::new(Ready { data, kit, keys, w: Vec::new(), d: [0; 64], mark: Mark::Sent })
    })
}

/// The items of a batch with their first marks.
fn stocked(made: &mut Made, three: bool, keys: &[[Digest; 2]]) -> Held {
    let order = made.order;
    let (mut attempts, mut kits) = (Vec::with_capacity(order.attempts), Vec::with_capacity(order.kits));
    for a in 0..made.attempts.len() {
        attempts.push(Some(waiting(made, a, three, keys)));
    }
    for y in 0..if three { made.kits.len() } else { 0 } {
        kits.push(Some(Box::new((moved(&mut made.kits[y]), Mark::Free))));
    }
    let (coins, steps) = (vec![true; order.coins], Zeroizing::new(core::mem::take(&mut made.steps)));
    Held {
        digest: made.digest,
        rid: made.rid,
        turn: order.turn,
        attempts,
        kits,
        coins,
        steps,
        #[cfg(feature = "sealed")]
        signers: 0,
    }
}

/// The parts of two rounds. The verdict bits are erased, and so are the frames in which items are boxed next.
fn garbled(s: &Signer, made: &mut Made, fresh: &[u8; 48], out: &mut Vec<u8>) -> Zeroizing<Vec<[Digest; 2]>> {
    ct::wiped!(1 << 12, {
        let keys = garble::send(&s.share, s.seeds(), &s.layer, made, fresh, s.without.0, out);
        for y in 0..if s.holds(rule::COMMIT_ONCE) { made.kits.len() } else { 0 } {
            made.kits[y].bits.zeroize();
        }
        keys
    })
}

impl Party {
    /// Order unless the share is unchanged and was made on these keys, and for fixed signers. It holds no item.
    pub fn new(share: Share, keys: Keys) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if share.group.profile.firm {
                return Err(Abort::Order);
            }
            if share.group.profile.valid() && !share.group.profile.fixed() && share.fits(&keys) {
                Ok(Party::of(share, keys, None))
            } else {
                Err(Abort::Order)
            }
        })
    }

    /// For fixed signers and their helpers, after Setup::beside on the family of families::for_signers and a move of the
    /// key by fixed::Mover. Order unless all belong together, the move is whole and it names T holders.
    pub fn for_signers(mut share: Share, keys: Keys, second: Keys, moved: Moved) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if !share.group.profile.serves(moved.names.signers) {
                return Err(Abort::Order);
            }
            if share.group.profile.valid() && share.fits(&keys) && moved.fits(&share, &second) {
                share.group.profile.signers = moved.names.signers;
                Ok(Party::of(share, keys, Some((second, moved))))
            } else {
                Err(Abort::Order)
            }
        })
    }

    fn of(share: Share, keys: Keys, second: Option<(Keys, Moved)>) -> Party {
        Party {
            signer: Signer::new(share, keys, second),
            salt: None,
            drawn: Vec::new(),
            work: None,
            stock: Stock::default(),
            lists: Vec::new(),
            used: 0,
            #[cfg(feature = "sealed")]
            named: 0,
            #[cfg(feature = "sealed")]
            admitted: Vec::new(),
            #[cfg(feature = "lab")]
            again: Vec::new(),
        }
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        &self.signer.share.group
    }

    /// The attempts, kits and coins that it holds, and its open lists.
    pub fn held(&self) -> [usize; 4] {
        let mut out = [0, 0, 0, self.lists.len()];
        for b in 0..self.stock.0.len() {
            for i in 0..3 {
                out[i] += self.stock.count(b)[i];
            }
        }
        out
    }

    /// The attempts of all batches that it has joined since new.
    pub fn used(&self) -> u64 {
        self.used
    }

    /// Takes entries that show, close or spend, and gives a salt hashed from fresh. Order while a batch runs, and Used
    /// if the salt equals the one before.
    pub fn salt(&mut self, fresh: &[u8; 64], entries: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if self.work.is_some() {
                return Err(Abort::Order);
            }
            if self.settle(entries)? != entries.len() {
                return Err(Abort::Malformed);
            }
            #[cfg(not(feature = "sealed"))]
            let salt = Salt::draw(&self.signer.keys, &self.signer.share.group.kid, fresh);
            #[cfg(feature = "sealed")]
            let salt = self.next_salt(fresh)?;
            let out = salt.bytes().to_vec();
            if out == self.drawn {
                return Err(Abort::Used);
            }
            (self.salt, self.drawn) = (Some(salt), out.clone());
            Ok(out)
        })
    }

    /// Joins the batch of a request, forgets the salt and gives the message of Join. A request that fails a test changes
    /// nothing, and a batch that does not start costs the salt.
    pub fn join(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (request, order) = self.admits(request)?;
            let s = &self.signer;
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            let held = if let Some((_, moved)) = &s.second { moved.names.encode() } else { Vec::new() };
            let (batch, out) = Batch::start(&s.share, &s.keys, salt, (&request, &held), &order, s.without)?;
            #[cfg(feature = "sealed")]
            {
                self.named = crate::sealed::asked(&s.share.group.profile, &request.body)?.0.named();
            }
            (self.work, self.used) = (Some(Box::new(batch)), self.used + order.attempts as u64);
            Ok(out)
        })
    }

    /// The tests on a request.
    fn admits(&self, request: &[u8]) -> Result<(Request, Order), Abort> {
        let (Some(salt), true) = (&self.salt, self.work.is_none()) else { return Err(Abort::Order) };
        let (request, s) = (Request::decode(request)?, &self.signer);
        request.admits(&s.keys, salt)?;
        #[cfg(not(feature = "sealed"))]
        let order = Order::decode(&s.share.group.profile, &request.body)?;
        #[cfg(feature = "sealed")]
        let order = self.asked(&request.body)?;
        let all = (request.preparers == s.share.group.profile.all()) & (request.outsiders == 0);
        if !all || self.stock.0.len() >= MOST_HELD { Err(Abort::Order) } else { Ok((request, order)) }
    }

    /// Whether the next reply of the batch in work goes to verdict.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.work {
            Some(batch) => batch.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes a reply of the batch in work, and gives the next message. A refusal fails the batch.
    pub fn step(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(batch) = &mut self.work else { return Err(Abort::Order) };
        let out = batch.step(&self.signer.share, (&self.signer.keys, self.signer.seeds()), reply);
        if out.is_err() {
            self.work = None;
        }
        out
    }

    /// Takes the reply to Verdict. A pass gives Commit, and it holds what was made unless it is a helper or outside the
    /// named signers. Used if the last digest of a held batch has the same first eight bytes. The caller erases the fresh
    /// bytes, which a sealed key does not read.
    pub fn verdict(&mut self, fresh: &[u8; 48], reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some(batch) = self.work.take() else { return Err(Abort::Order) };
            let made = batch.finish(&self.signer.share, reply)?;
            if self.stock.batch(&made.digest[..8]).is_some() {
                return Err(Abort::Used);
            }
            Ok(self.commit(made, fresh))
        })
    }

    fn commit(&mut self, mut made: Made, fresh: &[u8; 48]) -> Vec<u8> {
        let (s, mut out) = (&self.signer, Vec::new());
        let three = three(s);
        #[cfg(feature = "sealed")]
        if let Some(own) = &s.sealed
            && s.holds(rule::SEEDS)
        {
            crate::sealed::seeds(&s.share, own, &mut made);
        }
        commit::send(&s.share, &s.layer, (&made.digest, &made.nonces), fresh, &mut out);
        let keys = if three { Zeroizing::new(Vec::new()) } else { garbled(s, &mut made, fresh, &mut out) };
        if s.share.group.profile.signs(s.share.me) {
            self.stock.0.push(stocked(&mut made, three, &keys));
            #[cfg(feature = "sealed")]
            self.bind();
        }
        #[cfg(feature = "lab")]
        self.keep_nonces(&mut made);
        ct::open_slice(&out);
        out
    }

    /// Puts the sets of signers that batches may name from now on. Held items stay.
    #[cfg(feature = "sealed")]
    pub fn admit(&mut self, sets: &[Set]) {
        self.admitted = sets.to_vec();
    }

    /// The order of a body. Order if it names signers that are not admitted.
    #[cfg(feature = "sealed")]
    fn asked(&self, body: &[u8]) -> Result<Order, Abort> {
        let (p, bytes) = crate::sealed::asked(&self.signer.share.group.profile, body)?;
        let order = Order::decode(&p, bytes)?;
        let admitted = self.admitted.contains(&p.named()) || !self.signer.holds(rule::ADMITTED);
        if p.named() == 0 || admitted { Ok(order) } else { Err(Abort::Order) }
    }

    /// The salt of a plain or a sealed key.
    #[cfg(feature = "sealed")]
    fn next_salt(&mut self, fresh: &[u8; 64]) -> Result<Salt, Abort> {
        let s = &mut self.signer;
        match &s.sealed {
            Some(own) => Salt::sealed(&mut s.keys, &s.share.group.kid, &own.digest, fresh),
            None if s.keys.sealed() => Err(Abort::Order),
            None => Ok(Salt::draw(&s.keys, &s.share.group.kid, fresh)),
        }
    }

    /// Binds the newest batch to the signers that it names. Another holder keeps nothing of it.
    #[cfg(feature = "sealed")]
    fn bind(&mut self) {
        let (last, named) =
            (self.stock.0.len() - 1, if self.signer.holds(rule::NAMED) { self.named } else { 0 });
        self.stock.0[last].signers = named;
        if named != 0 && (named >> self.signer.share.me) & 1 == 0 {
            self.stock.spend(last, 3, 0);
        }
    }

    /// Takes the commitments of a batch, once: eight bytes of its last digest, and then those of all its attempts.
    pub fn take(&mut self, message: &[u8]) -> Result<(), Abort> {
        if message.len() < 8 {
            return Err(Abort::Malformed);
        }
        let Some(b) = self.stock.batch(&message[..8]) else { return Err(Abort::Used) };
        if message.len() != 8 + COMMITMENT * self.stock.0[b].attempts.len() {
            return Err(Abort::Malformed);
        }
        if take_all(&mut self.stock.0[b], &message[8..]) { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// Fails the batch in work, as after a timeout.
    pub fn abandon(&mut self) {
        self.work = None;
    }

    /// Closes all lists, as after a timeout or when the caller takes its approvals back.
    pub fn withdraw(&mut self) {
        while !self.lists.is_empty() {
            self.close(0, MOST_POSITIONS);
        }
    }

    /// Fails the batch in work and spends all items.
    pub fn discard(&mut self) {
        (self.work, self.stock) = (None, Stock::default());
        self.lists.clear();
    }

    /// The open list on the coin that ten bytes name.
    fn list(&self, name: &[u8]) -> Option<usize> {
        let mut out = None;
        for i in 0..self.lists.len() {
            if out.is_none() && hits(&self.lists[i].coin, &name[..8], 2, index(&name[8..]), true) {
                out = Some(i);
            }
        }
        out
    }

    /// Forgets a list. It frees the attempts from position keep on with their unmasked kits, and spends all else.
    fn close(&mut self, at: usize, keep: usize) {
        let forgets = self.signer.holds(rule::FORGET) | (keep == MOST_POSITIONS);
        for i in 0..self.lists[at].positions.len() {
            leave(&self.signer, &mut self.stock, &self.lists[at].positions[i], i >= keep, forgets);
        }
        if forgets {
            self.lists.remove(at);
        }
        self.stock.sweep();
    }

    /// Spends an attempt (kind 0), a kit (1), a coin (2) or all items of a batch (3), and closes each list that names it.
    fn spend(&mut self, first: &[u8], kind: u8, at: usize) {
        let (three, mut i) = (three(&self.signer), 0);
        while i < self.lists.len() {
            if names(&self.lists[i], three, first, kind, at) {
                self.close(i, MOST_POSITIONS);
            } else {
                i += 1;
            }
        }
        if let Some(b) = self.stock.batch(first) {
            self.stock.spend(b, kind, at);
        }
        self.stock.sweep();
    }

    /// Reclaim, on the whole key. A false showing closes the list.
    fn show(&mut self, at: usize, position: usize, key: &[u8]) -> Result<(), Abort> {
        let (accept, whole) = (&self.lists[at].accept, view::key_bytes(&self.signer.share.group.profile));
        let good = position < accept.len()
            && (hash::same(&accept[position][..whole], key) || !self.signer.holds(rule::SHOWING));
        self.close(at, if good { position + 1 } else { MOST_POSITIONS });
        if good { Ok(()) } else { Err(Abort::Test) }
    }

    /// Takes the entry that shows, closes or spends at the start of b, after count others, and gives its length.
    fn entry(&mut self, b: &[u8], count: usize) -> Result<usize, Abort> {
        let (kind, rest, key) = (b[0], &b[1..], view::key_bytes(&self.signer.share.group.profile));
        let len = if kind == view::SHOW { 11 + key } else { 10 + (kind == view::SPEND) as usize };
        if kind > view::SPEND || rest.len() < len || count == MOST_ENTRIES {
            return Err(Abort::Malformed);
        }
        if kind == view::SPEND {
            if rest[10] > 3 {
                return Err(Abort::Malformed);
            }
            self.spend(&rest[..8], rest[10], index(&rest[8..]));
        } else if let Some(list) = self.list(rest) {
            if kind == view::SHOW {
                self.show(list, rest[10] as usize, &rest[11..len])?;
            } else {
                self.close(list, MOST_POSITIONS);
            }
        }
        Ok(1 + len)
    }

    /// Takes the entries that show, close or spend, and gives the place of the first other byte.
    fn settle(&mut self, entries: &[u8]) -> Result<usize, Abort> {
        let (mut at, mut count, mut fault, mut more) = (0, 0, None, settles(entries, 0));
        while more {
            match self.entry(&entries[at..], count) {
                Ok(len) => at += len,
                Err(why) => fault = Some(why),
            }
            count += 1;
            more = fault.is_none() && settles(entries, at);
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(at),
        }
    }

    /// The lists that wait for their approval, the oldest first.
    pub fn waiting(&self) -> Vec<Waiting> {
        let mut out = Vec::new();
        for i in 0..self.lists.len() {
            if let Some(list) = self.lists[i].waiting() {
                out.push(list);
            }
        }
        out
    }

    /// Takes the late approval of the list with this d_1. Order, with no change, unless such a list waits and has the
    /// key, the signers and mu of the approval.
    pub fn approve(&mut self, approval: Approval, list: &Digest) -> Result<(), Abort> {
        let (s, mut taken) = (&self.signer, false);
        if approval.key != (s.share.group.kid, s.share.group.tr) {
            return Err(Abort::Order);
        }
        for i in 0..self.lists.len() {
            taken = taken || self.lists[i].approve(s, list, approval.signers, &approval.mu);
        }
        if taken { Ok(()) } else { Err(Abort::Order) }
    }

    /// The place of the open list with this d_1, or the number of lists.
    fn find(&self, list: &Digest) -> usize {
        let mut at = 0;
        while at < self.lists.len() && !self.lists[at].named(list) {
            at += 1;
        }
        at
    }

    /// Closes the list with this d_1, as when the caller declines its message, ends the wait or takes the approval
    /// back. True only if the list was open and none of its bodies has left.
    pub fn decline(&mut self, list: &Digest) -> bool {
        let at = self.find(list);
        if at == self.lists.len() {
            return false;
        }
        let in_time = self.lists[at].accept.is_empty();
        self.close(at, MOST_POSITIONS);
        in_time
    }

    /// Takes a message: entries that show, close or spend, and then at most one List or Step, whose answer it gives. A
    /// List takes the approval, and a Step drops it. Order at a Step says that its list waits. The entries ahead of it
    /// have then been taken, and the list has not changed.
    #[cfg_attr(
        feature = "levers",
        doc = "With the index first, the last entry may also be its List or Respond."
    )]
    pub fn sign(&mut self, approval: Option<Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, { self.respond(&approval, false, message) })
    }

    /// The same with an announcement, so that a List starts a list that waits. A profile without late approval refuses
    /// the List.
    pub fn announce(&mut self, announcement: Announcement, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let admitted = if self.signer.share.group.profile.late { Some(announcement.0) } else { None };
            self.respond(&admitted, true, message)
        })
    }

    fn respond(&mut self, word: &Option<Approval>, waits: bool, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let (at, mut out) = (self.settle(message)?, Vec::new());
        #[cfg(feature = "levers")]
        if levers::answers(message, at) {
            return self.answer((word, waits), &message[at..]);
        }
        if at < message.len() && message[at] == view::LIST {
            let started = match word {
                Some(approval) => self.start(
                    (approval, waits),
                    &message[at + 1..],
                    &mut out,
                    #[cfg(feature = "levers")]
                    false,
                ),
                None => Err(Abort::Order),
            };
            if started.is_err() {
                self.close_named(&message[at + 1..]);
            }
            started?;
        } else if at < message.len() {
            self.advance(&message[at + 1..], &mut out)?;
        }
        ct::open_slice(&out);
        Ok(out)
    }

    /// The Step on the list at this place, unless it has no count or the list waits.
    fn step_at(&mut self, at: usize, waits: bool, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        if b.len() <= 10 || waits {
            return Err(Abort::Malformed);
        }
        self.lists[at].step(&self.signer, &mut self.stock, b[10] as usize, &b[11..], out)
    }

    fn advance(&mut self, b: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        if b.len() < 10 {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.list(b) else { return Err(Abort::Used) };
        let waits = b.len() > 10 && self.lists[at].holds_back(&self.signer, b[10] as usize);
        if waits && self.lists[at].fits(b[10] as usize, &b[11..]) {
            return Err(Abort::Order);
        }
        let result = self.step_at(at, waits, b, out);
        if result.is_err() {
            out.zeroize();
            self.close(at, MOST_POSITIONS);
        }
        result
    }

    /// The items that a List names: the coin, and then those of each position.
    fn names(&self, b: &[u8]) -> Result<Vec<Name>, Abort> {
        let each = 1 + three(&self.signer) as usize;
        if b.is_empty() || b.len() < 5 + 8 * b[0] as usize {
            return Err(Abort::Malformed);
        }
        let (batches, items) = (b[0] as usize, &b[2 + 8 * b[0] as usize..]);
        let (count, mut out) = (b[1 + 8 * batches] as usize, Vec::new());
        if count == 0 || count > MOST_POSITIONS || items.len() != 3 * (1 + each * count) {
            return Err(Abort::Malformed);
        }
        let mut fault = None;
        for i in 0..1 + each * count {
            if fault.is_none() {
                match self.name(&b[1..1 + 8 * batches], &items[3 * i..]) {
                    Ok(name) => out.push(name),
                    Err(why) => fault = Some(why),
                }
            }
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(out),
        }
    }

    /// The item with the number of its batch and its index at the start of item.
    fn name(&self, batches: &[u8], item: &[u8]) -> Result<Name, Abort> {
        let from = 8 * item[0] as usize;
        if from >= batches.len() {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.stock.batch(&batches[from..from + 8]) else { return Err(Abort::Used) };
        Ok(Name { batch: self.stock.0[at].digest, index: index(&item[1..]) })
    }

    /// Closes the open list on the coin that a refused List names.
    fn close_named(&mut self, b: &[u8]) {
        let at = if b.len() > 4 { 6 + 8 * b[4] as usize } else { b.len() };
        if at + 3 <= b.len() && b[at] < b[4] {
            let (mut short, from) = ([0; 10], 5 + 8 * b[at] as usize);
            short[..8].copy_from_slice(&b[from..from + 8]);
            short[8..].copy_from_slice(&b[at + 1..at + 3]);
            if let Some(open) = self.list(&short) {
                self.close(open, MOST_POSITIONS);
            }
        }
    }

    /// Whether the signers fit the profile and the approval, and a further list may open.
    fn approved(&self, approval: &Approval, signers: Set) -> bool {
        let (group, me) = (&self.signer.share.group, self.signer.share.me);
        let p = &group.profile;
        let fits =
            signers & !p.all() == 0 && signers.count_ones() as usize == p.t && (signers >> me) & 1 == 1;
        let approved = approval.key == (group.kid, group.tr) && approval.signers == signers;
        fits && (!p.fixed() || signers == p.signers) && approved && self.lists.len() < MOST_HELD
    }

    /// Marks the items of a new list.
    fn list_items(&mut self, positions: &[(Name, Name)]) {
        for i in 0..positions.len() {
            self.stock.mark_attempt(&positions[i].0, Some(Mark::Listed));
            if three(&self.signer) {
                self.stock.mark_kit(&positions[i].1, Some(Mark::Listed));
            }
        }
    }

    /// List. A refusal changes nothing.
    fn start(
        &mut self,
        (approval, waits): (&Approval, bool),
        b: &[u8],
        out: &mut Vec<u8>,
        #[cfg(feature = "levers")] index: bool,
    ) -> Result<(), Abort> {
        if b.len() < 4 {
            return Err(Abort::Malformed);
        }
        let signers = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        if !self.approved(approval, signers) {
            return Err(Abort::Order);
        }
        let (names, mut digests) = (self.names(&b[4..])?, Vec::new());
        #[cfg(feature = "sealed")]
        if !crate::sealed::serve(&self.stock, &names, signers) {
            return Err(Abort::Used);
        }
        let each = 1 + three(&self.signer) as usize;
        let (coin, positions) = (names[0], pairs(&names, each));
        let Some(from) = self.stock.batch(&coin.batch) else { return Err(Abort::Used) };
        let coins = &self.stock.0[from].coins;
        let unspent = coin.index < coins.len() && coins[coin.index];
        if !unspent || !free(&self.signer, &self.stock, &positions, &mut digests) {
            return Err(Abort::Used);
        }
        self.stock.spend(from, 2, coin.index);
        self.list_items(&positions);
        let (view, rid) = ((signers, &approval.mu, waits), self.stock.0[from].rid);
        self.lists.push(Box::new(List::start(
            &self.signer,
            view,
            (coin, &rid),
            positions,
            &digests,
            out,
            #[cfg(feature = "levers")]
            index,
        )));
        self.stock.sweep();
        Ok(())
    }
}

#[cfg(all(test, feature = "lab"))]
mod tests {
    use super::*;

    #[test]
    fn a_showing_takes_the_whole_key() {
        for (form, whole) in [(Form::Three, 32), (Form::Two, 64)] {
            for len in [0, 1, 31, 32, 33, 63, 64] {
                let (signer, stock, mut list) = crate::list::tests::listed(form);
                let mut key = [0; 64];
                key[..whole].fill(9);
                list.accept.push(key);
                let mut party = Party::of(signer.share, signer.keys, None);
                (party.stock, party.lists) = (stock, vec![Box::new(list)]);
                assert_eq!(party.show(0, 0, &key[..len]).is_ok(), len == whole);
                assert_eq!(party.held()[0], if len == whole { 2 } else { 0 });
            }
        }
    }
}
