//! A holder: it prepares batches, keeps items and signs.
#[cfg(feature = "lab")]
mod lab;

use crate::Abort;
use crate::answer;
use crate::answer::Statistic;
use crate::attempts;
use crate::deposits;
use crate::items::Blinds;
use crate::items::Kit;
use crate::items::Nonce;
use crate::key::Group;
use crate::key::Share;
use crate::kits;
use crate::noise::Noise;
use crate::nonces;
use crate::order::Name;
use crate::order::Order;
use crate::order::Task;
use crate::pool::Flight;
use crate::pool::Held;
use crate::pool::Item;
use crate::pool::Pool;
use crate::pool::State;
use crate::profile::CORE;
use crate::profile::Kind;
use crate::release;
use crate::rule;
use crate::sign;
use crate::sign::Step;
use crate::view::Limits;
use crate::view::View;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::prime;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// Bytes of the head of an entry: its kind, eight bytes of the batch's last digest and the number of the attempt.
pub const ENTRY: usize = 10;
/// The entry that starts an attempt.
pub const START: u8 = 0;
/// The entry with the reply to the last step.
pub const REPLY: u8 = 1;
/// The entry that asks for the next step.
pub const NEXT: u8 = 2;
/// The entry that closes an attempt.
pub const CLOSE: u8 = 3;
/// The most entries of a message.
pub const MOST_ENTRIES: usize = 256;
/// The most names in a list of dropped items.
pub const MOST_DROPPED: usize = 2048;
/// The most blocks, nonces, kits, pools and attempts that a party holds, all together.
pub const MOST_HELD: usize = 8192;

/// The caller's approval of a message under one key and for one set of signers. It stands as long as the caller hands it to sign.
pub struct Approval {
    key: (Digest, [u8; 64]),
    signers: Set,
    message: Digest,
    mu: [u8; 64],
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, signers: Set, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let (message, mu) = digests(group, ctx, message)?;
        Some(Approval { key: (group.kid, group.tr), signers, message, mu })
    }
}

/// The digest of the formatted message, and mu. None for a context above 255 bytes.
pub(crate) fn digests(group: &Group, ctx: &[u8], message: &[u8]) -> Option<(Digest, [u8; 64])> {
    let mu = mldsa::hash::mu(&group.tr, ctx, message)?;
    Some((hash::digest("serac/message", &[&[0, ctx.len() as u8], ctx, message]), mu))
}

/// The items, pools and attempts that a task may add to what a party holds.
fn room(task: &Task, stages: usize) -> usize {
    match task {
        Task::Attempts(_, names) => names.len() * (1 + stages),
        Task::Nonces(count, _) => *count,
        Task::Kits(count) => count + 1,
    }
}

enum Running {
    Attempts(Box<attempts::Batch>),
    Nonces(Box<nonces::Batch>),
    Kits(Box<kits::Batch>),
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    share: Share,
    keys: Keys,
    layer: Zeroizing<Vec<Key>>,
    limits: Limits,
    noise: Noise,
    salt: Option<Salt>,
    /// The last salt that it gave.
    last: Option<Digest>,
    work: Option<(Running, Order)>,
    pool: Pool,
    used: (u64, u64),
    batches: u64,
    /// The sets of signers that batches of a sealed key may name.
    #[cfg(feature = "sealed")]
    admitted: Vec<Set>,
}

impl Party {
    /// Order unless these are the keys that the share has admitted. It holds no item.
    pub fn new(share: Share, keys: Keys) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if !share.group.profile.valid() || !share.fits(&keys) {
                return Err(Abort::Order);
            }
            let (limits, noise) = (Limits::new(&share.group.profile), Noise::new(&share.group.profile));
            #[cfg(feature = "sealed")]
            let limits = limits.of(&share.group);
            let layer = Zeroizing::new(sign::layer(&keys, &share.group.kid));
            let (pool, used) = (Pool::default(), (0, 0));
            Ok(Party {
                share,
                keys,
                layer,
                limits,
                noise,
                salt: None,
                last: None,
                work: None,
                pool,
                used,
                batches: 0,
                #[cfg(feature = "sealed")]
                admitted: Vec::new(),
            })
        })
    }

    /// Puts the sets of signers that batches of a sealed key may name from now on. There is none at first, and held
    /// items stay.
    #[cfg(feature = "sealed")]
    pub fn admit_signers(&mut self, sets: &[Set]) {
        self.admitted = sets.to_vec();
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        &self.share.group
    }

    /// The blocks and nonces, the kits and pools, and the open attempts that it holds.
    pub fn held(&self) -> (usize, usize, usize) {
        (self.pool.items.len(), self.pool.kits.len() + self.pool.pools.len(), self.pool.attempts.len())
    }

    /// The attempts of all batches that it has joined since new, whatever their end, and its releases.
    pub fn used(&self) -> (u64, u64) {
        self.used
    }

    /// The batches of all three kinds that it has joined since new, whatever their end. The count stops at 2^64 - 1.
    pub fn batches(&self) -> u64 {
        self.batches
    }

    /// Bytes that its items and attempts take when packed, without what a flight keeps. They are never written out.
    pub fn held_bytes(&self) -> usize {
        let c = &self.share.group.profile.cores;
        self.pool.bytes(c.small().m, c.middle + 4)
    }

    /// Whether this is the last salt that it gave.
    fn gave(&self, salt: &Digest) -> bool {
        match &self.last {
            Some(last) => *last == *salt,
            None => false,
        }
    }

    /// Drops the listed items, and gives the salt that the fresh bytes make. Order while a batch is in work, and on
    /// plain keys Used if the bytes are those of the last salt.
    pub fn salt(&mut self, fresh: &[u8; 64], dropped: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.work.is_some() {
            return Err(Abort::Order);
        }
        if !dropped.len().is_multiple_of(10) || dropped.len() > 10 * MOST_DROPPED {
            return Err(Abort::Malformed);
        }
        for i in 0..dropped.len() / 10 {
            let index = dropped[10 * i + 8] as usize + 256 * dropped[10 * i + 9] as usize;
            self.pool.drop_named(&dropped[10 * i..10 * i + 8], index);
        }
        let salt = Salt::draw(&self.keys, &self.share.group.kid, fresh);
        if !self.keys.sealed() & self.gave(&salt.bytes()) {
            return Err(Abort::Used);
        }
        #[cfg(feature = "sealed")]
        let salt = if self.keys.sealed() {
            Salt::sealed(&mut self.keys, &self.share.group.kid, &self.share.keys, fresh)?
        } else {
            salt
        };
        let out = salt.bytes();
        (self.salt, self.last) = (Some(salt), Some(out));
        Ok(out.to_vec())
    }

    /// Used unless it holds the pool for these signers, and Malformed if the kind of key names none, or needs one.
    fn holds_pool(&self, pool: &Option<Digest>, signers: Set) -> Result<(), Abort> {
        let first = self.share.group.profile.kind == Kind::First;
        let Some(pool) = pool else { return if first { Err(Abort::Malformed) } else { Ok(()) } };
        if !first {
            return Err(Abort::Malformed);
        }
        match self.pool.pool(pool) {
            Some(at) if self.pool.pools[at].1 == signers => Ok(()),
            _ => Err(Abort::Used),
        }
    }

    /// The tests on what an order names, and the places of the named items.
    fn places(&self, order: &Order) -> Result<Vec<usize>, Abort> {
        match &order.task {
            Task::Attempts(turn, names) => {
                if *turn >= self.share.group.profile.t {
                    return Err(Abort::Order);
                }
                self.pool.admits(&self.limits, names, order.signers, self.share.me)
            }
            Task::Nonces(_, pool) => {
                self.holds_pool(pool, order.signers)?;
                Ok(Vec::new())
            }
            Task::Kits(_) => Ok(Vec::new()),
        }
    }

    /// All tests on a request. A refusal changes nothing.
    fn admit(&self, bytes: &[u8]) -> Result<(Request, Order, Vec<usize>), Abort> {
        let Some(salt) = &self.salt else { return Err(Abort::Order) };
        if self.work.is_some() {
            return Err(Abort::Order);
        }
        let (request, p) = (Request::decode(bytes)?, &self.share.group.profile);
        request.admits(&self.keys, salt)?;
        let order = Order::decode(p, &request.body)?;
        if p.roles(order.signers, request.preparers, 0).is_none() || request.outsiders != 0 {
            return Err(Abort::Order);
        }
        #[cfg(feature = "sealed")]
        if p.sealed && !self.admitted.contains(&order.signers) && self.limits.holds(rule::NAMED) {
            return Err(Abort::Order);
        }
        let (items, kits, open) = self.held();
        if items + kits + open + room(&order.task, p.cores.stages) > MOST_HELD {
            return Err(Abort::Order);
        }
        let places = self.places(&order)?;
        Ok((request, order, places))
    }

    /// Starts the batch of an order.
    fn begin(
        &self,
        salt: Salt,
        request: &Request,
        order: &Order,
        places: &[usize],
        fresh: &[u8; 48],
    ) -> Result<(Running, Vec<u8>), Abort> {
        let (share, keys, signers) = (&self.share, &self.keys, order.signers);
        match &order.task {
            Task::Attempts(turn, names) => {
                let (noise, limits, items) = (&self.noise, &self.limits, &self.pool.items);
                let (b, out) = attempts::Batch::start(
                    share, keys, noise, limits, salt, request, signers, *turn, names, items, places, fresh,
                )?;
                Ok((Running::Attempts(Box::new(b)), out))
            }
            Task::Nonces(count, _) => {
                let (b, out) =
                    nonces::Batch::start(share, keys, salt, request, &self.limits, signers, *count)?;
                Ok((Running::Nonces(Box::new(b)), out))
            }
            Task::Kits(count) => {
                let (b, out) = kits::Batch::start(share, keys, salt, request, signers, *count)?;
                Ok((Running::Kits(Box::new(b)), out))
            }
        }
    }

    /// Joins the batch of a request: it forgets the salt, closes the attempts whose items are named, locks these items
    /// and gives the message of Join. The caller erases the fresh bytes.
    pub fn join(&mut self, fresh: &[u8; 48], request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (request, order, places) = self.admit(request)?;
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            let (running, out) = self.begin(salt, &request, &order, &places, fresh)?;
            if let Task::Attempts(_, names) = &order.task {
                self.used.0 += names.len() as u64;
            }
            self.batches = self.batches.saturating_add(1);
            self.pool.lock(&self.limits, &places);
            self.work = Some((running, order));
            Ok(out)
        })
    }

    /// Whether the next reply of the batch in work goes to verdict.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.work {
            Some((Running::Attempts(b), _)) => b.waits_for_verdict(),
            Some((Running::Nonces(b), _)) => b.waits_for_verdict(),
            Some((Running::Kits(b), _)) => b.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes a reply of the batch in work, and gives the next message. A refusal fails the batch.
    pub fn step(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = match &mut self.work {
            Some((Running::Attempts(b), _)) => b.step(&self.share, &self.keys, reply),
            Some((Running::Nonces(b), _)) => b.step(&self.share, &self.keys, reply),
            Some((Running::Kits(b), _)) => b.step(&self.share, &self.keys, reply),
            None => return Err(Abort::Order),
        };
        if out.is_err() {
            self.abandon();
        }
        out
    }

    /// Takes the reply to Verdict. At a pass it holds what the batch has made, and a helper of the first kind gives its
    /// deposits. Else the batch fails, with Used if an item, kit, pool or open attempt bears its last digest.
    pub fn verdict(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Some((running, order)) = self.work.take() else { return Err(Abort::Order) };
            let out = self.end(running, &order, reply);
            if out.is_err() {
                self.pool.fail(&self.limits);
            }
            out
        })
    }

    /// Used if the pool knows this last digest, so that no name stands twice.
    fn unknown(&self, batch: &Digest) -> Result<(), Abort> {
        if self.pool.knows(batch) { Err(Abort::Used) } else { Ok(()) }
    }

    fn end(&mut self, running: Running, order: &Order, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        match (running, &order.task) {
            (Running::Attempts(b), Task::Attempts(_, names)) => {
                let mut made = b.finish(&self.share, reply)?;
                self.unknown(&made.digest)?;
                for k in 0..made.attempts.len() {
                    made.attempts[k].void |= !self.limits.holds(rule::TRUE_VOIDS);
                }
                self.pool.pass(&self.limits, names, order.signers, made);
                Ok(Vec::new())
            }
            (Running::Nonces(b), Task::Nonces(_, pool)) => {
                let (digest, made) = b.finish(&self.share, reply)?;
                self.unknown(&digest)?;
                Ok(self.hold_nonces(&digest, order.signers, *pool, made))
            }
            (Running::Kits(b), _) => {
                let (digest, made, blinds) = b.finish(&self.share, reply)?;
                self.unknown(&digest)?;
                Ok(self.hold_kits(&digest, order.signers, made, blinds))
            }
            _ => Err(Abort::Order),
        }
    }

    fn hold_nonces(
        &mut self,
        batch: &Digest,
        signers: Set,
        pool: Option<Digest>,
        mut made: Vec<Nonce>,
    ) -> Vec<u8> {
        if (signers >> self.share.me) & 1 == 1 {
            while let Some(y) = made.pop() {
                let name = Name { batch: *batch, index: made.len() };
                self.pool.items.push(Held { name, item: Item::Nonce(y, pool), state: State::Free });
            }
        } else if let Some(pool) = pool
            && let Some(at) = self.pool.pool(&pool)
        {
            return deposits::of_nonces(
                (&self.share, &self.limits),
                &self.layer,
                &pool,
                &self.pool.pools[at].2,
                batch,
                &made,
            );
        }
        Vec::new()
    }

    fn hold_kits(&mut self, batch: &Digest, signers: Set, mut made: Vec<Kit>, blinds: Blinds) -> Vec<u8> {
        let (mut out, first) = (Vec::new(), self.share.group.profile.kind == Kind::First);
        if (signers >> self.share.me) & 1 == 1 {
            while let Some(kit) = made.pop() {
                self.pool.kits.push((Name { batch: *batch, index: made.len() }, Box::new(kit)));
            }
        } else if first {
            out = deposits::of_pool((&self.share, &self.limits), &self.layer, batch, &blinds, &made);
        }
        made.clear();
        made.spare_capacity_mut().zeroize();
        if first {
            self.pool.pools.push((*batch, signers, Box::new(blinds)));
        }
        out
    }

    /// Fails the batch in work, as after a timeout.
    pub fn abandon(&mut self) {
        self.work = None;
        self.pool.fail(&self.limits);
    }

    /// Closes all attempts that have left ready, as when the caller takes an approval back.
    pub fn withdraw(&mut self) {
        self.pool.close_flights();
    }

    /// Fails the batch in work and drops all items and attempts.
    pub fn discard(&mut self) {
        (self.work, self.pool) = (None, Pool::default());
    }

    /// Takes a list of entries under the caller's approval, and gives what they make this signer send. At a refusal it
    /// sends nothing and closes all attempts that have left ready.
    pub fn sign(&mut self, approval: &Approval, entries: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (mut out, mut at, mut count, mut state) = (Vec::new(), 0, 0, Ok(()));
            if approval.key != (self.share.group.kid, self.share.group.tr) {
                state = Err(Abort::Order);
            }
            while state.is_ok() && at < entries.len() {
                let entry = if count < MOST_ENTRIES {
                    self.entry(approval, &entries[at..], &mut out)
                } else {
                    Err(Abort::Malformed)
                };
                match entry {
                    Ok(read) => (at, count) = (at + read, count + 1),
                    Err(why) => state = Err(why),
                }
            }
            match state {
                Ok(()) => Ok(out),
                Err(why) => {
                    self.pool.close_flights();
                    Err(why)
                }
            }
        })
    }

    /// Whether an attempt is bound to this message, and waits for a reply (true) or for Next (false).
    fn in_turn(&self, approval: &Approval, at: usize, reply: bool) -> bool {
        match &self.pool.attempts[at].flight {
            Some(f) => f.message == approval.message && (f.waits == reply || !self.limits.holds(rule::ONCE)),
            None => false,
        }
    }

    /// Takes the first entry, and gives its length.
    fn entry(&mut self, approval: &Approval, bytes: &[u8], out: &mut Vec<u8>) -> Result<usize, Abort> {
        if bytes.len() < ENTRY || bytes[0] > CLOSE {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.pool.attempt(&bytes[1..9], bytes[9] as usize) else {
            return if bytes[0] == CLOSE { Ok(ENTRY) } else { Err(Abort::Order) };
        };
        if bytes[0] == CLOSE {
            self.pool.close(at);
            return Ok(ENTRY);
        }
        if self.pool.attempts[at].signers != approval.signers {
            return Err(Abort::Order);
        }
        if bytes[0] == START {
            self.start(approval, at, out)?;
            return Ok(ENTRY);
        }
        if !self.in_turn(approval, at, bytes[0] == REPLY) {
            return Err(Abort::Order);
        }
        if bytes[0] == REPLY {
            return Ok(ENTRY + self.reply(at, &bytes[ENTRY..])?);
        }
        let Some(mut f) = self.pool.attempts[at].flight.take() else { return Err(Abort::Order) };
        let read = self.next(at, &mut f, &bytes[ENTRY..], out);
        let last = self.share.group.profile.cores.stages
            + 1
            + (self.share.group.profile.kind == Kind::First) as usize;
        if read.is_err() || f.sent == last {
            self.pool.close(at);
        } else {
            self.pool.attempts[at].flight = Some(f);
        }
        Ok(ENTRY + read?)
    }

    fn start(&mut self, approval: &Approval, at: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let open = &self.pool.attempts[at];
        if open.flight.is_some() && self.limits.holds(rule::ONCE) {
            return Err(Abort::Order);
        }
        let d = sign::first(&self.limits, &open.batch, open.k, &approval.message);
        let view = View::new(&self.limits, &open.data.difference, &approval.mu, open.signers);
        let step = Step { signers: open.signers, d };
        #[cfg(feature = "sealed")]
        let from = self.limits.room(&view.parts, 0, self.share.me, out);
        step.top(&self.share, &self.layer, &self.limits, &view, &open.data, out);
        #[cfg(feature = "sealed")]
        step.seal(&self.share, &self.layer, &self.limits, 0, (out, from));
        let (message, rest, own, opened) = (approval.message, vec![0; CORE], (F::ZERO, K::ZERO), Vec::new());
        let flight =
            Flight { message, view, d, sent: 0, waits: true, rest, kit: None, point: 0, own, opened };
        self.pool.attempts[at].flight = Some(Box::new(flight));
        Ok(())
    }

    /// Takes the reply to the last step, and gives its length. The attempt waits until all tests are made.
    fn reply(&mut self, at: usize, bytes: &[u8]) -> Result<usize, Abort> {
        let Some(f) = &mut self.pool.attempts[at].flight else { return Err(Abort::Order) };
        let p = &self.share.group.profile;
        if f.sent > p.cores.stages {
            if bytes.len() < answer::OPEN {
                return Err(Abort::Malformed);
            }
            deposits::Both::zeros((1, 1)).add(&bytes[..answer::OPEN])?;
            (f.opened, f.waits) = (bytes[..answer::OPEN].to_vec(), false);
            return Ok(answer::OPEN);
        }
        let tags = p.kind == Kind::First && f.sent == p.cores.stages;
        let common = self.limits.reply_bytes(&f.view.parts, f.sent);
        if bytes.len() < common + 64 * tags as usize {
            return Err(Abort::Malformed);
        }
        let mut sums = (F::ZERO, K::ZERO);
        if tags {
            sums = (wire::take_f(&bytes[common..common + 32])?, K::decode(&bytes[common + 32..]));
        }
        let passes = f.view.take(&self.limits, f.sent, &bytes[..common])?;
        if tags && self.limits.holds(rule::TAGS) && !sign::check(&self.share, &f.view, &f.own, &sums) {
            self.discard();
            return Err(Abort::Test);
        }
        (f.d, f.waits) = (sign::next(&self.limits, &f.d, &bytes[..common]), false);
        if !passes && self.limits.holds(rule::CLOSE) {
            self.pool.close(at);
        }
        Ok(common + 64 * tags as usize)
    }

    /// Takes an item out of memory.
    fn spend(&mut self, at: usize, part: usize) -> Result<Held, Abort> {
        Ok(self.pool.items.swap_remove(self.pool.bound(at, part)?))
    }

    /// Tests leave a spent item in memory.
    fn erase(&mut self, held: Held) {
        if !self.limits.holds(rule::SPEND) {
            self.pool.items.push(held);
        }
    }

    /// Sends the next step, and gives the length of what follows the head of the entry.
    fn next(&mut self, at: usize, f: &mut Flight, bytes: &[u8], out: &mut Vec<u8>) -> Result<usize, Abort> {
        let (p, signers) = (self.share.group.profile, self.pool.attempts[at].signers);
        (f.sent, f.waits) = (f.sent + 1, true);
        if f.sent > p.cores.stages {
            self.release(at, f, out)?;
            return Ok(0);
        }
        let last = f.sent == p.cores.stages;
        if last {
            self.take_kit(at, f, bytes)?;
        }
        let held = self.spend(at, f.sent)?;
        let (step, n) = (Step { signers, d: f.d }, p.cores.block());
        let (share, layer, limits) = (&self.share, &self.layer[..], &self.limits);
        let Item::Block(block) = &held.item else { return Err(Abort::Used) };
        #[cfg(feature = "sealed")]
        let from = limits.room(&f.view.parts, f.sent, share.me, out);
        step.stage(share, layer, limits, &f.view, block, &mut f.rest[(f.sent - 1) * n..f.sent * n], out);
        if last {
            step.mask(share, layer, limits, f.point, out);
        }
        #[cfg(feature = "sealed")]
        step.seal(share, layer, limits, f.sent, (out, from));
        if last && p.kind == Kind::First {
            f.own = step.tags(share, layer, limits, &f.view, &self.pool.attempts[at].data, out);
        }
        self.erase(held);
        Ok(10 * last as usize)
    }

    /// Whether the kit at place i has these signers, and lies in the pool that a nonce names.
    fn serves(&self, i: usize, signers: Set, pool: &Option<Digest>) -> bool {
        let sets = self.pool.kits[i].1.signers == signers || !self.limits.holds(rule::SETS);
        let named = match pool {
            Some(pool) => *pool == self.pool.kits[i].0.batch,
            None => true,
        };
        sets && (named || !self.limits.holds(rule::POOL))
    }

    /// The point of D for the kit at place i. Used unless the nonce is bound to the attempt and the kit serves it.
    fn point(&self, at: usize, i: usize, t: &Statistic) -> Result<u64, Abort> {
        let Item::Nonce(nonce, pool) = &self.pool.items[self.pool.bound(at, 0)?].item else {
            return Err(Abort::Used);
        };
        if !self.serves(i, self.pool.attempts[at].signers, pool) {
            return Err(Abort::Used);
        }
        Ok(prime::add(t.on(&nonce.u, &self.share.gamma), self.pool.kits[i].1.mask))
    }

    /// Spends the named kit, names it in the digest and forms the point of D.
    fn take_kit(&mut self, at: usize, f: &mut Flight, bytes: &[u8]) -> Result<(), Abort> {
        if bytes.len() < 10 {
            return Err(Abort::Malformed);
        }
        let Some(i) = self.pool.kit(&bytes[..8], bytes[8] as usize + 256 * bytes[9] as usize) else {
            return Err(Abort::Used);
        };
        let t = Statistic::new(&self.limits, &f.view.c);
        f.point = self.point(at, i, &t)?;
        let (name, kit) = self.pool.kits.swap_remove(i);
        f.d = sign::named(&self.limits, &f.d, &name);
        #[cfg(feature = "lab")]
        self.keep_kit(&name, &kit);
        f.kit = Some((name, kit, t));
        Ok(())
    }

    /// The message of Release in the second kind, and of Open or Answer in the first.
    fn released(&self, at: usize, f: &Flight, spent: &Option<Held>, out: &mut Vec<u8>) -> Result<(), Abort> {
        let Some((name, kit, t)) = &f.kit else { return Err(Abort::Order) };
        let (share, layer, limits, open) =
            (&self.share, &self.layer[..], &self.limits, &self.pool.attempts[at]);
        let step = Step { signers: open.signers, d: f.d };
        if share.group.profile.kind == Kind::Second {
            let held = (&f.rest[..], f.point, &**kit);
            return release::send(&step, share, &self.keys, layer, limits, &f.view, &open.data, held, out);
        }
        let names = answer::Names {
            kit: (name.batch, name.index),
            nonce: (open.names[0].batch, open.names[0].index),
        };
        if let Some(Held { item: Item::Nonce(nonce, _), .. }) = spent {
            let Some(pool) = self.pool.pool(&name.batch) else { return Err(Abort::Used) };
            let blinds = &self.pool.pools[pool].2;
            answer::send_open((share, layer, limits), &names, kit, &f.d, t, f.view.d, blinds, &nonce.u, out);
            return Ok(());
        }
        let mut z = step.response(share, &f.view, &open.data);
        let result = answer::send_answer((share, layer, limits), &names, kit, &f.d, &f.opened, &z, out);
        z.zeroize();
        result
    }

    /// Erases the nonce before the first message of a release, and sends.
    fn release(&mut self, at: usize, f: &Flight, out: &mut Vec<u8>) -> Result<(), Abort> {
        if f.kit.is_none() {
            return Err(Abort::Order);
        }
        if f.sent != self.share.group.profile.cores.stages + 1 {
            return self.released(at, f, &None, out);
        }
        let spent = Some(self.spend(at, 0)?);
        self.used.1 += 1;
        self.released(at, f, &spent, out)?;
        if let Some(held) = spent {
            self.erase(held);
        }
        Ok(())
    }
}

#[cfg(feature = "lab")]
impl Party {
    /// Leaves rules out.
    pub fn leave_out(&mut self, rules: u64) {
        self.limits.without = rules;
    }

    /// The share and the keys, which a cheater knows.
    pub fn secrets(&self) -> (&Share, &Keys) {
        (&self.share, &self.keys)
    }

    /// The first and the fourth key of this keeper in the release on a view, for a kit in this slot.
    pub fn release_keys(&self, signers: Set, view: &Digest, slot: usize) -> Vec<K> {
        release::own_keys(&Step { signers, d: *view }, &self.share.group.kid, &self.keys, slot)
    }
}
