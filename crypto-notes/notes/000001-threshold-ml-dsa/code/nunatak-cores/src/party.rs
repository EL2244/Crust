//! A holder: it prepares batches, keeps items and signs.
use crate::Abort;
use crate::batch::Batch;
use crate::items::Made;
use crate::items::Order;
use crate::key::Group;
use crate::key::Share;
use crate::pool::Flight;
use crate::pool::Pool;
use crate::profile::Roles;
use crate::rule;
use crate::sign;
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
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroizing;

mod release;
pub use release::CTilde;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// Bytes of the head of an entry: its kind, eight bytes of the batch's last digest and the number of the attempt.
pub const ENTRY: usize = 10;
/// The kind of entry that starts an attempt.
pub const START: u8 = 0;
/// The kind that brings a reply.
pub const REPLY: u8 = 1;
/// The kind that asks for the next step.
pub const NEXT: u8 = 2;
/// The kind that closes an attempt.
pub const CLOSE: u8 = 3;
/// The kind that brings the MACs of the approvers.
pub const APPROVED: u8 = 4;
/// The most entries of one message.
pub const MOST_ENTRIES: usize = 256;
/// The most items that one call for salts lists.
pub const MOST_DROPPED: usize = 4096;
/// The most items and attempts that a party holds, all together.
pub const MOST_HELD: usize = 8192;

/// Whether this many held items and attempts leave room for a batch, which adds at most 2 + stages for each attempt.
pub(crate) fn has_room(held: usize, attempts: usize, stages: usize) -> bool {
    held.saturating_add(attempts * (2 + stages)) <= MOST_HELD
}

/// The caller's approval of a message under one key. It stands as long as the caller hands it to sign, and
/// the answers of approve outlast it.
pub struct Approval {
    kid: Digest,
    tr: [u8; 64],
    message: Digest,
    mu: [u8; 64],
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let mu = mldsa::hash::mu(&group.tr, ctx, message)?;
        let message = hash::digest("nunatak-cores/message", &[&[0, ctx.len() as u8], ctx, message]);
        Some(Approval { kid: group.kid, tr: group.tr, message, mu })
    }
}

struct Work {
    batch: Option<Batch>,
    order: Order,
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    share: Share,
    keys: Keys,
    layer: Zeroizing<Vec<Key>>,
    limits: Limits,
    salt: Option<Salt>,
    /// The last salt that it gave.
    last: Option<Digest>,
    work: Option<Work>,
    pool: Pool,
    joined: u64,
    /// The sets of signers that batches of a sealed key may name.
    #[cfg(feature = "sealed")]
    admitted: Vec<Set>,
}

impl Party {
    /// Order unless the share has admitted these keys. It holds no item.
    pub fn new(share: Share, keys: Keys) -> Result<Party, Abort> {
        ct::wiped!(STACK, {
            if !share.group.profile.valid() || !share.fits(&keys) {
                return Err(Abort::Order);
            }
            let (limits, layer) =
                (Limits::new(&share.group), Zeroizing::new(sign::layer(&keys, &share.group.encode())));
            Ok(Party {
                share,
                keys,
                layer,
                limits,
                salt: None,
                last: None,
                work: None,
                pool: Pool::default(),
                joined: 0,
                #[cfg(feature = "sealed")]
                admitted: Vec::new(),
            })
        })
    }

    /// Puts the sets of signers that batches of a sealed key may name from now on. Held items stay.
    #[cfg(feature = "sealed")]
    pub fn admit_sets(&mut self, sets: &[Set]) {
        self.admitted = sets.to_vec();
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        &self.share.group
    }

    /// The items and the open attempts that it holds.
    pub fn held(&self) -> (usize, usize) {
        (self.pool.items.len(), self.pool.attempts.len())
    }

    /// The attempts of all batches that it has joined since new, whatever their end.
    pub fn joined(&self) -> u64 {
        self.joined
    }

    /// Bytes that its items and attempts take when packed, without what a flight keeps.
    /// They are never written out.
    pub fn held_bytes(&self) -> usize {
        let p = &self.share.group.profile;
        self.pool.bytes(if p.form == crate::profile::Form::Exact { 23 } else { p.middle + 4 })
    }

    /// Whether this is the last salt that it gave.
    fn gave(&self, salt: &Digest) -> bool {
        match &self.last {
            Some(last) => *last == *salt,
            None => false,
        }
    }

    /// Drops the listed items, draws a salt from fresh bytes and gives it. Order while a batch is in work, and on plain
    /// keys Used if the bytes are those of the last salt.
    pub fn salt(&mut self, fresh: &[u8; 64], dropped: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.work.is_some() {
            return Err(Abort::Order);
        }
        if !dropped.len().is_multiple_of(10) || dropped.len() > 10 * MOST_DROPPED {
            return Err(Abort::Malformed);
        }
        for i in 0..dropped.len() / 10 {
            let (prefix, index) = (&dropped[10 * i..10 * i + 8], &dropped[10 * i + 8..]);
            let mut at = 0;
            while at < self.pool.items.len() {
                let name = &self.pool.items[at].name;
                if name.batch[..8] == *prefix && name.index == index[0] as usize + 256 * index[1] as usize {
                    self.pool.drop_item(at);
                } else {
                    at += 1;
                }
            }
        }
        let salt = Salt::draw(&self.keys, &self.share.group.kid, fresh);
        if !self.keys.sealed() & self.gave(&salt.bytes()) {
            return Err(Abort::Used);
        }
        #[cfg(feature = "sealed")]
        let salt = if self.keys.sealed() {
            Salt::sealed(&mut self.keys, &self.share.group.kid, &self.share.setup, fresh)?
        } else {
            salt
        };
        let out = salt.bytes();
        (self.salt, self.last) = (Some(salt), Some(out));
        Ok(out.to_vec())
    }

    /// All tests on a request. A refusal changes nothing.
    fn admit(&self, bytes: &[u8]) -> Result<(Request, Order, Vec<usize>), Abort> {
        let Some(salt) = &self.salt else { return Err(Abort::Order) };
        if self.work.is_some() {
            return Err(Abort::Order);
        }
        let request = Request::decode(bytes)?;
        request.admits(&self.keys, salt)?;
        let order = Order::decode(&self.share.group.profile, &request.body)?;
        let roles = Roles::new(&self.share.group.profile, order.signers, request.preparers);
        if roles.is_none() || request.outsiders != 0 {
            return Err(Abort::Order);
        }
        #[cfg(feature = "sealed")]
        if self.keys.sealed() && !self.admitted.contains(&order.signers) {
            return Err(Abort::Order);
        }
        let held = self.pool.items.len().saturating_add(self.pool.attempts.len());
        if !has_room(held, order.attempts.len(), self.share.group.profile.stages) {
            return Err(Abort::Order);
        }
        let places = self.pool.admits(&self.limits, &order, request.preparers)?;
        Ok((request, order, places))
    }

    /// Joins the batch of a request: it forgets the salt, closes the attempts whose items are carried, locks these
    /// items and gives the message of Join. Order if the batch could take it past MOST_HELD items and attempts.
    pub fn join(&mut self, fresh: &[u8; 48], request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (request, order, places) = self.admit(request)?;
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            let items = &self.pool.items;
            let (batch, out) =
                Batch::start(&self.share, &self.keys, salt, &request, &order, items, &places, fresh)?;
            self.pool.lock(&self.limits, &places);
            self.joined += order.attempts.len() as u64;
            self.work = Some(Work { batch: Some(batch), order });
            Ok(out)
        })
    }

    /// Takes a reply of the batch in work, and gives the next message. A refusal fails the batch.
    pub fn step(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = match &mut self.work {
                Some(Work { batch: Some(batch), .. }) => batch.step(&self.share, &self.keys, reply),
                _ => return Err(Abort::Order),
            };
            if out.is_err() {
                self.abandon();
            }
            out
        })
    }

    /// Whether the next reply goes to verdict.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.work {
            Some(Work { batch: Some(batch), .. }) => batch.waits_for_verdict(),
            _ => false,
        }
    }

    /// Takes the reply to Verdict. A pass under a name that memory and request lack holds the new items. Else it fails.
    pub fn verdict(&mut self, reply: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Some(Work { batch: Some(batch), order }) = self.work.take() else { return Err(Abort::Order) };
            self.end(&order, batch.finish(&self.share, reply))
        })
    }

    /// The pass, or the failure. Used if memory or the request names a batch with this last digest.
    fn end(&mut self, order: &Order, made: Result<Made, Abort>) -> Result<(), Abort> {
        match made {
            Ok(made) => {
                if self.pool.knows(&made.digest) || order.batches().contains(&made.digest) {
                    self.pool.fail(&self.limits);
                    return Err(Abort::Used);
                }
                self.pool.pass(&self.limits, order, made);
                Ok(())
            }
            Err(why) => {
                self.pool.fail(&self.limits);
                Err(why)
            }
        }
    }

    /// Fails the batch in work, as after a timeout.
    pub fn abandon(&mut self) {
        self.work = None;
        self.pool.fail(&self.limits);
    }

    /// Closes all attempts that have left ready and forgets the approvers' MACs, as when the caller takes an approval
    /// back. What it has sent as an approver stands.
    pub fn withdraw(&mut self) {
        for i in 0..self.pool.attempts.len() {
            self.pool.attempts[i].approved = None;
        }
        self.pool.close_flights();
    }

    /// Fails the batch in work and drops all items and attempts.
    pub fn discard(&mut self) {
        self.work = None;
        self.pool.clear();
    }

    /// As an approver, it gives one MAC for each signer, from the last digest of a batch and the set of its signers.
    pub fn approve(&self, approval: &Approval, asked: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (group, me, mut batch) = (&self.share.group, self.share.me, [0; 64]);
            if asked.len() != 68 {
                return Err(Abort::Malformed);
            }
            batch.copy_from_slice(&asked[..64]);
            let set = Set::from_le_bytes([asked[64], asked[65], asked[66], asked[67]]);
            let fits = set.count_ones() as usize == group.profile.t() && set >> group.profile.n == 0;
            let fits = fits && group.profile.approvers > 0;
            if approval.kid != group.kid || approval.tr != group.tr || !fits || (set >> me) & 1 == 1 {
                return Err(Abort::Order);
            }
            let (signers, mut out) = (members(set), Vec::new());
            let names = [group.kid, self.keys.name, batch, approval.message];
            for i in 0..signers.len() {
                let j = signers[i];
                out.extend_from_slice(&ct::open(sign::approval(&self.layer[j], &names, me, j)));
            }
            Ok(out)
        })
    }

    /// Tests the MACs of all approvers of an attempt's batch, and gives their length.
    fn approvals(&mut self, approval: &Approval, at: usize, macs: &[u8]) -> Result<usize, Abort> {
        let (open, me) = (&self.pool.attempts[at], self.share.me);
        let (from, mut good) = (members(open.approvers), true);
        if from.is_empty() || macs.len() < 32 * from.len() {
            return Err(Abort::Malformed);
        }
        // A second guard. Orders in which a signer approves are refused before.
        if open.approvers & open.signers != 0 {
            return Err(Abort::Order);
        }
        let names = [self.share.group.kid, self.keys.name, open.batch, approval.message];
        for i in 0..from.len() {
            let want = sign::approval(&self.layer[from[i]], &names, from[i], me);
            good &= hash::same(&want, &macs[32 * i..32 * (i + 1)]);
        }
        if !good {
            return Err(Abort::Test);
        }
        let batch = open.batch;
        for i in 0..self.pool.attempts.len() {
            if self.pool.attempts[i].batch == batch && self.pool.attempts[i].flight.is_none() {
                self.pool.attempts[i].approved = Some(approval.message);
            }
        }
        Ok(32 * from.len())
    }

    /// Takes a list of entries under the caller's approval, and gives what they make this signer send. At a refusal it
    /// sends nothing and closes all attempts that have left ready.
    pub fn sign(&mut self, approval: &Approval, entries: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (mut out, mut at, mut count, mut state) = (Vec::new(), 0, 0, Ok(()));
            if approval.kid != self.share.group.kid || approval.tr != self.share.group.tr {
                state = Err(Abort::Order);
            }
            while state.is_ok() && at < entries.len() {
                match self.entry(approval, &entries[at..], &mut out) {
                    Ok(read) => at += read,
                    Err(why) => state = Err(why),
                }
                count += 1;
                if state.is_ok() && count == MOST_ENTRIES && at < entries.len() {
                    state = Err(Abort::Malformed);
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
        if bytes.len() < ENTRY || bytes[0] > CLOSE + (self.share.group.profile.approvers > 0) as u8 {
            return Err(Abort::Malformed);
        }
        let Some(at) = self.pool.attempt(&bytes[1..9], bytes[9] as usize) else {
            return if bytes[0] == CLOSE { Ok(ENTRY) } else { Err(Abort::Order) };
        };
        if bytes[0] == CLOSE {
            self.pool.close(at);
            return Ok(ENTRY);
        }
        if bytes[0] == APPROVED {
            return Ok(ENTRY + self.approvals(approval, at, &bytes[ENTRY..])?);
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
        self.next(at, out)?;
        Ok(ENTRY)
    }

    fn start(&mut self, approval: &Approval, at: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let open = &self.pool.attempts[at];
        if open.flight.is_some() && self.limits.holds(rule::ONCE) {
            return Err(Abort::Order);
        }
        if !open.allows(&approval.message) && self.limits.holds(rule::APPROVALS) {
            return Err(Abort::Order);
        }
        let d = sign::first(&self.limits, &open.batch, open.k, &approval.message);
        let view = View::new(&self.limits, &open.data.difference, &approval.mu);
        let step = sign::Step { signers: open.signers, d, number: 0 };
        step.top(&self.share, &self.layer, &self.limits, &open.data, out);
        let (message, own, u) = (approval.message, (F::ZERO, K::ZERO), Vec::new());
        self.pool.attempts[at].flight =
            Some(Box::new(Flight { message, view, d, sent: 0, waits: true, own, u }));
        Ok(())
    }

    /// Takes the reply to the last step, and gives its length.
    fn reply(&mut self, at: usize, bytes: &[u8]) -> Result<usize, Abort> {
        let Some(f) = &mut self.pool.attempts[at].flight else { return Err(Abort::Order) };
        let (common, last) = (self.limits.reply_bytes(f.sent), f.sent > self.share.group.profile.stages);
        let len = if last { common + 64 } else { common };
        if bytes.len() < len {
            return Err(Abort::Malformed);
        }
        f.waits = false;
        let passes = f.view.take(&self.limits, f.sent, &bytes[..common])?;
        f.d = sign::next(&self.limits, &f.d, &bytes[..common]);
        if last && self.limits.holds(rule::TAGS) {
            let sums = (wire::take_f(&bytes[common..common + 32])?, K::decode(&bytes[common + 32..]));
            if !sign::check(&self.share, &self.limits, &f.view, &f.own, &sums) {
                self.pool.clear();
                return Err(Abort::Test);
            }
        }
        if !passes {
            self.pool.close(at);
        }
        Ok(len)
    }

    fn next(&mut self, at: usize, out: &mut Vec<u8>) -> Result<(), Abort> {
        let stages = self.share.group.profile.stages;
        let Some(mut f) = self.pool.attempts[at].flight.take() else { return Err(Abort::Order) };
        let (number, signers) = (f.sent + 1, self.pool.attempts[at].signers);
        let step = sign::Step { signers, d: f.d, number };
        if number > stages + 1 {
            step.release(&self.share, &self.layer, &self.limits, &self.pool.attempts[at].data, &f.u, out);
            self.pool.close(at);
            return Ok(());
        }
        let held = match self.pool.spend(at, number % (stages + 1)) {
            Ok(held) => held,
            Err(why) => {
                self.pool.close(at);
                return Err(why);
            }
        };
        if number <= stages {
            step.block(&self.share, &self.layer, &self.limits, &f.view, &held.item, out);
        } else {
            let data = &self.pool.attempts[at].data;
            f.own = step.nonce(&self.share, &self.layer, &self.limits, &f.view, data, &held.item, out);
            f.u = held.item.own.clone();
        }
        if !self.limits.holds(rule::SPEND) {
            self.pool.items.push(held);
        }
        (f.sent, f.waits) = (number, true);
        self.pool.attempts[at].flight = Some(f);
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

    /// Joins a batch that a trusted party runs: all tests and locks of join, and the name of the batch.
    pub fn join_ideal(&mut self, request: &[u8]) -> Result<Digest, Abort> {
        let (request, order, places) = self.admit(request)?;
        let items: Vec<_> = places.iter().map(|&i| &self.pool.items[i]).collect();
        let rid_of = |b: &Digest| items.iter().find(|h| h.name.batch == *b).map(|h| h.item.rid);
        let rids: Vec<_> = order.batches().iter().filter_map(rid_of).collect();
        let g: Vec<_> = items.iter().filter(|h| h.item.part == 0).map(|h| h.item.g.clone()).collect();
        let rid = request.name(&crate::items::held(&rids, &g));
        self.salt = None;
        self.pool.lock(&self.limits, &places);
        self.joined += order.attempts.len() as u64;
        self.work = Some(Work { batch: None, order });
        Ok(rid)
    }

    /// A held item.
    pub fn item(&self, name: &crate::items::Name) -> Option<&crate::items::Item> {
        self.pool.find(name).map(|i| &self.pool.items[i].item)
    }

    /// The data of an open attempt.
    pub fn attempt(&self, batch: &Digest, k: usize) -> Option<&crate::items::Attempt> {
        self.pool.attempt(batch, k).map(|i| &self.pool.attempts[i].data)
    }

    /// Ends such a batch with a pass.
    pub fn pass_ideal(&mut self, made: Made) -> Result<(), Abort> {
        let Some(work) = self.work.take() else { return Err(Abort::Order) };
        self.end(&work.order, Ok(made))
    }
}
