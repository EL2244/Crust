//! A holder: it prepares batches, keeps items and signs.
use crate::Abort;
use crate::batch::Batch;
use crate::give;
use crate::give::At;
use crate::items::Made;
use crate::items::Name;
use crate::items::New;
use crate::items::Order;
use crate::items::Origin;
use crate::key::Group;
use crate::key::Share;
use crate::pool;
use crate::pool::Pool;
use crate::pool::State;
use crate::rule;
use crate::rule::Limits;
use crate::sign;
use crate::sign::Facts;
use crate::sign::Flow;
use crate::sign::Head;
use crate::sign::Script;
use crate::sign::Stage;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::name;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::members;
use seed_engine::run::Run;
use zeroize::Zeroize;
use zeroize::Zeroizing;

mod release;
pub use release::CTilde;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// The kind of message that starts a run.
pub const START: u8 = 0;
/// The kind that brings a reply.
pub const REPLY: u8 = 1;
/// The kind that closes the run in work.
pub const CLOSE: u8 = 2;
/// Bytes of a start before its names.
pub const HEAD: usize = 140;
/// The most names that one call for salts lists.
pub const MOST_DROPPED: usize = 4096;
/// A party that holds this many parts, gates and attempts joins no batch.
pub const MOST_HELD: usize = 4096;

/// The caller's approval of a message under one key. It stands as long as the caller hands it to sign.
pub struct Approval {
    kid: Digest,
    tr: [u8; 64],
    mu: [u8; 64],
    message: Digest,
}

/// mu and the digest of the formatted message. None for a context above 255 bytes.
pub fn digests(group: &Group, ctx: &[u8], message: &[u8]) -> Option<([u8; 64], Digest)> {
    let mu = mldsa::hash::mu(&group.tr, ctx, message)?;
    Some((mu, hash::digest("yedoma/message", &[&[0, ctx.len() as u8], ctx, message])))
}

impl Approval {
    /// None for a context above 255 bytes.
    pub fn new(group: &Group, ctx: &[u8], message: &[u8]) -> Option<Approval> {
        let (mu, message) = digests(group, ctx, message)?;
        Some(Approval { kid: group.kid, tr: group.tr, mu, message })
    }
}

/// The kind of a message. Malformed if there is none, and on a Close with more bytes.
fn kind(message: &[u8]) -> Result<u8, Abort> {
    if message.is_empty() {
        return Err(Abort::Malformed);
    }
    let first = message[0];
    if (first > CLOSE) | ((first == CLOSE) & (message.len() > 1)) { Err(Abort::Malformed) } else { Ok(first) }
}

/// Whether a list holds a number.
fn holds(list: &[usize], x: usize) -> bool {
    let mut out = false;
    for i in 0..list.len() {
        out |= list[i] == x;
    }
    out
}

/// Whether two requests have the same sets and message.
fn alike(a: &sign::Request, b: &sign::Request) -> bool {
    (a.online == b.online) & (a.approvers == b.approvers) & (a.mu == b.mu) & (a.message == b.message)
}

/// Adds a MAC to the 32 bytes from at on.
fn add_mac(out: &mut [u8], at: usize, mac: &[u8; 32]) {
    for b in 0..32 {
        out[at + b] ^= mac[b];
    }
}

/// Whether items have the same preparers, which hold the online set, and name no other one.
fn together(origins: &[Origin], online: Set) -> bool {
    let mut good = true;
    for i in 0..origins.len() {
        let o = &origins[i];
        good &= (o.preparers == origins[0].preparers) & (online & !o.preparers == 0);
        good &= (o.online == 0) | (o.online == online);
    }
    good
}

struct Work {
    batch: Option<Batch>,
    order: Order,
}

/// A run in work.
struct Flight {
    request: sign::Request,
    name: Digest,
    script: Script,
    run: Run,
    /// Whether it waits for the sum of the MACs of approval.
    asks: bool,
}

/// A holder's state. It must never be copied or restored.
pub struct Party {
    share: Share,
    keys: Keys,
    limits: Limits,
    salt: Option<Salt>,
    /// The last salt that it gave.
    last: Option<Digest>,
    work: Option<Work>,
    pool: Pool,
    flight: Option<Box<Flight>>,
    /// The name and the request of the run whose round of approval this party has passed.
    approved: Option<(Digest, sign::Request)>,
    joined: [u64; 2],
    /// The sets of guards that the caller admits.
    #[cfg(feature = "sealed")]
    guards: Vec<seed_engine::Set>,
}

impl Party {
    /// Order unless the share has admitted these keys. It holds no item.
    pub fn new(share: Share, keys: Keys) -> Result<Party, Abort> {
        if !share.group.profile.valid() || !share.fits(&keys) {
            return Err(Abort::Order);
        }
        let (limits, pool) = (Limits::ALL, Pool::default());
        Ok(Party {
            share,
            keys,
            limits,
            salt: None,
            last: None,
            work: None,
            pool,
            flight: None,
            approved: None,
            joined: [0; 2],
            #[cfg(feature = "sealed")]
            guards: Vec::new(),
        })
    }

    /// The public part of the key.
    pub fn group(&self) -> &Group {
        &self.share.group
    }

    /// The parts, gates and open attempts that it holds.
    pub fn held(&self) -> [usize; 3] {
        [self.pool.parts.len(), self.pool.gates.len(), self.pool.attempts.len()]
    }

    /// The batches that it has joined since it was made, and their attempts. Its caller bounds both.
    pub fn joined(&self) -> [u64; 2] {
        self.joined
    }

    /// Bytes that its items take when packed. They are never written out.
    pub fn held_bytes(&self) -> usize {
        self.pool.bytes()
    }

    fn close(&mut self) {
        self.flight = None;
        self.pool.close_run();
    }

    /// Closes the run in work if it has lost an attempt or an item.
    fn mend(&mut self) {
        if self.pool.broken {
            self.close();
        }
    }

    fn drop_listed(&mut self, dropped: &[u8]) {
        for i in 0..dropped.len() / 10 {
            self.pool.drop_named(&dropped[10 * i..10 * i + 10]);
        }
    }

    /// Whether this is the last salt that it gave.
    fn gave(&self, salt: &Digest) -> bool {
        match &self.last {
            Some(last) => *last == *salt,
            None => false,
        }
    }

    /// Drops the listed items and attempts, draws a salt from fresh bytes and gives it. Order while a batch is in work,
    /// and on plain keys Used if the bytes are those of the last salt.
    pub fn salt(&mut self, fresh: &[u8; 64], dropped: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.work.is_some() {
            return Err(Abort::Order);
        }
        if !dropped.len().is_multiple_of(10) || dropped.len() > 10 * MOST_DROPPED {
            return Err(Abort::Malformed);
        }
        self.drop_listed(dropped);
        self.mend();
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

    /// What all know of the parts at these places.
    fn news(&self, places: &[usize]) -> Vec<New> {
        let mut out = Vec::with_capacity(places.len());
        for i in 0..places.len() {
            out.push(self.pool.parts[places[i]].item.new);
        }
        out
    }

    /// Whether it holds too much to join a batch.
    fn full(&self) -> bool {
        let items = self.pool.parts.len().saturating_add(self.pool.gates.len());
        items.saturating_add(self.pool.attempts.len()) >= MOST_HELD
    }

    /// All tests on a request. A refusal changes nothing.
    fn admit(&self, bytes: &[u8]) -> Result<(Request, Order, Vec<usize>), Abort> {
        let Some(salt) = &self.salt else { return Err(Abort::Order) };
        if self.work.is_some() || self.full() {
            return Err(Abort::Order);
        }
        let (request, profile) = (Request::decode(bytes)?, &self.share.group.profile);
        request.admits(&self.keys, salt)?;
        if request.outsiders != 0 {
            return Err(Abort::Order);
        }
        let order = Order::decode(profile, request.preparers, &request.body)?;
        #[cfg(feature = "sealed")]
        if !self.guarded(order.online, request.preparers) {
            return Err(Abort::Order);
        }
        let places = self.pool.admits(&self.limits, &order, request.preparers)?;
        order.fits(profile, &self.news(&places))?;
        Ok((request, order, places))
    }

    /// Puts the sets of guards that batches of a sealed key may have from now on, beside all holders: online sets if
    /// batches name them, and else sets of preparers. Held items stay.
    #[cfg(feature = "sealed")]
    pub fn admit_guards(&mut self, sets: &[seed_engine::Set]) {
        self.guards = sets.to_vec();
    }

    #[cfg(feature = "sealed")]
    fn guarded(&self, online: seed_engine::Set, preparers: seed_engine::Set) -> bool {
        let guards = if online == 0 { preparers } else { online };
        let p = &self.share.group.profile;
        !p.sealed() || guards.count_ones() as usize == p.n || self.guards.contains(&guards)
    }

    /// Joins the batch of a request: it forgets the salt, closes the attempts whose parts are carried, locks these
    /// parts and gives the message of Join. Order while it holds MOST_HELD items and attempts.
    pub fn join(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (request, order, places) = self.admit(request)?;
            let Some(salt) = self.salt.take() else { return Err(Abort::Order) };
            let (group, parts) = (&self.share.group, &self.pool.parts);
            let (batch, out) = Batch::start(group, &self.keys, salt, &request, &order, parts, &places)?;
            self.enter(Some(batch), order, &places);
            Ok(out)
        })
    }

    /// Locks the carried parts and counts the batch, which is now in work.
    fn enter(&mut self, batch: Option<Batch>, order: Order, places: &[usize]) {
        self.pool.lock(&self.limits, places);
        self.mend();
        self.joined = [self.joined[0] + 1, self.joined[1] + order.attempts.len() as u64];
        self.work = Some(Work { batch, order });
    }

    /// Takes a reply of the batch in work, and gives the next message. A refusal fails the batch.
    pub fn step(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = match &mut self.work {
                Some(Work { batch: Some(batch), .. }) => batch.step(&self.share.group, &self.keys, reply),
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

    /// Takes the reply to Verdict. At a pass it holds the new items and attempts, and else the batch fails.
    pub fn verdict(&mut self, reply: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Some(Work { batch: Some(batch), order }) = self.work.take() else { return Err(Abort::Order) };
            self.end(&order, batch.finish(reply))
        })
    }

    /// The pass, or the failure. Used if the names of this batch are taken.
    fn end(&mut self, order: &Order, made: Result<Made, Abort>) -> Result<(), Abort> {
        match made {
            Ok(made) if self.pool.knows(&made.digest) => {
                self.pool.fail(&self.limits);
                Err(Abort::Used)
            }
            Ok(made) => {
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

    /// Closes the run in work and forgets a passed approval, as after a timeout or when the caller takes its approval
    /// back.
    pub fn withdraw(&mut self) {
        self.approved = None;
        self.close();
    }

    /// Fails the batch in work, closes the run in work and drops all items and attempts.
    pub fn discard(&mut self) {
        (self.work, self.flight, self.approved, self.pool) = (None, None, None, Pool::default());
    }

    /// Takes a message of signing, and gives the answer. An approver's caller hands in its approval each time, and a
    /// helper's may hand in none. Errors and Release close the run. A mark or failed count drops its attempt.
    pub fn sign(&mut self, approval: Option<&Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = self.answer(approval, message);
            if out.is_err() {
                self.close();
            }
            out
        })
    }

    fn answer(&mut self, approval: Option<&Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let kind = kind(message)?;
        if kind == REPLY {
            return self.reply(approval, message);
        }
        self.close();
        if kind == CLOSE { Ok(Vec::new()) } else { self.start(approval, message) }
    }

    fn reply(&mut self, approval: Option<&Approval>, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let Some(mut f) = self.flight.take() else { return Err(Abort::Order) };
        self.approves(approval, &f.request)?;
        if f.asks {
            self.summed(&f, message)?;
            (f.asks, self.approved) = (false, Some((f.name, f.request.clone())));
        } else {
            self.advance(&mut f, &message[1..])?;
        }
        self.send(f)
    }

    /// Takes the reply to a round, and the longer plan if there is one. Test if the run closes.
    fn advance(&self, f: &mut Flight, reply: &[u8]) -> Result<(), Abort> {
        f.run.take(&self.keys, reply)?;
        match f.script.next(&self.share.group, &f.run)? {
            Flow::Send(None) => Ok(()),
            Flow::Send(Some(plan)) => f.run.grow(&self.keys, *plan),
            _ => Err(Abort::Test),
        }
    }

    /// The test on the sum of the MACs of approval.
    fn summed(&self, f: &Flight, message: &[u8]) -> Result<(), Abort> {
        if message.len() != 33 {
            return Err(Abort::Malformed);
        }
        let sum = Zeroizing::new(self.macs(f, false));
        if !hash::same(&message[1..], &sum) && self.limits.holds(rule::MACS) {
            Err(Abort::Test)
        } else {
            Ok(())
        }
    }

    /// Order if this party is an approver and its caller does not approve this message.
    fn approves(&self, approval: Option<&Approval>, request: &sign::Request) -> Result<(), Abort> {
        let group = &self.share.group;
        let good = match approval {
            Some(a) => {
                a.kid == group.kid && a.tr == group.tr && a.mu == request.mu && a.message == request.message
            }
            None => false,
        };
        let helper = (request.approvers >> self.share.me) & 1 == 0;
        if good || helper || !self.limits.holds(rule::APPROVES) { Ok(()) } else { Err(Abort::Order) }
    }

    /// The MACs of approval toward all others, or the sum of those toward this party.
    fn macs(&self, f: &Flight, send: bool) -> Vec<u8> {
        let (me, mut mac) = (self.share.me, [0u8; 32]);
        let set = if send { f.request.online } else { f.request.approvers };
        let others = members(set & !(1 << me));
        let mut out = vec![0; if send { 32 * others.len() } else { 32 }];
        for i in 0..others.len() {
            let ends = if send { [me as u8, others[i] as u8] } else { [others[i] as u8, me as u8] };
            self.keys.pair(others[i], "yedoma/approve", &[&f.name, &ends], &mut mac);
            add_mac(&mut out, 32 * i * send as usize, &mac);
        }
        mac.zeroize();
        out
    }

    /// Order unless the sets fit the profile and the online set holds the approvers and this party.
    fn sets(&self, online: Set, approvers: Set) -> Result<(), Abort> {
        let p = &self.share.group.profile;
        let good = online.count_ones() as usize == p.t
            && approvers.count_ones() as usize == p.approvers
            && (approvers & !online == 0 || !self.limits.holds(rule::INSIDE))
            && (online >> self.share.me) & 1 == 1;
        if good { Ok(()) } else { Err(Abort::Order) }
    }

    /// The name of the kept approval, if the request names one. Order unless it is one for this request.
    fn kept(&self, r: &sign::Request, named: bool) -> Result<Option<Digest>, Abort> {
        match &self.approved {
            _ if !named => Ok(None),
            Some(old) if alike(&old.1, r) | !self.limits.holds(rule::KEPT_APPROVAL) => Ok(Some(old.0)),
            _ => Err(Abort::Order),
        }
    }

    /// The place of the attempt or gate that ten bytes name. Used if none fits, and Malformed if it is listed.
    fn named(&self, short: &[u8], gate: bool, listed: &[usize]) -> Result<usize, Abort> {
        let found = if gate { self.pool.first_gate(short) } else { self.pool.first_attempt(short) };
        let Some(k) = found else { return Err(Abort::Used) };
        if holds(listed, k) && self.limits.holds(rule::TWICE) { Err(Abort::Malformed) } else { Ok(k) }
    }

    /// The places for count names from byte at on. The first name that fails gives the refusal.
    fn all_named(&self, b: &[u8], at: usize, count: usize, gate: bool) -> Result<Vec<usize>, Abort> {
        let (mut out, mut fault) = (Vec::with_capacity(count), None);
        for i in 0..count {
            if fault.is_none() {
                match self.named(&b[at + 10 * i..at + 10 * (i + 1)], gate, &out) {
                    Ok(k) => out.push(k),
                    Err(why) => fault = Some(why),
                }
            }
        }
        match fault {
            Some(why) => Err(why),
            None => Ok(out),
        }
    }

    /// Appends the names and origins of the attempts at these places.
    fn note_attempts(&self, places: &[usize], names: &mut Vec<Name>, origins: &mut Vec<Origin>) {
        for i in 0..places.len() {
            names.push(self.pool.attempts[places[i]].name);
            origins.push(self.pool.attempts[places[i]].low.origin);
        }
    }

    /// The same for gates.
    fn note_gates(&self, places: &[usize], names: &mut Vec<Name>, origins: &mut Vec<Origin>) {
        for i in 0..places.len() {
            names.push(self.pool.gates[places[i]].name);
            origins.push(self.pool.gates[places[i]].item.origin);
        }
    }

    /// The request of a start, after all tests on it but the one in approves, with the places of its attempts and gates.
    fn request(&self, b: &[u8]) -> Result<(sign::Request, Vec<usize>, Vec<usize>), Abort> {
        let Head { request: mut r, kept, counts: (count, gates) } = Head::of(b)?;
        self.sets(r.online, r.approvers)?;
        r.approved = self.kept(&r, kept)?;
        let places = self.all_named(b, HEAD, count, false)?;
        let (locks, mut origins) = (self.all_named(b, HEAD + 10 * count, gates, true)?, Vec::new());
        self.note_attempts(&places, &mut r.attempts, &mut origins);
        self.note_gates(&locks, &mut r.gates, &mut origins);
        let good = together(&origins, r.online);
        if good | !self.limits.holds(rule::SETS) { Ok((r, places, locks)) } else { Err(Abort::Used) }
    }

    fn facts(&self, at: usize) -> Result<Facts, Abort> {
        let a = &self.pool.attempts[at];
        let Some(k) = pool::find(&self.pool.parts, &a.kept) else { return Err(Abort::Used) };
        let (kept, rid) = (&self.pool.parts[k].item, a.low.origin.rid);
        let index = [a.low.origin.index, kept.origin.index, a.fresh.origin.index];
        let bits = [a.low.near.slot, kept.near.slot, a.fresh.near.slot];
        Ok(Facts { rid, index, bits, long: [kept.new.slot, a.fresh.new.slot] })
    }

    /// What all know of the attempts at these places. Used if one lacks its K.
    fn all_facts(&self, places: &[usize]) -> Result<Vec<Facts>, Abort> {
        let (mut out, mut good) = (Vec::with_capacity(places.len()), true);
        for i in 0..places.len() {
            match self.facts(places[i]) {
                Ok(facts) => out.push(facts),
                Err(_) => good = false,
            }
        }
        if good { Ok(out) } else { Err(Abort::Used) }
    }

    /// The names of the streams of these attempts.
    fn streams(&self, facts: &[Facts]) -> Vec<Digest> {
        let mut out = Vec::with_capacity(facts.len());
        for i in 0..facts.len() {
            let index = if self.limits.holds(rule::LABELS) { facts[i].index[0] } else { 0 };
            out.push(name::item(&facts[i].rid, index as u16));
        }
        out
    }

    /// Takes attempts out of ready and locks gates.
    fn claim(&mut self, places: &[usize], locks: &[usize]) {
        for i in 0..places.len() {
            self.pool.attempts[places[i]].started = true;
        }
        for i in 0..locks.len() {
            self.pool.gates[locks[i]].state = State::Locked;
        }
    }

    /// The run on a request that has passed its tests.
    fn open(&self, request: sign::Request, places: &[usize]) -> Result<Box<Flight>, Abort> {
        let facts = self.all_facts(places)?;
        let (names, group) = (self.streams(&facts), &self.share.group);
        let name = request.name(&group.kid, &self.keys.name);
        let asks = group.profile.approval & request.approved.is_none();
        let (script, plan) = Script::new(group, &self.keys.terms, &request, &facts, self.limits)?;
        #[cfg(feature = "lab")]
        let run = Run::open_without(&self.keys, &name, &names, plan, self.limits.engine)?;
        #[cfg(not(feature = "lab"))]
        let run = Run::open(&self.keys, &name, &names, plan)?;
        Ok(Box::new(Flight { request, name, script, run, asks }))
    }

    /// The answer in the round of approval.
    fn ask(&mut self, f: Box<Flight>) -> Vec<u8> {
        let approver = (f.request.approvers >> self.share.me) & 1 == 1;
        let out = if approver { self.macs(&f, true) } else { Vec::new() };
        ct::open_slice(&out);
        self.flight = Some(f);
        out
    }

    /// With no run in work, all held attempts are ready and all held gates are free.
    fn start(&mut self, approval: Option<&Approval>, bytes: &[u8]) -> Result<Vec<u8>, Abort> {
        let (request, places, locks) = self.request(bytes)?;
        self.approves(approval, &request)?;
        let f = self.open(request, &places)?;
        self.claim(&places, &locks);
        if f.asks { Ok(self.ask(f)) } else { self.send(f) }
    }

    /// The places of an attempt and of its K.
    fn place(&self, name: &Name) -> Option<At> {
        let at = self.pool.attempt(name)?;
        let k = pool::find(&self.pool.parts, &self.pool.attempts[at].kept)?;
        Some((at, k))
    }

    /// These places for all attempts up to the first one that is missing.
    fn places(&self, names: &[Name]) -> Vec<At> {
        let mut out = Vec::with_capacity(names.len());
        for a in 0..names.len() {
            if let (Some(at), true) = (self.place(&names[a]), out.len() == a) {
                out.push(at);
            }
        }
        out
    }

    /// Marks the parts K of the listed attempts as spent.
    fn spend(&mut self, places: &[At], listed: &[usize]) {
        for a in 0..places.len() {
            if holds(listed, a) && self.limits.holds(rule::SPEND_KEPT) {
                self.pool.parts[places[a].1].state = State::Spent;
            }
        }
    }

    /// The place of the present gate, once a check 1 has begun.
    fn present(&self, f: &Flight) -> Option<usize> {
        if f.script.begun > 0 {
            pool::find(&self.pool.gates, &f.request.gates[f.script.gate()])
        } else {
            None
        }
    }

    /// Marks the present gate if the next message spends it, and gives what this message reads.
    fn give(&mut self, f: &mut Flight, places: &[At]) {
        let m = self.keys.terms.small().m;
        if let Some(g) = self.present(f) {
            if f.script.spend_gate && self.limits.holds(rule::SPEND_GATE) {
                self.pool.gates[g].state = State::Spent;
            }
            give::give(&self.share, m, &f.script, &self.pool, places, &self.pool.gates[g].item.m, &mut f.run);
        } else {
            give::give(&self.share, m, &f.script, &self.pool, places, &[], &mut f.run);
        }
    }

    /// Marks what the next message spends, gives what it reads, and sends it.
    fn send(&mut self, mut f: Box<Flight>) -> Result<Vec<u8>, Abort> {
        let places = self.places(&f.request.attempts);
        self.spend(&places, &f.script.spend);
        if places.len() < f.request.attempts.len() {
            return Err(Abort::Used);
        }
        self.give(&mut f, &places);
        let out = f.run.send(&self.keys)?;
        if f.script.stage == Stage::Release {
            self.approved = None;
            self.close();
        } else {
            self.flight = Some(f);
        }
        Ok(out)
    }
}

#[cfg(feature = "lab")]
impl Party {
    /// Changes the rules and the bound on hints.
    pub fn set_limits(&mut self, limits: Limits) {
        self.limits = limits;
    }

    /// The share and the keys, which a cheater knows.
    pub fn secrets(&self) -> (&Share, &Keys) {
        (&self.share, &self.keys)
    }

    /// Joins a batch that a trusted party runs: all tests and locks of join, and the name of the batch.
    pub fn join_ideal(&mut self, request: &[u8]) -> Result<Digest, Abort> {
        let (request, order, places) = self.admit(request)?;
        let part = |&i: &usize| (self.pool.parts[i].item.origin, self.pool.parts[i].item.new);
        let rid = request.name(&order.held(&places.iter().map(part).collect::<Vec<_>>()));
        self.salt = None;
        self.enter(None, order, &places);
        Ok(rid)
    }

    /// Ends such a batch with a pass.
    pub fn pass_ideal(&mut self, made: Made) -> Result<(), Abort> {
        let Some(work) = self.work.take() else { return Err(Abort::Order) };
        self.end(&work.order, Ok(made))
    }

    /// A held part K or a free part F.
    pub fn part(&self, name: &crate::items::Name) -> Option<&crate::items::Part> {
        pool::find(&self.pool.parts, name).map(|i| &self.pool.parts[i].item)
    }

    /// A held gate.
    pub fn gate(&self, name: &crate::items::Name) -> Option<&crate::items::Gate> {
        pool::find(&self.pool.gates, name).map(|i| &self.pool.gates[i].item)
    }

    /// An open attempt: its low part, the name of its K and its F.
    pub fn attempt(
        &self,
        name: &crate::items::Name,
    ) -> Option<(&crate::items::Low, crate::items::Name, &crate::items::Part)> {
        self.pool.attempt(name).map(|i| &self.pool.attempts[i]).map(|a| (&a.low, a.kept, &a.fresh))
    }

    /// What all know of an open attempt.
    pub fn facts_of(&self, name: &crate::items::Name) -> Option<Facts> {
        self.facts(self.pool.attempt(name)?).ok()
    }

    /// The script and the engine's state of the run in work, which a cheater may change.
    pub fn flight(&mut self) -> Option<(&Script, &mut Run)> {
        self.flight.as_mut().map(|f| (&f.script, &mut f.run))
    }
}
