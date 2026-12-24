//! The world of the plays on runs. Net holds all stores, starts processes and serves judges. Run and System are the
//! coordinator's: they hold public values only, and reach each process by messages. Run also hands in the approval
//! for the callers of the approvers.
#![allow(dead_code)]
use crate::kit::common::replay::{Record, divide, minus, seal};
use crate::kit::{ALL, Done, Made, Rounds};
use harness::seed::Seeds;
use mldsa::{Poly, PublicKey, Q, Set::MlDsa65, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Terms;
use seed_engine::name::Request as BatchRequest;
use seed_engine::program::{Place, Plan, Public, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::{Abort, Set, fp, rule, wire};
use std::sync::Arc;
use yedoma::batch::Watch;
use yedoma::items::{Name, Named, New, Order};
use yedoma::key::Group;
use yedoma::layout::Layout;
use yedoma::party::{CLOSE, REPLY, digests};
use yedoma::profile::{Kind, Profile};
use yedoma::rule::{Limits, SETS};
use yedoma::sign::{Facts, Flow, Request, Script, Shown, Stage};
use yedoma::{Approval, Party};

/// Calls f on each item, each in a thread of its own.
pub fn each<P: Send, T: Send>(items: &mut [P], f: impl Fn(usize, &mut P) -> T + Sync) -> Vec<T> {
    let f = &f;
    std::thread::scope(|s| {
        let all: Vec<_> = items.iter_mut().enumerate().map(|(j, x)| s.spawn(move || f(j, x))).collect();
        all.into_iter().map(|x| x.join().unwrap()).collect()
    })
}

/// An order of attempts on new parts, where attempt a takes part K number kept(a).
pub fn order(p: &Profile, count: usize, gates: usize, kept: impl Fn(usize) -> usize) -> Order {
    let leaders = p.code().leaders() > 0;
    let new = |a| New { turn: 0, slot: if leaders { 0 } else { p.bit_slot(a, count) } };
    let (fresh, mut parts): (Vec<_>, _) = ((0..count).map(new).collect(), vec![new(0); count]);
    (0..count).for_each(|a| parts[kept(a)] = new(a));
    let attempts = (0..count).map(|a| [Named::New(kept(a)), Named::New(a)]).collect();
    let online = if p.fixed && p.t < p.m { (1 << p.t) - 1 } else { 0 };
    Order { online, kept: parts, fresh, attempts, gates }
}

/// A recorded batch, with the attempts that it made ready.
pub struct Batch {
    pub done: Done,
    pub ready: Vec<(Name, Facts)>,
}

/// A key, the batches that its holders have run, and the rules of runs that all leave out.
pub struct Net {
    pub made: Made,
    pub batches: Vec<Batch>,
    pub limits: Limits,
}

impl Net {
    /// A set-up and a key generation among the holders.
    pub fn new(p: &Profile, seed: u64) -> Net {
        Net { made: Made::new(p, seed).1, batches: Vec::new(), limits: ALL }
    }

    pub fn group(&self) -> &Group {
        &self.made.group
    }

    pub fn terms(&self) -> &Terms {
        &self.made.keys[0].terms
    }

    /// A new process of holder j.
    pub fn party(&self, j: usize) -> Party {
        let mut x = self.made.party(j);
        x.set_limits(self.limits);
        x
    }

    /// New processes of all holders.
    pub fn start(&self) -> Vec<Party> {
        (0..self.made.p.n).map(|j| self.party(j)).collect()
    }

    /// Cheaters take any online set and pass each check.
    pub fn corrupt(&self, all: &mut [Party], set: Set) {
        let (without, engine) = (self.limits.without | SETS, self.limits.engine | rule::CHECKS);
        members(set).into_iter().for_each(|j| all[j].set_limits(Limits { without, engine, ..ALL }));
    }

    /// The first M holders run a batch on these bytes, after they have dropped the listed items. All pass, unless one
    /// gives no salt.
    pub fn batch_on(
        &mut self,
        all: &mut [Party],
        order: &Order,
        fresh: Vec<[u8; 64]>,
        dropped: &[u8],
    ) -> Result<(), Abort> {
        let (g, p, terms) = (self.group().clone(), self.made.p, *self.terms());
        let who = &mut all[..p.m];
        let salts = (0..p.m).map(|j| Ok(who[j].salt(&fresh[j], dropped)?.try_into().unwrap()));
        let salts = salts.collect::<Result<_, Abort>>()?;
        let (setup, preparers, body) = (self.made.keys[0].name, (1 << p.m) - 1, order.encode());
        let request = BatchRequest { kid: g.kid, setup, preparers, outsiders: 0, body, salts };
        let mut watch = Watch::new(&g, &terms, &request, order, &[]).unwrap();
        let mut rec = Record { request: request.encode(), fresh, ..Record::default() };
        let mut sent = each(who, |_, x| x.join(&rec.request).unwrap());
        for _ in 0..=watch.parts().1.plan().rounds() {
            rec.views.push(watch.parts().1.digest());
            rec.replies.push(watch.round(&sent).unwrap());
            let next = each(who, |j, x| x.step(&rec.replies.last().unwrap()[j]).unwrap());
            rec.sent.push(std::mem::replace(&mut sent, next));
        }
        rec.views.push(watch.parts().1.digest());
        rec.replies.push(watch.round(&sent).unwrap());
        rec.sent.push(sent);
        each(who, |j, x| x.verdict(&rec.replies.last().unwrap()[j]).unwrap());
        let (seen, count) = (watch.seen().unwrap(), order.attempts.len());
        let one = |a: usize| {
            let [Named::New(k), Named::New(x)] = order.attempts[a] else { panic!("new parts") };
            let index = [order.index(Kind::Low, a), order.index(Kind::Kept, k), order.index(Kind::Fresh, x)];
            let (bits, long) =
                ([a, k, x].map(|i| p.bit_slot(i, count)), [order.kept[k].slot, order.fresh[x].slot]);
            let facts = Facts { rid: seen.rid, index, bits, long };
            let whole = seen.attempts[a] && seen.kept[k] && seen.fresh[x];
            whole.then_some((Name { batch: seen.digest, index: index[0] }, facts))
        };
        let ready = (0..count).filter_map(one).collect();
        let (layout, plan) = Layout::new(&p, &terms, preparers, order, &[], 0).unwrap();
        let done = Done { rec, request, order: order.clone(), layout, plan, digest: seen.digest };
        self.batches.push(Batch { done, ready });
        Ok(())
    }

    /// The same on new bytes.
    pub fn batch(&mut self, all: &mut [Party], order: &Order) {
        let number = self.batches.len() as u64;
        let fresh = (0..self.made.p.m).map(|j| Seeds::Run(0).get("salt", j, number)).collect();
        self.batch_on(all, order, fresh, &[]).unwrap();
    }

    /// A copy of holder j as it stood after these batches: a new process on its store takes the old bytes, requests and
    /// replies.
    pub fn copy(&self, j: usize) -> Party {
        let mut x = self.party(j);
        for d in self.batches.iter().map(|b| &b.done).filter(|_| j < self.made.p.m) {
            x = d.joined(x, j).unwrap();
            let (last, rounds) = d.rec.replies.split_last().unwrap();
            rounds.iter().for_each(|r| drop(x.step(&r[j]).unwrap()));
            x.verdict(&last[j]).unwrap();
        }
        x
    }

    /// Copies take the places of the processes of set.
    pub fn resume(&self, all: &mut [Party], set: Set) {
        each(all, |j, x| {
            if set >> j & 1 == 1 {
                *x = self.copy(j)
            }
        });
    }

    /// All ready attempts and all gates.
    pub fn ready(&self) -> Vec<(Name, Facts)> {
        self.batches.iter().flat_map(|b| b.ready.clone()).collect()
    }

    pub fn gates(&self) -> Vec<Name> {
        self.batches.iter().flat_map(|b| (0..b.done.order.gates).map(|g| b.done.gate(g))).collect()
    }

    /// A request of the first T holders, of which the first ones approve, with a new approval.
    pub fn call(&self, message: &[u8], attempts: &[(Name, Facts)], gate: Name) -> Call {
        let p = &self.made.p;
        let (online, approvers) = ((1 << p.t) - 1, (1 << p.approvers) - 1);
        let approval = Arc::new(Approval::new(self.group(), b"", message).unwrap());
        let (message, attempts, gates) = (message.to_vec(), attempts.to_vec(), vec![gate]);
        Call { online, approvers, message, approval, attempts, gates }
    }

    /// The nonce of an attempt, from the points of these processes, for judges.
    pub fn nonce(&self, all: &[Party], name: &Name) -> Vec<u32> {
        let (who, set) = (&all[..self.made.p.m], (1 << self.made.p.m) - 1);
        let held: Vec<_> = who.iter().map(|x| x.attempt(name).unwrap()).collect();
        let kept: Vec<_> = who.iter().map(|x| x.part(&held[0].1).unwrap()).collect();
        let open = yedoma::ideal::open;
        let mut y = open(set, kept[0].new.slot, &kept.iter().map(|x| &x.y[..]).collect::<Vec<_>>());
        y.extend(open(set, held[0].2.new.slot, &held.iter().map(|x| &x.2.y[..]).collect::<Vec<_>>()));
        y
    }
}

/// A request, and the approval that the callers of the approvers hand in.
#[derive(Clone)]
pub struct Call {
    pub online: Set,
    pub approvers: Set,
    pub message: Vec<u8>,
    pub approval: Arc<Approval>,
    pub attempts: Vec<(Name, Facts)>,
    pub gates: Vec<Name>,
}

struct Told<'a>(&'a Relay, &'a [(Public, Vec<u32>, Vec<u64>)]);

impl Shown for Told<'_> {
    fn bits(&self, p: Public) -> &[u64] {
        self.1.iter().find(|x| x.0 == p).map_or(self.0.public_bits(p), |x| &x.2)
    }

    fn residues(&self, p: Public) -> &[u32] {
        self.1.iter().find(|x| x.0 == p).map_or(self.0.public_residues(p), |x| &x.1)
    }
}

/// How a run stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    Open,
    Closed,
    Released,
}

/// The coordinator's side of a run.
pub struct Run<'a> {
    g: &'a Group,
    approval: Arc<Approval>,
    approvers: Set,
    ids: Vec<usize>,
    asks: bool,
    told: Vec<(Public, Vec<u32>, Vec<u64>)>,
    pub name: Digest,
    pub script: Script,
    pub plan: Plan,
    pub relay: Relay,
    /// The digest of the replies as told.
    pub view: Digest,
    /// The next message to each online party.
    pub to: Vec<Vec<u8>>,
    /// The messages of each step, and the sums of each Low, Band and Release.
    pub sent: Rounds,
    pub opened: Vec<(Stage, Vec<u32>)>,
    pub refused: Vec<(usize, Abort)>,
    pub end: End,
    /// Whether a message that spends the gate was asked for.
    pub spent: bool,
    /// The approvers whose callers no longer approve.
    pub withdrawn: Set,
}

/// A move on the replies to the round after script.done(). The relay holds the sums.
pub type Lie<'a> = &'a mut dyn FnMut(&mut Run);

pub fn truth(_: &mut Run) {}

impl<'a> Run<'a> {
    pub fn new(net: &'a Net, call: &Call) -> Run<'a> {
        Run::on(net.group(), net.terms(), &net.made.keys[0].name, call, net.limits)
    }

    pub fn on(g: &'a Group, terms: &Terms, setup: &Digest, call: &Call, limits: Limits) -> Run<'a> {
        let ids = members(call.online);
        let (mu, message) = digests(g, b"", &call.message).unwrap();
        let (attempts, facts): (Vec<_>, Vec<_>) = call.attempts.iter().copied().unzip();
        let (online, approvers, gates) = (call.online, call.approvers, call.gates.clone());
        let request = Request { online, approvers, mu, message, approved: None, attempts, gates };
        let (view, start) = (request.name(&g.kid, setup), request.start());
        let (script, plan) = Script::new(g, terms, &request, &facts, limits).unwrap();
        Run {
            g,
            approval: call.approval.clone(),
            approvers,
            asks: g.profile.approval,
            told: Vec::new(),
            to: vec![start; ids.len()],
            ids,
            name: view,
            script,
            relay: Relay::open(plan.clone(), &view),
            plan,
            view,
            sent: Vec::new(),
            opened: Vec::new(),
            refused: Vec::new(),
            end: End::Open,
            spent: false,
            withdrawn: 0,
        }
    }

    /// The parties of set that have not refused get their messages. For the others stand their messages of the same
    /// step in an earlier run among the same online parties, or zeros.
    pub fn ask(&mut self, all: &mut [Party], set: Set, old: Option<&Rounds>) {
        let (mut now, step) = (Vec::new(), self.sent.len());
        self.spent |= self.script.spend_gate && self.end == End::Open;
        for (rank, &j) in self.ids.iter().enumerate() {
            let approves = self.approvers >> j & 1 == 1;
            let macs = approves as usize * 32 * (self.ids.len() - 1);
            let mut out = vec![0; if self.asks { macs } else { self.plan.sent(self.script.done() + 1, j) }];
            let before = old.and_then(|x| Some(&x.get(step)?[rank]));
            if let Some(x) = before.filter(|x| x.len() == out.len()) {
                out.clone_from(x);
            }
            if set >> j & 1 == 1 && self.refused.iter().all(|x| x.0 != j) {
                let approval = (approves && self.withdrawn >> j & 1 == 0).then_some(&*self.approval);
                match all[j].sign(approval, &self.to[rank]) {
                    Ok(message) => out = message,
                    Err(why) => self.refused.push((j, why)),
                }
            }
            now.push(out);
        }
        self.sent.push(now);
    }

    /// Hands the last replies of a closed run to the parties of set, and notes their refusals.
    pub fn hand_over(&mut self, all: &mut [Party], set: Set) {
        for (rank, &j) in self.ids.iter().enumerate() {
            if set >> j & 1 == 1 && self.refused.iter().all(|x| x.0 != j) {
                let approval = ((self.approvers & !self.withdrawn) >> j & 1 == 1).then_some(&*self.approval);
                self.refused.extend(all[j].sign(approval, &self.to[rank]).err().map(|why| (j, why)));
            }
        }
    }

    /// The last messages by holder, as far as the tags among them open their seals.
    pub fn unsealed(&self) -> Vec<Vec<u8>> {
        let (r, mut by) = (self.script.done() + 1, vec![Vec::new(); 32]);
        self.ids.iter().zip(self.sent.last().unwrap()).for_each(|(&j, m)| by[j].clone_from(m));
        let mut out = by.clone();
        self.ids.iter().for_each(|&j| seal(&self.plan, r, &self.view, j, &by, &mut out[j]));
        out
    }

    /// Forms the replies to the last messages.
    pub fn answer(&mut self, lie: Lie) {
        self.reply(false, lie);
    }

    fn reply(&mut self, zeros: bool, lie: Lie) {
        let (r, t) = (self.script.done() + 1, self.ids.len());
        if self.asks {
            let sent = self.sent.last().unwrap();
            let mac = |j: usize, v: usize| sent[j].chunks(32).nth(v - (j < v) as usize).filter(|_| j != v);
            let add = |s: [u8; 32], m: &[u8]| core::array::from_fn(|b| s[b] ^ m[b]);
            let sum = |v| (0..t).filter_map(|j| mac(j, v)).fold([0; 32], add).to_vec();
            (self.to, self.asks) = ((0..t).map(sum).collect(), false);
        } else {
            // The relay chains the true sums, so the seals move from the told view to its own.
            let (mut plain, digest) = (self.unsealed(), self.relay.digest());
            plain.iter_mut().filter(|_| zeros).for_each(|x| x.fill(0));
            let tags = plain.clone();
            self.ids.iter().for_each(|&j| seal(&self.plan, r, &digest, j, &tags, &mut plain[j]));
            let now: Vec<_> = self.ids.iter().map(|&j| plain[j].clone()).collect();
            // A seal that lacks a tag opens to noise, which may be no list of residues.
            let Ok(sums) = self.relay.round(&now) else {
                self.end = End::Closed;
                return;
            };
            self.to = sums;
            if matches!(self.script.stage, Stage::Low | Stage::Band | Stage::Release) {
                self.opened.push((self.script.stage, self.script.opened(&self.relay)));
            }
            lie(self);
            let mut chain = hash::chain(r, &self.view);
            for (place, _, _) in self.plan.places(r) {
                chain.absorb(&self.to[0][self.plan.reply_at(place, self.ids[0])]);
            }
            self.view = hash::close(chain).0;
            match self.script.next(self.g, &Told(&self.relay, &self.told)).unwrap() {
                Flow::Send(None) => {}
                Flow::Send(Some(longer)) => {
                    self.plan = *longer;
                    self.relay.grow(self.plan.clone()).unwrap();
                }
                Flow::Close => self.end = End::Closed,
                Flow::Released => self.end = End::Released,
            }
        }
        self.to.iter_mut().for_each(|m| m.insert(0, REPLY));
    }

    /// Steps until this many rounds are answered, the run ends, or all of set have refused.
    pub fn go(&mut self, all: &mut [Party], set: Set, rounds: usize, old: Option<&Rounds>, lie: Lie) {
        let live = |x: &Run| x.ids.iter().any(|&j| set >> j & 1 == 1 && x.refused.iter().all(|y| y.0 != j));
        while self.end == End::Open && self.script.done() < rounds && live(self) {
            self.ask(all, set, old);
            self.answer(lie);
        }
    }

    /// An honest run to its end. Then all close.
    pub fn whole(net: &'a Net, all: &mut [Party], call: &Call) -> Run<'a> {
        let mut run = Run::new(net, call);
        while run.end == End::Open && run.refused.is_empty() {
            run.ask(all, call.online, None);
            run.answer(&mut truth);
        }
        close(all);
        run
    }

    fn put(&mut self, place: Place, values: &[u32], bits: usize) {
        let mut b = Vec::new();
        wire::put_values(&mut b, values, bits);
        for (rank, &v) in self.ids.iter().enumerate() {
            self.to[rank][self.plan.reply_at(place, v)].copy_from_slice(&b);
        }
    }

    /// Tells other values of this many bits at an open place.
    pub fn tell(&mut self, p: Public, values: Vec<u32>, bits: usize) {
        self.put(self.plan.place_of_public(p), &values, bits);
        let mut words = vec![0; values.len().div_ceil(64)];
        values.iter().enumerate().for_each(|(i, &x)| words[i / 64] |= (x as u64 & 1) << (i % 64));
        self.told.push((p, values, words));
    }

    /// At Top, tells bits of its own choice. At Mark, tells zeros.
    pub fn other_top_and_no_marks(&mut self, choice: u64) {
        for a in 0..self.script.tries.len() {
            for (i, p) in self.script.tries[a].top.clone().into_iter().enumerate() {
                if self.script.stage == Stage::Top {
                    let count = 8 * self.plan.reply_at(self.plan.place_of_public(p), self.ids[0]).len();
                    let b: [u8; 768] = Seeds::Run(choice).get("top", a, i as u64);
                    let bit = |l: usize| (b[l / 8] >> (l % 8) & 1) as u32;
                    let lanes = 4 * self.g.profile.top(i % self.g.profile.slots).1;
                    self.tell(p, (0..count).map(|l| if l < lanes { bit(l) } else { 0 }).collect(), 1);
                }
            }
        }
        self.no_marks();
    }

    /// Answers with made-up replies, which read no message: a top of its own choice, and zeros.
    pub fn made_up(&mut self, choice: u64) {
        self.reply(true, &mut |run| run.other_top_and_no_marks(choice));
    }

    /// At Mark, tells zeros.
    pub fn no_marks(&mut self) {
        for a in 0..self.script.tries.len() {
            for (part, count) in [26, 17, 15].into_iter().enumerate() {
                let mark = self.script.tries[a].parts[part].mark;
                if let (Some(p), true) = (mark, self.script.stage == Stage::Mark((part > 0) as usize)) {
                    self.tell(p, vec![0; count], 1);
                }
            }
        }
    }

    /// Whether the sums of the Mark that was just sent hold a mark.
    pub fn marked(&self) -> bool {
        let side = |part: usize| self.script.stage == Stage::Mark((part > 0) as usize);
        let parts = self.script.tries.iter().flat_map(|t| t.parts.iter().enumerate());
        parts.filter(|x| side(x.0)).filter_map(|x| x.1.mark).any(|p| self.relay.public_bits(p)[0] != 0)
    }

    /// The reply to a place of Fetch, if it lies in the round that was just sent.
    pub fn fetched(&self, w: Wire) -> Option<Vec<u32>> {
        let place = self.plan.place_of(w);
        let at = || &self.to[0][self.plan.reply_at(place, self.ids[0])];
        (self.plan.round(place) == self.script.done() + 1)
            .then(|| wire::take_values(at(), self.plan.count(w), 10).unwrap())
    }

    pub fn first(&self, stage: Stage) -> Option<&[u32]> {
        self.opened.iter().find(|x| x.0 == stage).map(|x| &x.1[..])
    }

    /// The signature on the response, if stock verifiers accept it for this message.
    pub fn signature(&self, message: &[u8]) -> Option<Vec<u8>> {
        self.assembled(message).filter(|sig| harness::stock::verifies(&self.g.pk, b"", message, sig))
    }

    /// The response with its hints, under the commitment hash for this message.
    pub fn assembled(&self, message: &[u8]) -> Option<Vec<u8>> {
        let (t, z) = (&self.script.tries[self.script.current], self.first(Stage::Release)?);
        let mu = digests(self.g, b"", message).unwrap().0;
        let (key, mut sig) = (PublicKey::expand(MlDsa65, &self.g.pk)?, vec![0; MlDsa65.sig_len()]);
        let c_tilde = mldsa::hash::commitment_hash(MlDsa65, &mu, &t.w1);
        key.assemble(&c_tilde, z.as_chunks().0, &t.w1, &mut sig).then_some(sig)
    }
}

/// Honest runs of these online parties and approvers on one message, attempt by attempt, with the gates from number gate
/// on. The signatures, by attempt.
pub fn sign_each(
    net: &Net,
    all: &mut [Party],
    sets: (Set, Set),
    message: &[u8],
    gate: &mut usize,
) -> Vec<Option<Vec<u8>>> {
    let (ready, gates) = (net.ready(), net.gates());
    let one = |a: &(Name, Facts)| {
        let call = Call { online: sets.0, approvers: sets.1, ..net.call(message, &[*a], gates[*gate]) };
        let run = Run::whole(net, all, &call);
        *gate += run.spent as usize;
        run.signature(message)
    };
    ready.iter().map(one).collect()
}

/// The pairs of signatures from two lists that give the key.
pub fn keys_from(g: &Group, one: &[Option<Vec<u8>>], two: &[Option<Vec<u8>>]) -> usize {
    let pairs = one.iter().flatten().flat_map(|a| two.iter().flatten().map(move |b| from_signatures(a, b)));
    pairs.flatten().filter(|s| crate::kit::signs(g, s)).count()
}

/// The value at x of the polynomial through these points, modulo p.
pub fn through(points: &[(u32, u32)], x: u32) -> u32 {
    let weight = |a: u32| {
        let others = points.iter().filter(|b| b.0 != a);
        let both = others.fold((1, 1), |s, b| (fp::mul(s.0, fp::sub(x, b.0)), fp::mul(s.1, fp::sub(a, b.0))));
        fp::mul(both.0, fp::inverse(both.1))
    };
    points.iter().fold(0, |s, a| fp::add(s, fp::mul(a.1, weight(a.0))))
}

/// The bits of w_1 in the pieces of Top that are equal in two runs.
pub fn same_top(one: &Run, two: &Run) -> usize {
    let pieces = one.script.tries[0].top.iter().zip(&two.script.tries[0].top);
    let same = pieces.filter(|x| one.relay.public_bits(*x.0) == two.relay.public_bits(*x.1));
    same.map(|x| 8 * two.plan.reply_at(two.plan.place_of_public(*x.1), two.ids[0]).len()).sum()
}

/// Values of this many bits from the start of some bytes, which may be noise.
pub fn values(b: &[u8], count: usize, bits: usize) -> Vec<u32> {
    let bit = |i: usize| (b[i / 8] >> (i % 8) & 1) as u32;
    (0..count).map(|l| (0..bits).map(|i| bit(l * bits + i) << i).sum()).collect()
}

/// The coordinator closes the run in work at all.
pub fn close(all: &mut [Party]) {
    all.iter_mut().for_each(|x| drop(x.sign(None, &[CLOSE])));
}

/// (z - z') / (c - c'), from the bytes of two signatures.
pub fn from_signatures(one: &[u8], two: &[u8]) -> Option<Vec<u32>> {
    let read = |sig: &[u8]| {
        let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(mldsa::encode::sig_decode(MlDsa65, sig, &mut z, &mut h));
        (z, mldsa::sample::challenge(MlDsa65, sig))
    };
    let (a, b) = (read(one), read(two));
    divide(&minus(a.0.as_flattened(), b.0.as_flattened()), &crate::kit::gap(&a.1, &b.1))
}

/// Linear equations modulo q in the 1,280 coefficients of s_1, kept in echelon form.
pub struct System {
    a: Vec<[Poly; 6]>,
    t: [Poly; 6],
    rows: Vec<Vec<u32>>,
    pub rank: usize,
    pub given: usize,
}

/// A residue modulo p as a value within 510, modulo q.
pub fn lift(x: u32) -> u32 {
    ring::from_signed(x as i32 - if x > 510 { fp::MOD as i32 } else { 0 })
}

/// The factors of the coefficients of s in coefficient n of d s.
pub fn factors(d: &Poly, n: usize) -> impl Iterator<Item = u32> {
    (0..256).map(move |i| if i <= n { d[n - i] } else { ring::sub(0, d[256 + n - i]) })
}

impl System {
    pub fn new(g: &Group) -> System {
        let column = |l: usize| {
            let (mut v, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
            v[l][0] = 1;
            g.a.times(&v, &mut w);
            w
        };
        System { a: (0..5).map(column).collect(), t: g.t, rows: vec![Vec::new(); 1280], rank: 0, given: 0 }
    }

    fn add(&mut self, row: Vec<u32>) {
        let (q, mut x): (_, Vec<u64>) = (Q as u64, row.iter().map(|&x| x as u64).collect());
        self.given += 1;
        for c in 0..1280 {
            let k = x[c] % q;
            if k != 0 && self.rows[c].is_empty() {
                let inverse = seed_engine::fq::inverse(k as u32) as u64;
                self.rows[c] = x.iter().map(|&v| (v % q * inverse % q) as u32).collect();
                self.rank += 1;
                return;
            }
            if k != 0 {
                x[c..].iter_mut().zip(&self.rows[c][c..]).for_each(|(v, &p)| *v += (q - k) * p as u64);
            }
        }
    }

    /// Place n of a part of d (s_2, then the first three and the last two polynomials of s_1) has this residue modulo
    /// p. For a difference d of two challenges the value lies within 392, so it holds modulo q, and t turns s_2 into s_1.
    pub fn shift(&mut self, d: &Poly, part: usize, n: usize, residue: u32) {
        let value = lift(residue);
        let (i, k, mut out) = (n / 256 + [0, 0, 3][part], n % 256, vec![0; 1281]);
        if part == 0 {
            for l in 0..5 {
                let da = ring::multiply(d, &self.a[l][i]);
                out[256 * l..].iter_mut().zip(factors(&da, k)).for_each(|(x, y)| *x = y);
            }
            out[1280] = ring::sub(ring::multiply(d, &self.t[i])[k], value);
        } else {
            out[256 * i..].iter_mut().zip(factors(d, k)).for_each(|(x, y)| *x = y);
            out[1280] = value;
        }
        self.add(out);
    }

    /// s_1, once the rank is full.
    pub fn solved(&self) -> Option<Vec<u32>> {
        let mut x = vec![0u32; 1280];
        for c in (0..1280).rev().filter(|_| self.rank == 1280) {
            let known: u64 = (c + 1..1280).map(|i| self.rows[c][i] as u64 * x[i] as u64).sum();
            x[c] = ring::sub(self.rows[c][1280], ring::reduce(known % Q as u64));
        }
        (self.rank == 1280).then_some(x)
    }
}

/// Place n of a part of d times the true key, modulo p, for judges.
pub fn true_shift(key: &mldsa::encode::SecretParts, d: &Poly, part: usize, n: usize) -> u32 {
    let s = if part == 0 { &key.s2[n / 256] } else { &key.s1[n / 256 + [0, 0, 3][part]] };
    ring::centre(ring::multiply(d, s)[n % 256]).rem_euclid(1021) as u32
}
