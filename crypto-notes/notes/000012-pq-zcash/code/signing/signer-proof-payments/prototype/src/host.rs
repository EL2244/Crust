//! The wallet's host (Section 3, *The host rule*).
use crate::device::{name, Request};
use crate::statement::*;
use crate::witness::*;
use crate::Setting;
use key_proof::signer::{self, Input};
use ledger::bundle::{self, Body, Plan};
use ledger::chain::Anchor;
use ledger::keys::{Account, Label, Policy};
use ledger::net::blake3;
use ledger::stamp::{self, NoLifts, Node, Prover};
use ledger::witness::Kid;
use ledger::{bytes, num, word, W, Z};
use std::collections::HashMap;

/// the tag of the calls that derive and use the plan word
const PLAN: u64 = 1075;

/// Who approves.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    /// the only device of an account; the seat is linked unless the user is wary
    Single {
        wary: bool,
    },
    Shared,
    /// a lasting key on the host
    HostKey,
    /// a key that the host draws for one plan without shielded inputs
    OnePlan,
}

/// The plan's file.
#[derive(Clone)]
pub struct File {
    pub kind: Kind,
    pub account: Account,
    pub plan: Plan,
    theta: W,
    /// the random word of the last request, which stands for a device's key proof in the dummy of a host's key
    pub random: W,
    /// the blinded key and its key proof, saved before the first release
    pub saved: Option<KeyProof>,
}

impl File {
    /// z is the plan's random word. acct is None for a one-plan account.
    pub fn new(s: &Setting, kind: Kind, acct: Option<&Account>, rq: &bundle::Request, z: W) -> Option<File> {
        let net = &s.net;
        let data = rq.spends.iter().map(|x| x.0.cm(net)).chain(rq.outputs.iter().flat_map(|o| [o.0, num(o.1), o.2]));
        let data: Vec<W> =
            data.chain([[rq.vbal as u64, rq.cap, rq.till, 0], rq.change, rq.coin, rq.lane]).chain(rq.memo.clone()).collect();
        let theta = net.h(PLAN, &[net.h(PLAN, &[z, num(net.branch)]), blake3(&data)]);
        let mut f = File { kind, account: Account::new(net, 1, vec![], Z), plan: dummy_plan(), theta, random: Z, saved: None };
        f.account = match acct {
            Some(a) => a.clone(),
            None => Account::new(net, 1, vec![(Z, signer::public(&s.fmt.chain, &f.own_key(s), &name(Label::Single(0))))], theta),
        };
        f.plan = Plan::new(net, &f.account, rq, z)?;
        Some(f)
    }
    /// h keyed by the plan word, with the format and the account's host key
    fn h(&self, s: &Setting, n: u64, x: &[W]) -> W {
        let key = if n == 4 { Z } else { self.account.hk(&s.net) };
        s.net.h(PLAN, &[&[self.theta, s.fmt.id, key, num(n)], x].concat())
    }
    fn own_key(&self, s: &Setting) -> W {
        self.h(s, 4, &[])
    }
    pub fn f(&self, s: &Setting) -> W {
        s.f(&self.plan.head)
    }
    pub fn linked(&self) -> bool {
        self.kind == Kind::Single { wary: false }
    }
    fn alpha(&self, s: &Setting, seat: usize) -> W {
        self.h(s, 1, &[self.f(s), num(seat as u64)])
    }
    /// the blinder under which a seat signs
    pub fn blinder(&self, s: &Setting, seat: usize) -> W {
        s.blinder(&self.alpha(s, seat), &self.plan)
    }
    /// A request to a seat. random is fresh for each request.
    pub fn request(&mut self, s: &Setting, seat: usize, random: W) -> Request {
        self.random = random;
        let omega = self.h(s, 3, &[self.f(s), num(seat as u64), random]);
        Request { plan: self.plan.clone(), format: s.fmt.id, alpha: self.alpha(s, seat), omega }
    }
    /// A one-plan account signs by the device's rule, under a key that the plan word gives.
    pub fn sign_one_plan(&mut self, s: &Setting, code: W, random: W, noise: W) -> Option<KeyProof> {
        let x = Input { alpha: self.blinder(s, 0), omega: self.request(s, 0, random).omega, f: self.f(s), code, noise };
        let (u, bytes) = signer::sign(&s.fmt, &self.own_key(s), &name(Label::Single(0)), &x)?;
        Some(KeyProof { f: x.f, u, bytes })
    }
    fn dummy_keys(&self, s: &Setting) -> (W, W) {
        (self.h(s, 2, &[self.f(s), num(0)]), self.h(s, 2, &[self.f(s), num(1)]))
    }
    /// The payment's blinded key, which is fixed before any approval.
    pub fn u(&self, s: &Setting) -> W {
        let (chain, (alpha, sigma)) = (&s.fmt.chain, self.dummy_keys(s));
        match self.linked() {
            true => signer::blind(chain, &self.blinder(s, 0), &self.account.policy.seats[0].1),
            false => signer::blind(chain, &alpha, &signer::public(chain, &sigma, &name(Label::Single(0)))),
        }
    }
    /// The dummy. It repeats exactly when the inlined key proofs of devices, or the saved random word, repeat under one code.
    pub fn dummy(&self, s: &Setting, code: W, inlined: &[(usize, &KeyProof)]) -> Option<KeyProof> {
        let read = match self.kind {
            Kind::HostKey | Kind::OnePlan => self.random,
            _ => blake3(&inlined.iter().flat_map(|x| x.1.bytes.chunks(32).map(word)).collect::<Vec<_>>()),
        };
        let (f, (alpha, sigma)) = (self.f(s), self.dummy_keys(s));
        let x = Input { alpha, omega: self.h(s, 5, &[f, code, read]), f, code, noise: Z };
        let (u, bytes) = signer::sign(&s.fmt, &sigma, &name(Label::Single(0)), &x)?;
        Some(KeyProof { f, u, bytes })
    }
}

fn dummy_plan() -> Plan {
    let fee = bundle::FeeNote { pk: Z, rcm: Z, w: 0, cap: 0 };
    Plan { head: Default::default(), groups: vec![], fee, avk: Z, tau: Z, ground: Z, by_u: false }
}

/// What leaves the wallet: a payment with its link and the key proof that rides.
pub struct Version<O> {
    pub payment: Payment,
    pub node: Node<O>,
    pub rider: KeyProof,
}
impl<O> Clone for Version<O> {
    fn clone(&self) -> Self {
        Version { payment: self.payment.clone(), node: self.node.clone(), rider: self.rider.clone() }
    }
}
impl<O> Version<O> {
    /// the bytes that travel beside the body and the object
    pub fn extra(&self) -> Vec<u8> {
        [bytes(&[self.payment.u]), self.rider.bytes.clone()].concat()
    }
}

/// An object on the way to a link: the value words of up to 32 groups from first on, and the approvals counted so far.
pub struct Stage<O> {
    pub node: Node<O>,
    pub first: usize,
    pub values: Vec<W>,
    pub start: Start,
}

/// A wallet's host, a merger or a block prover.
pub struct Host<'a, P: Prover> {
    pub s: &'a Setting,
    pub steps: stamp::Host<'a, P>,
    pub filler: KeyProof,
    /// a digest of the host's signing code
    pub code: W,
    /// finished links by root, in memory only
    pub cache: HashMap<W, Node<P::Object>>,
}
type N<P> = Node<<P as Prover>::Object>;

impl<'a, P: Prover> Host<'a, P> {
    pub fn new(s: &'a Setting, prover: P) -> Self {
        Host { s, steps: stamp::Host::new(&s.net, prover), filler: s.filler(), code: num(2), cache: HashMap::new() }
    }
    pub fn merger(&mut self, listed: &[&KeyProof]) -> Option<N<P>> {
        let (wit, y) = self.s.merger(&mut self.steps.book, listed, &self.filler)?;
        Some(self.steps.step(&[], &wit, y, Z))
    }
    pub fn link(&mut self, a: &Anchor, kid: &Kid, n: &N<P>, l: &Link) -> Option<N<P>> {
        let (wit, y) = l.witness(self.s, &mut self.steps.book, a, kid, &self.filler)?;
        Some(self.steps.step(&[&n.object], &wit, y, a.word))
    }
    /// A link with nothing active: passes on the word y, picked in the object. It lifts, cuts or rerandomizes.
    pub fn pass(&mut self, lifts: &dyn stamp::Lifts, a: &Anchor, n: &N<P>, y: W) -> Option<N<P>> {
        let (policy, kid) = (Policy { t: 1, seats: vec![], hv: Z }, self.steps.kid(lifts, n, a)?);
        let l = Link {
            policy: &policy,
            f: Z,
            u: Z,
            c: 0,
            start: Start::Fresh,
            inlined: vec![],
            linked: None,
            leaves: vec![(y, None)],
            replace: false,
            keep: false,
        };
        self.link(a, &kid, n, &l)
    }
    /// The stages of a version, from the baseline's value steps, which come joined in runs of 16.
    pub fn stages(&mut self, body: &Body, a: &Anchor, value: Vec<N<P>>) -> Option<Vec<Stage<P::Object>>> {
        let values: Vec<W> = (0..body.head.cells.len()).map(|j| body.vpub(&self.s.net, j).digest(&self.s.net)).collect();
        let mut stage = |(i, (n, v)): (usize, (&[N<P>], &[W]))| {
            Some(Stage {
                node: self.steps.join(&NoLifts, a, n.to_vec())?,
                first: LEAVES * i,
                values: v.to_vec(),
                start: Start::Fresh,
            })
        };
        value.chunks(2).zip(values.chunks(LEAVES)).enumerate().map(&mut stage).collect()
    }
    /// One link on a stage, with up to four more approvals. A link that closes adds the link words, unless keep is set.
    fn advance(
        &mut self,
        file: &File,
        a: &Anchor,
        st: &Stage<P::Object>,
        more: &[(usize, &KeyProof)],
        keep: bool,
    ) -> Option<Stage<P::Object>> {
        let s = self.s;
        let mut l = Link {
            policy: &file.account.policy,
            f: file.f(s),
            u: file.u(s),
            c: file.plan.groups.len() as u64,
            start: st.start,
            inlined: more.iter().map(|x| (x.0, file.blinder(s, x.0), x.1)).collect(),
            linked: (file.linked() && st.start == Start::Fresh).then(|| (0, file.blinder(s, 0))),
            leaves: st.values.iter().map(|&d| (d, None)).collect(),
            replace: false,
            keep: true,
        };
        let start = l.next(s).0;
        if start == Start::Done && !keep {
            l.keep = false;
            l.leaves.iter_mut().enumerate().for_each(|(j, x)| x.1 = Some(Opening::new(s, &file.plan, st.first + j)));
        }
        let node = self.link(a, &self.steps.kid(&NoLifts, &st.node, a)?, &st.node, &l)?;
        Some(Stage { node, first: st.first, values: st.values.clone(), start })
    }
    /// Counts approvals that come early, four to a step.
    pub fn count(
        &mut self,
        file: &File,
        a: &Anchor,
        mut st: Stage<P::Object>,
        early: &[(usize, &KeyProof)],
    ) -> Option<Stage<P::Object>> {
        for more in early.chunks(LINK_SLOTS) {
            st = self.advance(file, a, &st, more, true)?;
        }
        Some(st)
    }
    /// The same before any value step, on the merger's empty output.
    pub fn count_alone(&mut self, file: &File, a: &Anchor, early: &[(usize, &KeyProof)]) -> Option<Stage<P::Object>> {
        let empty = Stage { node: self.merger(&[])?, first: 0, values: vec![Z], start: Start::Fresh };
        self.count(file, a, empty, early)
    }
    /// Joins a tally or fin with value steps.
    pub fn attach(&mut self, a: &Anchor, counted: Stage<P::Object>, value: Stage<P::Object>) -> Option<Stage<P::Object>> {
        Some(Stage { node: self.steps.mg(&NoLifts, a, &counted.node, &value.node)?, start: counted.start, ..value })
    }
    /// The finished link, from the cache if it has one for this root. last holds the approvals not yet counted in the first
    /// stage; there are none if a seat is linked.
    pub fn finish(
        &mut self,
        file: &File,
        body: &Body,
        a: &Anchor,
        mut stages: Vec<Stage<P::Object>>,
        last: &[(usize, &KeyProof)],
    ) -> Option<N<P>> {
        let s = self.s;
        let y = s.word(&mut self.steps.book, &Payment { body: body.clone(), u: file.u(s) });
        let root = s.net.item(&y, &a.word);
        if let Some(n) = self.cache.get(&root) {
            return Some(n.clone());
        }
        let (early, last) = last.split_at(last.len().saturating_sub(1) / LINK_SLOTS * LINK_SLOTS);
        let first = self.count(file, a, stages.remove(0), early)?;
        let node = if stages.is_empty() {
            Some(self.advance(file, a, &first, last, false)?).filter(|st| st.start == Start::Done)?.node
        } else {
            // more than 32 groups: close once, and resume from fin in each run
            let done = Some(self.advance(file, a, &first, last, true)?).filter(|st| st.start == Start::Done)?;
            let mut runs = vec![self.advance(file, a, &done, &[], false)?.node];
            for st in stages {
                let both = self.attach(a, Stage { node: done.node.clone(), values: vec![], ..done }, st)?;
                runs.push(self.advance(file, a, &both, &[], false)?.node);
            }
            let all = self.steps.join(&NoLifts, a, runs)?;
            self.pass(&NoLifts, a, &all, y)?
        };
        self.cache.insert(root, node.clone());
        Some(node)
    }
    /// Saves the key proof that will ride, once, and assembles the version. replies are all approvals of the plan.
    pub fn release(
        &mut self,
        file: &mut File,
        body: &Body,
        link: &N<P>,
        replies: &[(usize, &KeyProof)],
    ) -> Option<Version<P::Object>> {
        let s = self.s;
        if file.saved.is_none() {
            file.saved = Some(if file.linked() { replies.first()?.1.clone() } else { file.dummy(s, self.code, replies)? });
        }
        let (rider, payment) = (file.saved.clone()?, Payment { body: body.clone(), u: file.u(s) });
        let root = s.riding_root(&payment, &link.anchor, &rider.bytes)?;
        (root == s.net.item(&link.y, &link.anchor)).then(|| Version { payment, node: link.clone(), rider })
    }
}
