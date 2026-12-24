//! The sequences of steps that pay, link, merge, update and make a block proof, and Check.
use crate::device::*;
use crate::provers::Proofs;
use crate::registry::*;
use crate::steps::*;
use ledger::bundle::{Body, Plan};
use ledger::chain::{Anchor, Chain};
use ledger::keys::{Account, Policy};
use ledger::net::Net;
use ledger::stamp::{self, Lifts, Node, Prover};
use ledger::witness::{Auth, Book};
use ledger::{cmp, Rng, W, Z};
use std::rc::Rc;

pub type N<P> = Node<<P as Prover>::Object>;
/// Transactions under one proof. A riding form has one transaction and a row.
pub struct Form<P: Prover> {
    pub bodies: Vec<Body>,
    pub node: N<P>,
    pub row: Option<Row>,
}
impl<P: Prover> Clone for Form<P> {
    fn clone(&self) -> Self {
        Form { bodies: self.bodies.clone(), node: self.node.clone(), row: self.row.clone() }
    }
}
/// A countdown under way: a proof whose tree holds the count under its debts, and perhaps the value items beside it.
pub struct Partial<'a, P: Prover> {
    pub node: N<P>,
    pub run: Run<'a>,
    pub debt: Option<W>,
}

/// Check. It computes the identifier, the core and the debt from the bodies and the row's bytes.
pub fn check(
    net: &Net,
    ring: &Ring,
    v: &impl Proofs,
    bodies: &[Body],
    anchor: &W,
    row: Option<&[u8]>,
    block: bool,
    proof: &[u8],
) -> bool {
    let Some(mut root) = stamp::root(net, &bodies.iter().map(|b| b.words(net)).collect::<Vec<_>>(), anchor) else { return false };
    if let Some(row) = row {
        let (false, [body]) = (block, bodies) else { return false };
        let Some(row) = Row::read(net, &ring.p, row, &body.head.txid(net)) else { return false };
        root = net.item(&owe(net, &core(net, &mut Book::default(), body), &row.k), anchor);
    }
    v.accepts(stamp::expected_id(bodies.len(), block), &root, proof)
}
pub fn core(net: &Net, book: &mut Book, body: &Body) -> W {
    book.join(net, &body.words(net))
}

/// A wallet's host, a merger or a block prover. With `debts` false it uses the hidden signer alone.
pub struct Host<'a, P: Proofs> {
    pub net: &'a Net,
    pub ring: &'a Ring,
    pub debts: bool,
    pub base: stamp::Host<'a, P>,
    pub rng: Rng,
    idle: Rc<(Policy, Approval)>,
}
impl<'a, P: Proofs> Host<'a, P> {
    pub fn new(net: &'a Net, ring: &'a Ring, debts: bool, prover: P, seed: u64) -> Self {
        let d = Device::new(net, Z, false);
        let idle = Rc::new((Policy { t: 1, seats: vec![d.seat(net, &ring.p)], hv: Z }, d.sign_word(net, 0, Z)));
        Host { net, ring, debts, base: stamp::Host::new(net, prover), rng: Rng::seeded(seed), idle }
    }
    pub fn check(&self, f: &Form<P>, block: bool) -> bool {
        let (row, p) = (f.row.as_ref().map(|r| &r.bytes[..]), &self.base.prover);
        check(self.net, self.ring, p, &f.bodies, &f.node.anchor, row, block, &p.bytes(&f.node.object))
    }
    pub fn leaf(&mut self, p: &Plain) -> N<P> {
        self.base.steps.push(p.id);
        Node { id: p.id, y: p.out, anchor: Z, object: Rc::new(self.base.prover.leaf(p)) }
    }
    /// The tree of value items.
    pub fn value(&mut self, chain: &Chain, a: &Anchor, plan: &Plan, body: &Body) -> N<P> {
        let (net, l) = (self.net, chain.height_of(&a.word).expect("an anchor of the chain"));
        assert!(plan.groups.len() <= GROUPS);
        self.base.prove_value(plan, body, a, &|cm| chain.path(net, cm, l), &chain.epochs, None).expect("V holds").remove(0)
    }
    /// `rl` on the child n. `edit` fills in a step that by default passes n's tree on.
    pub fn rl(&mut self, lifts: &dyn Lifts, a: &Anchor, n: &N<P>, edit: impl FnOnce(&mut Rl)) -> N<P> {
        let (idle, k) = (self.idle.clone(), self.base.kid(lifts, n, a).expect("the anchor lifts"));
        let run = Run { on: false, count: Count::start(self.net, &idle.0, Z), policy: &idle.0 };
        let check = Check { active: false, policy: &idle.0, approval: &idle.1 };
        let leaves = vec![Leaf { u: n.y, ..Default::default() }];
        let (wrap, equal, left, owed, replace, open1) = Default::default();
        let mut x = Rl { first: n.y, d0: None, run, check, leaves, d1: Z, open1, wrap, equal, left, owed, replace };
        edit(&mut x);
        self.rl_as(a, n, &k, &x)
    }
    fn rl_as(&mut self, a: &Anchor, n: &N<P>, k: &ledger::witness::Kid, x: &Rl) -> N<P> {
        let (wit, y) = rl(self.net, &mut self.base.book, a, k, x);
        self.base.step(&[&n.object], &wit, y, a.word)
    }
    /// `null` with up to two approvals. With none it outputs 0, and one such proof serves everyone.
    pub fn null<'b>(&mut self, policy: &'b Policy, msg: W, approvals: &[Approval]) -> Partial<'b, P> {
        let (idle, run) = (self.idle.clone(), Run { on: false, count: Count::start(self.net, policy, msg), policy });
        let check = |i: usize| match approvals.get(i) {
            Some(approval) => Check { active: true, policy, approval },
            None => Check { active: false, policy: &idle.0, approval: &idle.1 },
        };
        let (wit, count) = null(self.net, run, [check(0), check(1)], !approvals.is_empty());
        let y = if approvals.is_empty() { Z } else { count.word(self.net) };
        Partial { node: self.base.step(&[], &wit, y, Z), run: Run { on: !approvals.is_empty(), count, policy }, debt: None }
    }
    /// `sgx`
    pub fn sign<'b>(&mut self, p: &Partial<'b, P>, approval: &Approval) -> Partial<'b, P> {
        let k = ledger::witness::Kid { y: p.node.y, anchor: p.node.anchor, lift: None };
        let (wit, count, y) = sgx(self.net, &k, p.run, p.debt, Check { active: true, policy: p.run.policy, approval });
        Partial { node: self.base.step(&[&p.node.object], &wit, y, Z), run: Run { count, ..p.run }, debt: p.debt }
    }
    /// How `lj`, `rj` and `jn` read n. The output 0 of `null` is read as no child.
    pub fn child(&self, n: &N<P>, picks: [W; 2]) -> Child {
        let has = n.id != 8 || n.y != Z;
        Child { root: if has { self.net.item(&n.y, &n.anchor) } else { Z }, has, y: n.y, anchor: n.anchor, picks }
    }
    /// `lk` and `lj`. `beside` is a word of the child's tree to keep.
    pub fn link<'b>(
        &mut self,
        p: &Partial<'b, P>,
        beside: Option<W>,
        seat: usize,
        m: &Member,
        d: &Draw,
        txid: W,
    ) -> Partial<'b, P> {
        let leaf = self.leaf(&lk(self.net, self.ring, &d.link, m.ak, d.kd));
        let first = if p.run.on { under(self.net, p.run.count.word(self.net), p.debt) } else { p.node.y };
        let c = self.child(&p.node, [first, beside.unwrap_or(first)]);
        let s = Seat { seat, ak: m.ak, beside: m.beside, kd: d.kd, xi: d.xi, txid };
        let (wit, count, debt, y) = lj(self.net, &mut self.base.book, &c, leaf.y, p.run, p.debt, &s, beside.is_some());
        let node = self.base.step(&[&p.node.object, &leaf.object], &wit, y, c.anchor);
        Partial { node, run: Run { on: true, count, ..p.run }, debt: Some(debt) }
    }
    /// A countdown that starts on the tree of value items.
    pub fn start<'b>(&self, value: &N<P>, acct: &'b Account, plan: &Plan) -> Partial<'b, P> {
        let count = Count::start(self.net, &acct.policy, message(self.net, plan));
        Partial { node: value.clone(), run: Run { on: false, count, policy: &acct.policy }, debt: None }
    }
    /// `mg`: the value items beside a countdown.
    pub fn beside<'b>(&mut self, lifts: &dyn Lifts, a: &Anchor, value: &N<P>, p: &Partial<'b, P>) -> Partial<'b, P> {
        Partial { node: self.base.mg(lifts, a, value, &p.node).expect("the anchor lifts"), run: p.run, debt: p.debt }
    }
    /// The last `rl`: a last approval if any, the authority items, and a further debt if any. Gives the core under the debts.
    pub fn close(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        p: &Partial<P>,
        plan: &Plan,
        body: &Body,
        last: Option<&Approval>,
        more: Option<W>,
    ) -> N<P> {
        self.close_with(lifts, a, p, plan, body, last, more, |_| ())
    }
    /// The same, with a chance to change the step.
    pub fn close_with(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        p: &Partial<P>,
        plan: &Plan,
        body: &Body,
        last: Option<&Approval>,
        more: Option<W>,
        edit: impl FnOnce(&mut Rl),
    ) -> N<P> {
        let (net, idle, words) = (self.net, self.idle.clone(), body.words(self.net));
        let check = match last {
            Some(approval) => Check { active: true, policy: p.run.policy, approval },
            None => Check { active: false, policy: &idle.0, approval: &idle.1 },
        };
        let leaf = |k: usize| Leaf { u: words[2 * k], auth: Some(Auth::new(net, plan, k)), ..Default::default() };
        let first = if p.run.on { p.run.count.word(net) } else { p.node.y };
        let (leaves, wrap, owed) = ((0..plan.groups.len()).map(leaf).collect(), p.debt.or(more).is_some(), more.is_some());
        let mut x = Rl {
            first,
            d0: p.debt,
            run: p.run,
            check,
            leaves,
            d1: more.unwrap_or(Z),
            open1: false,
            wrap,
            equal: false,
            left: false,
            owed,
            replace: false,
        };
        edit(&mut x);
        let k = self.base.kid(lifts, &p.node, a).expect("the anchor lifts");
        self.rl_as(a, &p.node, &k, &x)
    }
    fn dummy(&mut self, body: &Body) -> Option<Row> {
        self.debts.then(|| Row::dummy(self.net, &self.ring.p, &mut self.rng, &body.head.txid(self.net)))
    }
    /// After approval by hidden signers, in rising order of seats. A dummy rides.
    pub fn release(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        acct: &Account,
        plan: &Plan,
        body: &Body,
        value: &N<P>,
        approvals: &[Approval],
    ) -> Form<P> {
        let (last, early) = approvals.split_last().expect("an approval");
        let mut p = self.start(value, acct, plan);
        if !early.is_empty() {
            let mut c = self.null(&acct.policy, last.msg, &early[..early.len().min(2)]);
            for x in early.iter().skip(2) {
                c = self.sign(&c, x);
            }
            p = self.beside(lifts, a, value, &c);
        }
        let row = self.dummy(body);
        let node = self.close(lifts, a, &p, plan, body, Some(last), row.as_ref().map(|r| r.k));
        Form { bodies: vec![body.clone()], node, row }
    }

    /// A row leaf, and the id of the step that reads it.
    pub fn rows(&mut self, rows: &[&Row]) -> (N<P>, usize) {
        let p = ra(self.net, &mut self.base.book, self.ring, rows);
        (self.leaf(&p), RA.iter().find(|r| r.1 == p.id).unwrap().2)
    }
    pub fn rj(&mut self, n: &N<P>, leaf: Option<&N<P>>, picks: [W; 2], p: &Pay) -> N<P> {
        let c = self.child(n, picks);
        let (wit, y) = rj(self.net, &mut self.base.book, &c, p);
        let kids: Vec<_> = [Some(n), leaf].into_iter().flatten().map(|n| &*n.object).collect();
        self.base.step(&kids, &wit, y, c.anchor)
    }
    /// `ra` and `rj`: x is under the row's debt alone, or under the pair of that debt and `other` (true: on the left).
    /// `beside` is a word of the child's tree to keep.
    pub fn pay(&mut self, n: &N<P>, x: W, row: &Row, other: Option<(W, bool)>, beside: Option<W>) -> N<P> {
        let (net, (leaf, id), k) = (self.net, self.rows(&[row]), row.k);
        let (debt, machine) = match other {
            None => (k, vec![Move::new(&[1, 4, 5], [Z, Z, Z, k, Z, Z])]),
            Some((u, true)) => (self.base.book.sn(net, u, k), vec![Move::new(&[0, 1, 4, 5], [u, k, Z, k, Z, Z])]),
            Some((u, false)) => {
                let m = [Move::new(&[0, 3], [k, u, Z, Z, Z, Z]), Move::new(&[1, 2, 4, 5], [Z, Z, Z, k, Z, Z])];
                (self.base.book.sn(net, k, u), m.to_vec())
            }
        };
        let (first, out) = (owe(net, &x, &debt), under(net, x, other.map(|o| o.0)));
        let ends = [true, other.is_none(), false, true, false, false, beside.is_some()];
        self.rj(
            n,
            Some(&leaf),
            [first, beside.unwrap_or(first)],
            &Pay { id, x, debt: Some(debt), rows: leaf.y, machine, walk: vec![], out, left: Z, ends },
        )
    }
    /// The bare core of a form with one transaction.
    pub fn settle(&mut self, f: &Form<P>) -> N<P> {
        let x = core(self.net, &mut self.base.book, &f.bodies[0]);
        f.row.as_ref().map_or(f.node.clone(), |row| self.pay(&f.node, x, row, None, None))
    }
    /// Someone else's form, at a newer anchor and under a new dummy.
    pub fn update(&mut self, lifts: &dyn Lifts, a: &Anchor, f: &Form<P>) -> Form<P> {
        let (n, row) = (self.settle(f), self.dummy(&f.bodies[0]));
        let node = self.rl(lifts, a, &n, |x| (x.wrap, x.d1) = (row.is_some(), row.as_ref().map_or(Z, |r| r.k)));
        Form { bodies: f.bodies.clone(), node, row }
    }
    /// One's own form before its release, at a newer anchor. The row stays.
    pub fn lift(&mut self, lifts: &dyn Lifts, a: &Anchor, f: &Form<P>) -> Form<P> {
        Form { node: self.rl(lifts, a, &f.node, |_| ()), ..f.clone() }
    }
    /// A new fee on a payment of one group, without a hidden signature to check again: the authority item is taken from f.
    pub fn bump(&mut self, chain: &Chain, a: &Anchor, plan: &Plan, body: &Body, f: &Form<P>) -> Form<P> {
        let (old, new, row, w) = (self.settle(f), self.value(chain, a, plan, body), self.dummy(body), body.words(self.net));
        let both = self.base.mg(chain, a, &old, &new).expect("the anchor lifts");
        let node = self.rl(chain, a, &both, |x| {
            (x.first, x.left, x.leaves[0].u) = (w[0], true, w[1]);
            (x.wrap, x.d1) = (row.is_some(), row.as_ref().map_or(Z, |r| r.k));
        });
        Form { bodies: vec![body.clone()], node, row }
    }
    /// Up to 16 single payments into an aggregate: a join, a list, a walk that pays the rows four at a time, and a last `mv`.
    /// With `large`, one leaf of 32 rows takes them all, and `wq`, `mg` and `jn` pay them.
    pub fn merge(&mut self, lifts: &dyn Lifts, a: &Anchor, forms: &[&Form<P>], large: bool) -> Form<P> {
        let net = self.net;
        let mut forms = forms.to_vec();
        forms.sort_by(|x, y| cmp(&x.bodies[0].head.txid(net), &y.bodies[0].head.txid(net)));
        let bodies: Vec<Body> = forms.iter().map(|f| f.bodies[0].clone()).collect();
        let (shown, cores): (Vec<W>, _) =
            (forms.iter().map(|f| f.node.y).collect(), stamp::statement(net, &mut self.base.book, &bodies).1);
        let all = self.base.join(lifts, a, forms.iter().map(|f| f.node.clone()).collect()).expect("the anchors lift");
        let mut node = self.base.mv(lifts, a, &all, [&[], &[], &shown], &shown).expect("at most 16");
        if shown != cores {
            let rows: Vec<Option<&Row>> = forms.iter().map(|f| f.row.as_ref()).collect();
            let paid = self.walk(node, &shown, &cores, &rows, large.then_some((lifts, a)));
            node = self.base.mv(lifts, a, &paid, [&cores, &[], &[]], &cores).expect("a list");
        }
        Form { bodies, node, row: None }
    }
    /// From the list of shown words to the list of cores, from the end. Each step but the last passes on what is left to do.
    fn walk(
        &mut self,
        mut node: N<P>,
        shown: &[W],
        cores: &[W],
        rows: &[Option<&Row>],
        large: Option<(&dyn Lifts, &Anchor)>,
    ) -> N<P> {
        let net = self.net;
        let mut prefixes = |l: &[W]| (0..=l.len()).map(|i| self.base.book.chain(net, Z, &l[..i])).collect::<Vec<W>>();
        let (pa, po, n) = (prefixes(shown), prefixes(cores), shown.len());
        let owing: Vec<usize> = (0..n).filter(|i| rows[*i].is_some()).collect();
        let mut top = n;
        for batch in owing.rchunks(if large.is_some() { 32 } else { 4 }) {
            let batch_rows: Vec<&Row> = batch.iter().map(|i| rows[*i].unwrap()).collect();
            let p = if large.is_some() {
                ra_on(net, &mut self.base.book, self.ring, &batch_rows, 2)
            } else {
                ra(net, &mut self.base.book, self.ring, &batch_rows)
            };
            let (leaf, mut id, last) = (self.leaf(&p), RA.iter().find(|r| r.1 == p.id).unwrap().2, batch[0] == owing[0]);
            if let Some((lifts, a)) = large {
                let list = self.base.step(&[&leaf.object], &wq(net, leaf.y), leaf.y, Z);
                (node, id) = (self.base.mg(lifts, a, &node, &list).expect("the same anchor"), JN);
            }
            let rest = |j: usize| Book::default().chain(net, Z, &batch_rows[..j].iter().map(|r| r.k).collect::<Vec<_>>());
            let step = |i: usize| match batch.iter().position(|x| *x == i) {
                Some(j) => Move::new(&[0, 1, 2, 4, 5], [pa[i], shown[i], rest(j), batch_rows[j].k, cores[i], po[i]]),
                None => Move::new(&[0, 2], [pa[i], shown[i], Z, Z, Z, po[i]]),
            };
            let (walk, ends) = ((batch[0]..top).rev().map(step).collect(), [true, false, top < n, last, false, !last, false]);
            let picks = [pa[top], if top < n { net.h2(SPILL, &po[top], &po[n]) } else { pa[top] }];
            node = self.rj(
                &node,
                (id != JN).then_some(&leaf),
                picks,
                &Pay { id, x: Z, debt: None, rows: leaf.y, machine: vec![], walk, out: po[n], left: po[top], ends },
            );
            top = batch[0];
        }
        node
    }
    /// The block proof of an aggregate that this host has just made.
    pub fn seal(&mut self, f: &Form<P>) -> Form<P> {
        Form { node: self.base.wrap(65, &f.node), ..f.clone() }
    }
    /// One payment into a block.
    pub fn to_block(&mut self, lifts: &dyn Lifts, a: &Anchor, f: &Form<P>) -> Form<P> {
        let n = self.settle(f);
        let node = self.rl(lifts, a, &n, |_| ());
        self.seal(&Form { bodies: f.bodies.clone(), node, row: None })
    }
}
