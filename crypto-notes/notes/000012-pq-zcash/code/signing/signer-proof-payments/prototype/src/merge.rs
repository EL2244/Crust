//! Mergers and block provers.
use crate::host::{Host, Version};
use crate::statement::*;
use crate::witness::MERGER_SLOTS;
use ledger::chain::Anchor;
use ledger::stamp::{Lifts, Node, Prover};
use ledger::witness::{self as wt, Kid};
use ledger::{cmp, W};

/// Payments in the order of their txids, with all key proofs merged.
pub struct Merged<O> {
    pub payments: Vec<Payment>,
    pub node: Node<O>,
}
impl<O> Clone for Merged<O> {
    fn clone(&self) -> Self {
        Merged { payments: self.payments.clone(), node: self.node.clone() }
    }
}
type N<P> = Node<<P as Prover>::Object>;
type V<P> = Version<<P as Prover>::Object>;
type M<P> = Merged<<P as Prover>::Object>;

/// Riding payments that one pass through the wide circuits takes: a word pi lies up to ten steps below its merger's root,
/// and wc picks at depth 17.
pub const WIDE_PASS: usize = 320;

impl<P: Prover> Host<'_, P> {
    fn sorted<'b>(&self, v: &[&'b V<P>]) -> Vec<&'b V<P>> {
        let mut v = v.to_vec();
        v.sort_by(|x, y| cmp(&x.payment.body.head.txid(&self.s.net), &y.payment.body.head.txid(&self.s.net)));
        v
    }
    fn list(&mut self, ps: &[Payment]) -> Vec<W> {
        self.s.list(&mut self.steps.book, ps)
    }
    /// Up to ten riding payments: the merger, a join, and mv.
    pub fn gather(&mut self, lifts: &dyn Lifts, a: &Anchor, v: &[&V<P>]) -> Option<M<P>> {
        let v = self.sorted(v);
        (1..=MERGER_SLOTS).contains(&v.len()).then_some(())?;
        let payments: Vec<Payment> = v.iter().map(|x| x.payment.clone()).collect();
        let target = self.list(&payments);
        let (words, pis): (Vec<W>, Vec<W>) = target.chunks(2).map(|p| (p[0], p[1])).unzip();
        let proved = self.merger(&v.iter().map(|x| &x.rider).collect::<Vec<_>>())?;
        let all = self.steps.join(lifts, a, v.iter().map(|x| x.node.clone()).chain([proved]).collect())?;
        Some(Merged { node: self.steps.mv(lifts, a, &all, [&pis, &[], &words], &target)?, payments })
    }
    fn union(&self, lists: [&[Payment]; 2]) -> Vec<Payment> {
        let mut all: Vec<(W, &Payment)> = lists.into_iter().flatten().map(|p| (p.body.head.txid(&self.s.net), p)).collect();
        all.sort_by(|x, y| cmp(&x.0, &y.0));
        all.dedup_by(|x, y| x.0 == y.0);
        all.into_iter().map(|x| x.1.clone()).collect()
    }
    /// Two merged lists: mg, then mv. A payment that both hold under different blinded keys keeps that of the first.
    pub fn merge(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &M<P>, y: &M<P>) -> Option<M<P>> {
        let payments = self.union([&x.payments, &y.payments]);
        let (lx, ly, target) = (self.list(&x.payments), self.list(&y.payments), self.list(&payments));
        let both = self.steps.mg(lifts, a, &x.node, &y.node)?;
        Some(Merged { node: self.steps.mv(lifts, a, &both, [&lx, &ly, &[]], &target)?, payments })
    }
    /// A merged list and a riding payment: the merger, two mg, and mv.
    pub fn add(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &M<P>, v: &V<P>) -> Option<M<P>> {
        let payments = self.union([&x.payments, std::slice::from_ref(&v.payment)]);
        let (lx, ly, target) = (self.list(&x.payments), self.list(std::slice::from_ref(&v.payment)), self.list(&payments));
        let proved = self.merger(&[&v.rider])?;
        let all = self.steps.join(lifts, a, vec![v.node.clone(), proved, x.node.clone()])?;
        Some(Merged { node: self.steps.mv(lifts, a, &all, [&lx, &[], &ly], &target)?, payments })
    }
    /// Keeps some payments of a list. Keeping all lifts or rerandomizes.
    pub fn cut(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &M<P>, keep: impl Fn(&Payment) -> bool) -> Option<M<P>> {
        let payments: Vec<Payment> = x.payments.iter().filter(|p| keep(p)).cloned().collect();
        let (old, new) = (self.list(&x.payments), self.list(&payments));
        Some(Merged { node: self.steps.mv(lifts, a, &x.node, [&old, &[], &[]], &new)?, payments })
    }
    /// One payment out of a list, riding again. Whoever cuts it must have kept its key proof.
    pub fn ride(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &M<P>, rider: &KeyProof) -> Option<V<P>> {
        let one = self.cut(lifts, a, x, |p| p.u == rider.u)?;
        let y = self.list(&one.payments)[0];
        Some(Version { node: self.pass(lifts, a, &one.node, y)?, payment: one.payments[0].clone(), rider: rider.clone() })
    }
    fn wr(&mut self, lifts: &dyn Lifts, a: &Anchor, c: &[N<P>]) -> Option<N<P>> {
        let kids: Vec<Kid> = c.iter().map(|n| self.steps.kid(lifts, n, a)).collect::<Option<_>>()?;
        let (wit, y) = wt::wr(&self.s.net, &mut self.steps.book, a, &kids, false);
        let objects: Vec<&P::Object> = (0..self.s.net.sizes.wr).map(|i| &*c.get(i).unwrap_or(&c[0]).object).collect();
        Some(self.steps.step(&objects, &wit, y, a.word))
    }
    /// Up to 320 riding payments through wr, wc, dn and imp.
    fn wide_pass(&mut self, lifts: &dyn Lifts, a: &Anchor, v: &[&V<P>]) -> Option<M<P>> {
        let payments: Vec<Payment> = v.iter().map(|x| x.payment.clone()).collect();
        let target = self.list(&payments);
        let riders: Vec<&KeyProof> = v.iter().map(|x| &x.rider).collect();
        let proved: Vec<N<P>> = riders.chunks(MERGER_SLOTS).map(|c| self.merger(c)).collect::<Option<_>>()?;
        let mut nodes: Vec<N<P>> = v.iter().map(|x| x.node.clone()).collect();
        // with more than two wr, the mergers' outputs get the last one to themselves, where they lie less deep
        let apart = nodes.len() + proved.len() > 2 * self.s.net.sizes.wr;
        if !apart {
            nodes.extend(proved.iter().cloned());
        }
        let groups = nodes.chunks(self.s.net.sizes.wr).chain(apart.then_some(&proved[..]));
        let level: Vec<N<P>> = groups.map(|c| self.wr(lifts, a, c)).collect::<Option<_>>()?;
        let kids: Vec<Kid> = level.iter().map(|n| self.steps.kid(lifts, n, a)).collect::<Option<_>>()?;
        let (wit, y) = wt::wc(&self.s.net, &mut self.steps.book, a, &kids, &target)?;
        let objects: Vec<&P::Object> = (0..self.s.net.sizes.wc).map(|i| &*level.get(i).unwrap_or(&level[0]).object).collect();
        let top = self.steps.step(&objects, &wit, y, a.word);
        let mid = self.steps.wrap(18, &top);
        Some(Merged { node: self.steps.wrap(19, &mid), payments })
    }
    /// Any number of riding payments through the wide circuits. The last step is a fresh mv.
    pub fn merge_wide(&mut self, lifts: &dyn Lifts, a: &Anchor, v: &[&V<P>]) -> Option<M<P>> {
        let v = self.sorted(v);
        let size = v.len().div_ceil(v.len().div_ceil(WIDE_PASS));
        let mut passes = v.chunks(size);
        let mut all = self.wide_pass(lifts, a, passes.next()?)?;
        if passes.len() == 0 {
            return self.cut(lifts, a, &all, |_| true);
        }
        for c in passes {
            let next = self.wide_pass(lifts, a, c)?;
            all = self.merge(lifts, a, &all, &next)?;
        }
        Some(all)
    }
    /// The block proof of a list that this host has just made or rerandomized.
    pub fn seal(&mut self, x: &M<P>) -> M<P> {
        Merged { payments: x.payments.clone(), node: self.steps.wrap(65, &x.node) }
    }
}
