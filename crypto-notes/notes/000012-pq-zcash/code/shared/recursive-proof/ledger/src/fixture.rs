//! Payments from fixed seeds under made-up anchors, for timing: two inputs, a payee and change.

use crate::bundle::{Body, Note, Plan};
use crate::chain::Anchor;
use crate::keys::Approval;
use crate::net::{tag, Log, Net};
use crate::scenario::Wallet;
use crate::stamp::{Host, Lifts, Node, Prover, Stamp};
use crate::{Path, Rng, W, Z};
use inner::EpochTree;

/// Notes in block 0, the trees of the epochs since, an anchor, and a later anchor to which it lifts.
pub struct Fixture {
    pub wallet: Wallet,
    pub epochs: Vec<EpochTree>,
    pub anchor: Anchor,
    pub later: Anchor,
    leaves: Vec<W>,
    lift: Path,
    rng: Rng,
}
pub struct Payment {
    pub plan: Plan,
    pub body: Body,
    pub approval: Approval,
    pub paths: Vec<(W, Path)>,
}
impl Lifts for Fixture {
    fn lift(&self, _: &Net, low: &W, high: &W) -> Option<Path> {
        (*low == self.anchor.word && *high == self.later.word).then(|| self.lift.clone())
    }
}
impl Fixture {
    /// Notes for `payments` payments, `age` epochs old. Each epoch has `words` words.
    pub fn new(net: &Net, payments: usize, age: u64, words: usize) -> Fixture {
        let (mut rng, mut wallet) = (Rng::seeded(age), Wallet::single(net, 9));
        wallet.notes =
            (0..2 * payments).map(|_| Note { pk: wallet.addr.pk, v: 1000, psi: rng.word(), rcm: rng.word() }).collect();
        let leaves: Vec<W> = wallet.notes.iter().map(|n| n.cm(net)).collect();
        let mut epochs: Vec<EpochTree> = vec![];
        for e in 0..age {
            let prev = epochs.last().map_or(Z, |t| t.record);
            epochs.push(EpochTree::new(&net.chid, e, (0..words).map(|_| rng.word()).collect(), prev));
        }
        let (rt, hist) =
            (net.root(tag::NODE, net.d_h, &[net.root(tag::NODE, net.d_i, &leaves)]), epochs.last().map_or(Z, |t| t.record));
        let anchor = Anchor::new(net, age, rt, hist, rng.word());
        let lift: Path = (0..net.span_depth()).map(|_| (false, rng.word())).collect();
        let later = Anchor::new(net, age, rt, hist, net.climb(tag::SPAN, anchor.word, &lift));
        Fixture { wallet, epochs, anchor, later, leaves, lift, rng }
    }
    /// Anchors of the epochs after `from`, up to the fixture's own, each of which lifts to the next. Gives the first, and the lifts.
    /// The last becomes the fixture's anchor.
    pub fn history(&mut self, net: &Net, from: u64) -> (Anchor, Vec<(Anchor, Path)>) {
        let (rt, hist) = (self.anchor.rt, |e: u64| self.epochs[e as usize - 1].record);
        let first = Anchor::new(net, from, rt, hist(from), Z);
        let mut steps: Vec<(Anchor, Path)> = vec![];
        for e in from + 1..=self.anchor.e {
            let low = steps.last().map_or(first, |s| s.0).word;
            steps.push((Anchor::new(net, e, rt, hist(e), net.climb(tag::SPAN, low, &self.lift)), self.lift.clone()));
        }
        self.anchor = steps.last().unwrap().0;
        (first, steps)
    }
    /// All the payments, planned and signed.
    pub fn payments(&mut self, net: &Net) -> Vec<Payment> {
        let mut log = Log::new(tag::NODE);
        self.leaves.iter().for_each(|x| log.push(net, *x));
        let n = self.leaves.len();
        let path = |i: usize| (self.leaves[i], [log.path(net, n, net.d_i, i), vec![(false, Z); net.d_h]].concat());
        let paths: Vec<(W, Path)> = (0..n).map(path).collect();
        let pay = |p: &[(W, Path)]| {
            let (w, to) = (&mut self.wallet, self.rng.word());
            let plan = w.plan(net, &mut self.rng, 2, &[to], 1200, 1 << 31);
            let approval = w.devices[0].approve(net, w.label, &w.account, &plan).unwrap();
            Payment { body: plan.body(net, self.anchor.e, 3), plan, approval, paths: p.to_vec() }
        };
        paths.chunks(2).map(pay).collect()
    }
    pub fn before<P: Prover>(&self, h: &mut Host<P>, p: &Payment) -> Vec<Node<P::Object>> {
        let path = |cm: &W| p.paths.iter().find(|x| x.0 == *cm).map(|x| x.1.clone());
        h.prove_value(&p.plan, &p.body, &self.anchor, &path, &self.epochs, None).unwrap()
    }
    pub fn after<P: Prover>(&self, h: &mut Host<P>, p: &Payment, value: &[Node<P::Object>]) -> Stamp<P::Object> {
        h.release(self, &self.anchor, &self.wallet.account, &p.plan, &p.body, value, std::slice::from_ref(&p.approval)).unwrap()
    }
}
