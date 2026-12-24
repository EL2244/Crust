//! Stamps, and the sequences of steps that pay, merge, cut, lift, rerandomize and make a block proof.

use crate::bundle::{Body, Plan};
use crate::cache::{self, Cache};
use crate::chain::{Anchor, Chain, Pack};
use crate::keys::{Account, Approval, HostKey};
use crate::net::{tag, Net};
use crate::witness::{self as wt, Auth, Book, Check, Count, Kid, Witness, MV_PICKS};
use crate::{cmp, num2, Path, W, Z};
use inner::EpochTree;
use std::collections::HashSet;
use std::rc::Rc;

/// The proof system: one step makes the object of a circuit from its children and the application's witness.
pub trait Prover {
    type Object;
    fn step(&mut self, children: &[&Self::Object], wit: &Witness) -> Self::Object;
    /// The accumulator and the proof, as sent.
    fn bytes(&self, o: &Self::Object) -> Vec<u8>;
}

/// An object with the opening of its output.
pub struct Node<O> {
    pub id: usize,
    pub y: W,
    pub anchor: W,
    pub object: Rc<O>,
}
impl<O> Clone for Node<O> {
    fn clone(&self) -> Self {
        Node { object: self.object.clone(), ..*self }
    }
}
/// Bodies in the order of their txids, under one proof.
pub struct Stamp<O> {
    pub bodies: Vec<Body>,
    pub node: Node<O>,
}
impl<O> Clone for Stamp<O> {
    fn clone(&self) -> Self {
        Stamp { bodies: self.bodies.clone(), node: self.node.clone() }
    }
}

/// The id that Check expects: `seal` in a block, and otherwise `rl` for one bundle and `mv` for more.
pub fn expected_id(bodies: usize, block: bool) -> usize {
    match (block, bodies) {
        (true, _) => 65,
        (false, 1) => 11,
        _ => 7,
    }
}
/// The tree word of a list of bodies, and each body's word.
pub fn statement(net: &Net, book: &mut Book, bodies: &[Body]) -> (W, Vec<W>) {
    let words: Vec<W> = bodies.iter().map(|b| book.join(net, &b.words(net))).collect();
    (if words.len() == 1 { words[0] } else { book.chain(net, Z, &words) }, words)
}
/// The output that a validator demands, if the statement is well formed.
pub fn root(net: &Net, bundles: &[Vec<W>], anchor: &W) -> Option<W> {
    let (mut seen, mut book) = (HashSet::from([Z]), Book::default());
    let formed = bundles.iter().all(|b| !b.is_empty() && b.len() % 2 == 0) && bundles.iter().flatten().all(|w| seen.insert(*w));
    let words: Vec<W> = bundles.iter().map(|b| book.join(net, b)).collect();
    let y = if words.len() == 1 { words[0] } else { book.chain(net, Z, &words) };
    (formed && *anchor != Z && (1..=4095).contains(&bundles.len())).then(|| net.item(&y, anchor))
}

/// Where lifts come from. A fixture with a single anchor needs none.
pub trait Lifts {
    fn lift(&self, net: &Net, low: &W, high: &W) -> Option<Path>;
}
impl Lifts for Chain {
    fn lift(&self, net: &Net, low: &W, high: &W) -> Option<Path> {
        Chain::lift(self, net, self.height_of(low)?, self.height_of(high)?)
    }
}

/// A wallet's host, a merger or a block prover.
pub struct Host<'a, P: Prover> {
    pub net: &'a Net,
    pub prover: P,
    pub book: Book,
    /// A signature under a throwaway key, for idle checks.
    idle: (HostKey<'a>, Approval),
    pub steps: Vec<usize>,
}
type N<P> = Node<<P as Prover>::Object>;
type S<P> = Stamp<<P as Prover>::Object>;

impl<'a, P: Prover> Host<'a, P> {
    pub fn new(net: &'a Net, prover: P) -> Self {
        let key = HostKey::new(net, &Z);
        let approval = key.sign(Z);
        Host { net, prover, book: Book::default(), idle: (key, approval), steps: vec![] }
    }
    pub fn step(&mut self, kids: &[&P::Object], wit: &Witness, y: W, anchor: W) -> N<P> {
        self.steps.push(wit.id);
        Node { id: wit.id, y, anchor, object: Rc::new(self.prover.step(kids, wit)) }
    }
    pub fn kid(&self, lifts: &dyn Lifts, n: &N<P>, a: &Anchor) -> Option<Kid> {
        let lift = if n.anchor == a.word || n.anchor == Z { None } else { Some(lifts.lift(self.net, &n.anchor, &a.word)?) };
        Some(Kid { y: n.y, anchor: n.anchor, lift })
    }
    pub fn mg(&mut self, lifts: &dyn Lifts, a: &Anchor, l: &N<P>, r: &N<P>) -> Option<N<P>> {
        let kids = [self.kid(lifts, l, a)?, self.kid(lifts, r, a)?];
        let (wit, y) = wt::mg(self.net, &mut self.book, a, [&kids[0], &kids[1]], true);
        Some(self.step(&[&l.object, &r.object], &wit, y, a.word))
    }
    /// The full join of nodes, by `mg`.
    pub fn join(&mut self, lifts: &dyn Lifts, a: &Anchor, mut l: Vec<N<P>>) -> Option<N<P>> {
        while l.len() > 1 {
            l = l
                .chunks(2)
                .map(|p| if p.len() == 2 { self.mg(lifts, a, &p[0], &p[1]) } else { Some(p[0].clone()) })
                .collect::<Option<_>>()?;
        }
        l.pop()
    }
    /// `rl` with an idle check: passes on the word y, picked in the child.
    pub fn pass(&mut self, lifts: &dyn Lifts, a: &Anchor, n: &N<P>, y: W) -> Option<N<P>> {
        let (k, policy) = (self.kid(lifts, n, a)?, &self.idle.0.account.policy);
        let check = Check { active: false, policy, approval: &self.idle.1 };
        let (wit, y) = wt::rl(self.net, &mut self.book, a, &k, None, policy, check, &[y], &[])?;
        Some(self.step(&[&n.object], &wit, y, a.word))
    }
    pub fn mv(&mut self, lifts: &dyn Lifts, a: &Anchor, n: &N<P>, lists: [&[W]; 3], target: &[W]) -> Option<N<P>> {
        let k = self.kid(lifts, n, a)?;
        let (wit, y) = wt::mv(self.net, &mut self.book, a, &k, lists[0], lists[1], lists[2], target)?;
        Some(self.step(&[&n.object], &wit, y, a.word))
    }
    /// The chain of `target` from the chain x and, if given, a second chain or (with the flag) a single word.
    /// What one `mv` cannot reach is done from the end: the tail, what is left of each chain, the head from these, and the tail appended.
    fn edit(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        x: (&N<P>, &[W]),
        y: Option<(&N<P>, &[W], bool)>,
        target: &[W],
    ) -> Option<N<P>> {
        let child = if let Some(y) = y { self.mg(lifts, a, x.0, y.0)? } else { x.0.clone() };
        let (second, single) = y.map_or((&[][..], false), |y| (y.1, y.2));
        let lists = if single { [x.1, &[], second] } else { [x.1, second, &[]] };
        if let Some(n) = self.mv(lifts, a, &child, lists, target) {
            return Some(n);
        }
        let [i, j, t] = wt::unwind(self.net, x.1, second, target)?;
        let tail = if t < target.len() { Some(self.mv(lifts, a, &child, lists, &target[t..])?) } else { None };
        // The second list is kept if the head needs a word that the first lacks.
        let left: HashSet<&W> = x.1[..i].iter().collect();
        let both = !target[..t].iter().all(|w| left.contains(w));
        let mut rest = vec![];
        for (n, l, k, single) in
            [(x.0, x.1, i, false)].into_iter().chain(y.filter(|_| both).map(|y| (y.0, y.1, j, y.2))).filter(|r| r.2 > 0)
        {
            rest.push((if k == l.len() { n.clone() } else { self.mv(lifts, a, n, [l, &[], &[]], &l[..k])? }, &l[..k], single));
        }
        let head = self.edit(lifts, a, (&rest[0].0, rest[0].1), rest.get(1).map(|r| (&r.0, r.1, r.2)), &target[..t])?;
        match tail {
            Some(tail) => self.edit(lifts, a, (&head, &target[..t]), Some((&tail, &target[t..], false)), target),
            None => Some(head),
        }
    }
    /// A step that repeats its child's output: `dn`, `imp` or `seal`.
    pub fn wrap(&mut self, id: usize, n: &N<P>) -> N<P> {
        let wit = Witness::new(id, self.net.item(&n.y, &n.anchor), vec![]);
        self.step(&[&n.object], &wit, n.y, n.anchor)
    }

    /// Before approval: V for each group, joined in runs of 16. `path` gives a spent note's path under the anchor.
    /// With a cache, and the lift of its anchor, the steps are `val`.
    pub fn prove_value(
        &mut self,
        plan: &Plan,
        body: &Body,
        a: &Anchor,
        path: &dyn Fn(&W) -> Option<Path>,
        epochs: &[EpochTree],
        cache: Option<(&Cache, &P::Object, Option<Path>)>,
    ) -> Option<Vec<N<P>>> {
        let net = self.net;
        let mut groups = vec![];
        for (k, g) in plan.groups.iter().enumerate() {
            let spent = |p: &crate::bundle::Pos| {
                if let crate::bundle::Act::Spend { note, .. } = &p.act {
                    path(&note.cm(net)).map(Some)
                } else {
                    Some(None)
                }
            };
            let paths: Vec<Option<Path>> = g.pos.iter().map(spent).collect::<Option<_>>()?;
            let d = body.vpub(net, k).digest(net);
            groups.push(match &cache {
                None => self.step(&[], &wt::pay(net, plan, body, k, a, &paths, epochs)?, d, a.word),
                Some((c, o, lift)) => self.step(&[o], &cache::val(net, plan, body, k, a, &paths, c, lift.clone())?, d, a.word),
            });
        }
        groups.chunks(net.sizes.rl).map(|c| self.join(&NoLifts, a, c.to_vec())).collect()
    }
    /// All approvals but the last, counted by `null` and `sgx`.
    pub fn count(&mut self, acct: &Account, approvals: &[Approval]) -> (N<P>, Count) {
        let (net, policy) = (self.net, &acct.policy);
        let check = |i: usize| Check { active: i < approvals.len(), policy, approval: &approvals[i.min(approvals.len() - 1)] };
        let (wit, mut c) = wt::null(net, approvals[0].msg, policy, [check(0), check(1)], true);
        let mut n = self.step(&[], &wit, c.word(net), Z);
        for i in 2..approvals.len() {
            let (wit, next) = wt::sgx(net, c, policy, check(i));
            (n, c) = (self.step(&[&n.object], &wit, next.word(net), Z), next);
        }
        (n, c)
    }
    /// After approval: S for each group. `value` is from `prove_value`, and the first t of `approvals` are used.
    pub fn release(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        acct: &Account,
        plan: &Plan,
        body: &Body,
        value: &[N<P>],
        approvals: &[Approval],
    ) -> Option<S<P>> {
        let net = self.net;
        let (last, early) = approvals.get(..acct.policy.t as usize)?.split_last()?;
        let counted = (!early.is_empty()).then(|| self.count(acct, early));
        let words = body.words(net);
        let mut runs = vec![];
        for (i, v) in value.iter().enumerate() {
            let groups = net.sizes.rl * i..plan.groups.len().min(net.sizes.rl * (i + 1));
            let child = if let Some(c) = &counted { self.mg(lifts, a, v, &c.0)? } else { v.clone() };
            let leaves: Vec<W> = groups.clone().map(|k| words[2 * k]).collect();
            let auths: Vec<Auth> = groups.map(|k| Auth::new(net, plan, k)).collect();
            let (k, check) = (self.kid(lifts, &child, a)?, Check { active: true, policy: &acct.policy, approval: last });
            let (wit, y) =
                wt::rl(net, &mut self.book, a, &k, counted.as_ref().map(|c| c.1), &acct.policy, check, &leaves, &auths)?;
            runs.push(self.step(&[&child.object], &wit, y, a.word));
        }
        let mut node = self.join(lifts, a, runs)?;
        if node.id != 11 {
            node = self.pass(lifts, a, &node.clone(), node.y)?;
        }
        Some(Stamp { bodies: vec![body.clone()], node })
    }
    /// The message that a plan's account signs.
    pub fn message(&self, plan: &Plan) -> W {
        self.net.h2(tag::MSG, &plan.head.txid(self.net), &num2(0, plan.groups.len() as u64))
    }
    fn words(&mut self, bodies: &[Body]) -> Vec<W> {
        statement(self.net, &mut self.book, bodies).1
    }
    fn union(&self, stamps: &[&S<P>]) -> Vec<Body> {
        let mut all: Vec<(W, &Body)> = stamps.iter().flat_map(|s| &s.bodies).map(|b| (b.head.txid(self.net), b)).collect();
        all.sort_by(|x, y| cmp(&x.0, &y.0));
        all.dedup_by(|x, y| x.0 == y.0);
        all.into_iter().map(|x| x.1.clone()).collect()
    }
    /// Keeps the bodies that `keep` selects, under the anchor a. Keeping all of them lifts or rerandomizes.
    pub fn cut(&mut self, lifts: &dyn Lifts, a: &Anchor, s: &S<P>, keep: impl Fn(&Body) -> bool) -> Option<S<P>> {
        let bodies: Vec<Body> = s.bodies.iter().filter(|b| keep(b)).cloned().collect();
        let (old, new) = (self.words(&s.bodies), self.words(&bodies));
        let node = match new[..] {
            [] => return None,
            [y] => match self.pass(lifts, a, &s.node, y) {
                Some(n) => n,
                None => {
                    let up = self.edit(lifts, a, (&s.node, &old), None, &new)?;
                    self.pass(lifts, a, &up, y)?
                }
            },
            _ => self.edit(lifts, a, (&s.node, &old), None, &new)?,
        };
        Some(Stamp { bodies, node })
    }
    /// The sorted union of two stamps: `mg`, then `mv`.
    pub fn merge(&mut self, lifts: &dyn Lifts, a: &Anchor, s: &S<P>, t: &S<P>) -> Option<S<P>> {
        let bodies = self.union(&[s, t]);
        let (s, t) = if s.bodies.len() < t.bodies.len() { (t, s) } else { (s, t) };
        let (x, y, target) = (self.words(&s.bodies), self.words(&t.bodies), self.words(&bodies));
        let node = if x.len() > 1 {
            self.edit(lifts, a, (&s.node, &x), Some((&t.node, &y, y.len() == 1 && t.node.id != 19)), &target)?
        } else if target.len() == 1 {
            self.pass(lifts, a, &s.node, target[0])?
        } else {
            let both = self.mg(lifts, a, &s.node, &t.node)?;
            self.mv(lifts, a, &both, [&[], &[], &target], &target)?
        };
        Some(Stamp { bodies, node })
    }
    /// Up to 16 single payments: a join by `mg`, and one `mv`.
    pub fn gather(&mut self, lifts: &dyn Lifts, a: &Anchor, stamps: &[&S<P>]) -> Option<S<P>> {
        let bodies = self.union(stamps);
        let target = self.words(&bodies);
        (2..=MV_PICKS).contains(&target.len()).then_some(())?;
        let all = self.join(lifts, a, stamps.iter().map(|s| s.node.clone()).collect())?;
        Some(Stamp { node: self.mv(lifts, a, &all, [&[], &[], &target], &target)?, bodies })
    }
    /// One pass through the wide circuits and back to the mergeable shape: the chain of `target` from these stamps.
    pub fn wide_pass(&mut self, lifts: &dyn Lifts, a: &Anchor, stamps: &[&S<P>], target: &[W]) -> Option<N<P>> {
        let (net, n) = (self.net, self.net.sizes);
        let direct = stamps.len() <= n.wr && stamps.len() == target.len();
        let mut level = vec![];
        for c in stamps.chunks(n.wr) {
            let kids: Vec<Kid> = c.iter().map(|s| self.kid(lifts, &s.node, a)).collect::<Option<_>>()?;
            let (wit, y) = wt::wr(net, &mut self.book, a, &kids, direct);
            let objects: Vec<&P::Object> = (0..n.wr).map(|i| &*c.get(i).unwrap_or(&c[0]).node.object).collect();
            level.push(self.step(&objects, &wit, y, a.word));
        }
        let mut top = level[0].clone();
        if !direct {
            let kids: Vec<Kid> = level.iter().map(|x| self.kid(lifts, x, a)).collect::<Option<_>>()?;
            let (wit, y) = wt::wc(net, &mut self.book, a, &kids, target)?;
            let objects: Vec<&P::Object> = (0..n.wc).map(|i| &*level.get(i).unwrap_or(&level[0]).object).collect();
            top = self.step(&objects, &wit, y, a.word);
        }
        let mid = self.wrap(18, &top);
        Some(self.wrap(19, &mid))
    }
    /// Many stamps through the wide circuits. The results of several passes are appended by `mg` and `mv`.
    pub fn merge_wide(&mut self, lifts: &dyn Lifts, a: &Anchor, stamps: &[&S<P>]) -> Option<S<P>> {
        let net = self.net;
        let mut sorted = stamps.to_vec();
        sorted.sort_by_cached_key(|s| s.bodies[0].head.txid(net).into_iter().rev().collect::<Vec<_>>());
        let mut all: Option<S<P>> = None;
        let passes = sorted.len().div_ceil(net.sizes.wr * net.sizes.wc);
        for c in sorted.chunks(net.sizes.wr * net.sizes.wc) {
            let bodies = self.union(c);
            let target = self.words(&bodies);
            let part = Stamp { node: self.wide_pass(lifts, a, c, &target)?, bodies };
            all = Some(match all {
                Some(s) => self.merge(lifts, a, &s, &part)?,
                None if passes == 1 => self.cut(lifts, a, &part, |_| true)?,
                None => part,
            });
        }
        all
    }
    /// The block proof of a stamp that this host has just made or rerandomized.
    pub fn seal(&mut self, s: &S<P>) -> S<P> {
        Stamp { bodies: s.bodies.clone(), node: self.wrap(65, &s.node) }
    }
    pub fn pack(&self, chain: &Chain, s: &S<P>) -> Pack {
        Pack {
            bodies: s.bodies.clone(),
            anchor: chain.height_of(&s.node.anchor).expect("an anchor of the chain"),
            evidence: self.prover.bytes(&s.node.object),
        }
    }
}

pub struct NoLifts;
impl Lifts for NoLifts {
    fn lift(&self, _: &Net, _: &W, _: &W) -> Option<Path> {
        None
    }
}
