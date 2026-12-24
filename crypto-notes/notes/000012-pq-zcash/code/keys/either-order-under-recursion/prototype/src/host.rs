//! The sequences of proofs that pay, lift, merge and make a block proof, and the validator.
use crate::body::*;
use crate::registry::*;
use crate::relations::{self as rel, tag, Step};
use crate::wallet::Plan;
use crate::witness as w;
use circuits::host::Timed;
use ledger::chain::{Anchor, Chain};
use ledger::keys::Policy;
use ledger::net::Net;
use ledger::stamp::{self, Lifts, Node, Stamp};
use ledger::witness::Book;
use ledger::{cmp, word, W, Z};
use prover::node::{Object, Strings};
use ring_proofs::leaves::{self, Data, Signed};
use shifted_keys::signer::Link;
use shifted_keys::wire::verify_rows;
use std::rc::Rc;
use std::time::Instant;

type N = Node<Object>;
/// An unmerged transaction.
#[derive(Clone)]
pub struct Tx {
    pub body: Body,
    pub rows: Vec<u8>,
    pub node: N,
}
/// Bodies in the order of their ids, under one proof that covers their rows.
#[derive(Clone)]
pub struct Aggregate {
    pub bodies: Vec<Body>,
    pub node: N,
}
/// A link proof, with the seat word and the digest of each shifted key.
#[derive(Clone)]
pub struct Linked {
    pub keys: Vec<(W, W)>,
    pub proof: Rc<Object>,
}

impl System<'_> {
    fn accepts(&self, id: u64, y: &W, anchor: &W, evidence: &[u8], rings: bool) -> bool {
        let p = &self.base.proofs;
        let (s, n) = (p.frames.spec(id), p.frames.acc_words(id));
        *anchor != Z && evidence.len() == 8 * (n + self.lengths[(id == SEAL) as usize]) && {
            let w = prover::hash::words_from(evidence);
            let a = Object { id, rank: s.rank, out: self.net.item(y, anchor), acc: w[..n].to_vec(), proof: w[n..].to_vec() };
            if rings {
                p.check(&a)
            } else {
                p.frames.check_master(&p.key, &a, &mut *prover::node::Provers::oracle(p))
            }
        }
    }
    /// The rows on phi, if they verify and their keys hash to the extra word of group 0.
    pub fn rows(&self, body: &Body, rows: &[u8], phi: &W) -> Option<Vec<Signed>> {
        let seen = verify_rows(&self.ring.p, rows, 2, &b32(phi))?;
        (self.net.h2(tag::KEYS, &word(&seen[0].0), &word(&seen[1].0)) == body.extra()[0]).then_some(())?;
        let bw = rows[..32].try_into().ok();
        Some(seen.into_iter().enumerate().map(|(n, (kd, s))| Signed { s, kd, phi: b32(phi), bw, n: n as u8 }).collect())
    }
    /// Check for an unmerged transaction.
    pub fn check_tx(&self, v: Validator, body: &Body, rows: &[u8], anchor: &W, evidence: &[u8]) -> bool {
        body.formed(v.zeros)
            && distinct(body.words(self.net).into_iter())
            && self.rows(body, rows, &v.phi.unwrap_or_else(|| body.phi(self.net))).is_some()
            && self.accepts(LINK_STEP, &body.core(self.net, &mut Book::default()), anchor, evidence, v.rings)
    }
    /// Check for an aggregate or a block.
    pub fn check(&self, v: Validator, bodies: &[Body], anchor: &W, block: bool, evidence: &[u8]) -> bool {
        let (net, mut book) = (self.net, Book::default());
        (1..4096).contains(&bodies.len())
            && bodies.iter().all(|b| b.formed(v.zeros))
            && distinct(bodies.iter().flat_map(|b| b.words(net).into_iter().chain([b.row_fact(net)])))
            && {
                let mut l = list(net, &mut book, bodies);
                if let Some(phi) = v.phi {
                    l[1] = net.h2(tag::ROW_FACT, &bodies[0].extra()[0], &phi);
                }
                self.accepts(if block { SEAL } else { MV }, &book.chain(net, Z, &l), anchor, evidence, v.rings)
            }
    }
}
/// The validator is `Validator::SOUND`. The others are controls.
#[derive(Clone, Copy)]
pub struct Validator {
    /// requires the zeros
    pub zeros: bool,
    /// evaluates the ring matrices
    pub rings: bool,
    /// takes this word from the sender of the first body
    pub phi: Option<W>,
}
impl Validator {
    pub const SOUND: Validator = Validator { zeros: true, rings: true, phi: None };
}

/// A wallet's host, a merger or a block prover.
pub struct Host<'a> {
    pub sys: &'a System<'a>,
    pub base: stamp::Host<'a, Timed<'a>>,
    /// A link proof for throw-away keys, which idle linking steps take.
    pub spare: Option<Linked>,
}
impl<'a> Host<'a> {
    pub fn new(sys: &'a System<'a>) -> Host<'a> {
        Host { sys, base: stamp::Host::new(sys.net, Timed { system: &sys.base, times: vec![] }), spare: None }
    }
    fn net(&self) -> &'a Net {
        self.sys.net
    }
    fn timed<T>(&mut self, id: u64, f: impl FnOnce() -> T) -> T {
        let t = Instant::now();
        let r = f();
        self.base.prover.times.push((id as usize, t.elapsed().as_secs_f64()));
        self.base.steps.push(id as usize);
        r
    }
    fn leaf(&mut self, id: u64, data: impl FnOnce() -> Data) -> Option<Object> {
        let sys = self.sys;
        self.timed(id, || leaves::prove(&sys.base.proofs, id, &sys.ring.code(id), &data()).ok())
    }
    /// A new step, whose output is the word y at the anchor.
    pub fn step(&mut self, id: u64, kids: &[&Object], step: &Step, y: W, anchor: W) -> Option<N> {
        let (sys, strings) = (self.sys, Strings::new(&Z, None, Z));
        let o = self
            .timed(id, || sys.base.proofs.step(id, kids, &Own { net: sys.net, setting: sys.setting, step }, &strings))
            .ok()?;
        (o.out == sys.net.item(&y, &anchor)).then(|| Node { id: id as usize, y, anchor, object: Rc::new(o) })
    }

    /// The value proofs, joined in runs of 16 groups.
    pub fn value(&mut self, chain: &Chain, l: u64, plan: &Plan, body: &Body) -> Option<Vec<N>> {
        let net = self.net();
        self.base.prove_value(
            &plan.base,
            &body.base,
            &chain.anchors[l as usize],
            &|cm| chain.path(net, cm, l),
            &chain.epochs,
            None,
        )
    }
    /// The link proof.
    pub fn link(&mut self, links: &[Link]) -> Option<Linked> {
        let ring = self.sys.ring;
        let proof = Rc::new(self.leaf(LINK, || Data::links(&ring.link, &[&links[0], &links[1]]))?);
        Some(Linked { keys: links.iter().map(|l| (word(&l.lk(&ring.p)), word(&ring.p.kd(0, &l.key())))).collect(), proof })
    }
    /// The wallet's proof, from the value proofs and the link proof.
    pub fn attach(
        &mut self,
        lifts: &dyn Lifts,
        a: &Anchor,
        policy: &Policy,
        plan: &Plan,
        body: &Body,
        value: &[N],
        l: &Linked,
    ) -> Option<N> {
        let (net, words, mut runs) = (self.net(), body.words(self.net()), vec![]);
        for (v, (i, run)) in value.iter().zip(words.chunks(2 * rel::GROUPS).enumerate()) {
            let seats = plan.rows.iter().zip(&l.keys).map(|(r, k)| w::seat(net, policy, r.0, k.0, k.1)).collect();
            let leaves: Vec<W> = run.iter().step_by(2).copied().collect();
            let (kid, u) = (w::kid(a, &self.base.kid(lifts, v, a)?), self.base.book.join(net, &leaves));
            let step = Step::Link(w::link(
                net,
                policy,
                seats,
                &plan.base,
                rel::GROUPS * i,
                &leaves,
                kid,
                w::pick(&self.base.book, v.y, u)?,
            ));
            let y = self.base.book.join(net, run);
            runs.push(self.step(LINK_STEP, &[&v.object, &l.proof], &step, y, a.word)?);
        }
        let node = self.base.join(lifts, a, runs)?;
        if node.id as u64 == LINK_STEP {
            return Some(node);
        }
        self.pass(lifts, a, &node, node.y, l)
    }
    /// An idle linking step: passes on the word y, picked in the child.
    pub fn pass(&mut self, lifts: &dyn Lifts, a: &Anchor, n: &N, y: W, l: &Linked) -> Option<N> {
        let step = Step::Link(w::idle(&l.keys, w::kid(a, &self.base.kid(lifts, n, a)?), w::pick(&self.base.book, n.y, y)?));
        self.step(LINK_STEP, &[&n.object, &l.proof], &step, y, a.word)
    }
    pub fn lift(&mut self, lifts: &dyn Lifts, a: &Anchor, t: &Tx) -> Option<Tx> {
        let l = self.spare.clone()?;
        Some(Tx { node: self.pass(lifts, a, &t.node, t.node.y, &l)?, ..t.clone() })
    }

    /// The proof of rows for up to n/2 transactions, the last repeated as needed, and the opening of its output.
    fn rows(&mut self, size: usize, txs: &[&Tx]) -> Option<(Object, rel::Facts)> {
        let (sys, net, (n, id, _)) = (self.sys, self.net(), ROWS[size]);
        let all: Vec<&Tx> = (0..n / 2).map(|i| txs[i.min(txs.len() - 1)]).collect();
        let signed = txs.iter().map(|t| sys.rows(&t.body, &t.rows, &t.body.phi(net))).collect::<Option<Vec<_>>>()?;
        let rows: Vec<&Signed> = (0..n / 2).flat_map(|i| &signed[i.min(txs.len() - 1)]).collect();
        let proof = self.leaf(id, || Data::rows(&sys.ring.row, &rows))?;
        let facts: Vec<W> = all.iter().map(|t| t.body.row_fact(net)).collect();
        let public = self.base.book.join(net, &facts);
        Some((proof, rel::Facts { public, open: all.iter().map(|t| (t.body.extra()[0], t.body.phi(net))).collect() }))
    }
    /// Joins the row facts of one or two transactions to the word of n.
    fn with_rows(&mut self, lifts: &dyn Lifts, a: &Anchor, n: &N, txs: &[&Tx]) -> Option<N> {
        let ((proof, r), kid) = (self.rows(txs.len() - 1, txs)?, w::kid(a, &self.base.kid(lifts, n, a)?));
        let y = self.base.book.sn(self.sys.net, n.y, r.public);
        self.step(ROWS[txs.len() - 1].2, &[&n.object, &proof], &Step::Rows(kid, r), y, a.word)
    }
    fn union<'b>(&self, bodies: impl Iterator<Item = &'b Body>) -> Vec<Body> {
        let mut all: Vec<(W, &Body)> = bodies.map(|b| (b.base.head.txid(self.net()), b)).collect();
        all.sort_by(|x, y| cmp(&x.0, &y.0));
        all.dedup_by(|x, y| x.0 == y.0);
        all.into_iter().map(|x| x.1.clone()).collect()
    }
    fn list(&mut self, bodies: &[Body]) -> Vec<W> {
        list(self.sys.net, &mut self.base.book, bodies)
    }
    /// The first merge of one or two transactions, into an aggregate if one is given.
    pub fn merge(&mut self, lifts: &dyn Lifts, a: &Anchor, into: Option<&Aggregate>, txs: &[&Tx]) -> Option<Aggregate> {
        let (old, new) = (into.map_or(&[][..], |x| &x.bodies), self.union(txs.iter().map(|t| &t.body)));
        let bodies = self.union(old.iter().chain(&new));
        let both = self.base.join(lifts, a, txs.iter().map(|t| t.node.clone()).collect())?;
        let mut n = self.with_rows(lifts, a, &both, txs)?;
        if let Some(x) = into {
            n = self.base.mg(lifts, a, &x.node, &n)?;
        }
        let (old, new, all) = (self.list(old), self.list(&new), self.list(&bodies));
        Some(Aggregate { node: self.base.mv(lifts, a, &n, [&old, &[], &new], &all)?, bodies })
    }
    /// The union of two aggregates.
    pub fn join(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &Aggregate, y: &Aggregate) -> Option<Aggregate> {
        let bodies = self.union(x.bodies.iter().chain(&y.bodies));
        let n = self.base.mg(lifts, a, &x.node, &y.node)?;
        let (x, y, all) = (self.list(&x.bodies), self.list(&y.bodies), self.list(&bodies));
        Some(Aggregate { node: self.base.mv(lifts, a, &n, [&x, &y, &[]], &all)?, bodies })
    }
    /// Keeps the bodies that `keep` selects. Keeping all of them lifts or rerandomizes.
    pub fn cut(&mut self, lifts: &dyn Lifts, a: &Anchor, x: &Aggregate, keep: impl Fn(&Body) -> bool) -> Option<Aggregate> {
        let bodies: Vec<Body> = x.bodies.iter().filter(|b| keep(b)).cloned().collect();
        let (old, new) = (self.list(&x.bodies), self.list(&bodies));
        Some(Aggregate { node: self.base.mv(lifts, a, &x.node, [&old, &[], &[]], &new)?, bodies })
    }
    /// The row facts of up to 64 transactions, as a chain or as a tree, in the mergeable shape.
    fn batch(&mut self, txs: &[&Tx], chain: bool) -> Option<N> {
        let (net, (n, _, id)) = (self.net(), ROWS[2]);
        let proofs = txs.chunks(n / 2).map(|c| self.rows(2, c)).collect::<Option<Vec<_>>>()?;
        let all: Vec<_> = (0..BATCH).map(|i| &proofs[i.min(proofs.len() - 1)]).collect();
        let y = match chain {
            true => self.base.book.chain(net, Z, &txs.iter().map(|t| t.body.row_fact(net)).collect::<Vec<_>>()),
            false => self.base.book.join(net, &all.iter().map(|p| p.1.public).collect::<Vec<_>>()),
        };
        let keep = (0..BATCH * n / 2).map(|i| i < txs.len()).collect();
        let step = Step::Batch(rel::Batch { proofs: all.iter().map(|p| p.1.clone()).collect(), chain, keep });
        let mid = self.step(id, &all.iter().map(|p| &p.0).collect::<Vec<_>>(), &step, y, Z)?;
        Some(self.base.wrap(19, &mid))
    }
    /// Up to 504 transactions through the wide circuits. For up to 64, one wide step chains the cores, and `mv` merges
    /// that chain with the chain of row facts. For more, a second wide level picks both.
    pub fn merge_wide(&mut self, lifts: &dyn Lifts, a: &Anchor, txs: &[&Tx]) -> Option<Aggregate> {
        let (net, bodies) = (self.net(), self.union(txs.iter().map(|t| &t.body)));
        let txs: Vec<&Tx> = bodies.iter().map(|b| *txs.iter().find(|t| t.body == *b).unwrap()).collect();
        let (all, few) = (self.list(&bodies), txs.len() <= net.sizes.wr);
        let rows = txs.chunks(BATCH * ROWS[2].0 / 2).map(|c| self.batch(c, few)).collect::<Option<Vec<_>>>()?;
        let kids = txs.iter().map(|t| &t.node).chain(rows.iter().filter(|_| !few));
        let kids: Vec<_> = kids.map(|n| Stamp { bodies: vec![], node: n.clone() }).collect();
        let [cores, facts] = [0, 1].map(|i| all.iter().skip(i).step_by(2).copied().collect::<Vec<W>>());
        let top = self.base.wide_pass(lifts, a, &kids.iter().collect::<Vec<_>>(), if few { &cores } else { &all })?;
        let node = if few {
            let both = self.base.mg(lifts, a, &top, &rows[0])?;
            self.base.mv(lifts, a, &both, [&cores, &facts, &[]], &all)?
        } else {
            self.base.mv(lifts, a, &top, [&all, &[], &[]], &all)?
        };
        Some(Aggregate { bodies, node })
    }
    /// The block proof of an aggregate that this host has just made or rerandomized.
    pub fn seal(&mut self, x: &Aggregate) -> Aggregate {
        Aggregate { bodies: x.bodies.clone(), node: self.base.wrap(SEAL as usize, &x.node) }
    }
}
