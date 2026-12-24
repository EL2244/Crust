//! The validator's rules on the shielded pool (sections 9, 12 and 13), and an archive that gives paths, lifts and epoch trees.

use crate::bundle::{Body, Mint};
use crate::net::{tag, Log, Net, C, MAX, MAX_BYTES, MAX_GROUPS, MAX_STAMPS};
use crate::{cmp, num, wire, Path, W, Z};
use inner::EpochTree;
use std::collections::{HashMap, HashSet};

/// An anchor with its opening.
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct Anchor {
    pub word: W,
    pub e: u64,
    pub rt: W,
    pub hist: W,
    pub span: W,
}
impl Anchor {
    pub fn new(net: &Net, e: u64, rt: W, hist: W, span: W) -> Anchor {
        Anchor { word: net.h(tag::ANCHOR, &[num(e), rt, hist, span]), e, rt, hist, span }
    }
}

/// Bodies under one anchor, named by its chain length, with their proof.
#[derive(Clone, PartialEq, Debug)]
pub struct Pack {
    pub bodies: Vec<Body>,
    pub anchor: u64,
    pub evidence: Vec<u8>,
}
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Block {
    pub packs: Vec<Pack>,
    pub mints: Vec<Mint>,
}

/// A chain with all that a scanning wallet derives from it. The transparent pool is reduced to single-use ids and a counter.
pub struct Chain {
    pub anchors: Vec<Anchor>,
    by_word: HashMap<W, u64>,
    roots: Log,
    /// The anchors of each epoch.
    spans: Vec<Log>,
    leaves: HashMap<u64, Vec<W>>,
    place: HashMap<W, (u64, usize)>,
    /// The stored words of each epoch of blocks.
    stored: Vec<HashSet<W>>,
    pub epochs: Vec<EpochTree>,
    last_record: W,
    hist: W,
    ids: HashSet<W>,
    pub pool: i128,
}

impl Chain {
    pub fn genesis(net: &Net) -> Chain {
        let a = Anchor::new(net, 0, Z, Z, Z);
        let mut span = Log::new(tag::SPAN);
        span.push(net, a.word);
        Chain {
            anchors: vec![a],
            by_word: HashMap::from([(a.word, 0)]),
            roots: Log::new(tag::NODE),
            spans: vec![span],
            leaves: HashMap::new(),
            place: HashMap::new(),
            stored: vec![HashSet::new()],
            epochs: vec![],
            last_record: Z,
            hist: Z,
            ids: HashSet::new(),
            pool: 0,
        }
    }
    /// The number of blocks.
    pub fn len(&self) -> u64 {
        self.anchors.len() as u64 - 1
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn tip(&self) -> Anchor {
        *self.anchors.last().unwrap()
    }
    pub fn height_of(&self, anchor: &W) -> Option<u64> {
        self.by_word.get(anchor).copied()
    }
    /// The anchor of length l, if validators still hold it.
    pub fn held(&self, net: &Net, l: u64) -> Option<Anchor> {
        self.anchors.get(l as usize).copied().filter(|a| self.len() <= net.expiry(a.e))
    }
    fn is_stored(&self, e: u64, w: &W) -> bool {
        self.stored.get(e as usize).is_some_and(|s| s.contains(w))
    }
    /// All rules but the proofs and the header. The error names the check that fails.
    pub fn check(&self, net: &Net, b: &Block) -> Result<(), &'static str> {
        let need = |ok: bool, name| if ok { Ok(()) } else { Err(name) };
        let t = self.len();
        let ids: Vec<Vec<W>> = b.packs.iter().map(|p| p.bodies.iter().map(|y| y.head.txid(net)).collect()).collect();
        let rises = |l: &[W]| l.windows(2).all(|p| cmp(&p[0], &p[1]).is_lt());
        need(b.packs.iter().all(|p| !p.bodies.is_empty() && self.held(net, p.anchor).is_some()), "anchor")?;
        let evidence = b.packs.iter().map(|p| p.evidence.len()).sum::<usize>();
        need(evidence <= MAX_BYTES && wire::block_len(b) - evidence <= MAX_BYTES, "size")?;
        need(ids.iter().all(|l| rises(l)) && rises(&ids.iter().map(|l| l[0]).collect::<Vec<_>>()), "sorted")?;
        need(b.mints.iter().all(|m| m.v <= MAX), "mint")?;
        let (mut used, mut pool) = (HashSet::new(), self.pool);
        let mut once = |id: &W| !self.ids.contains(id) && used.insert(*id);
        for y in b.packs.iter().flat_map(|p| &p.bodies) {
            need(y.head.coin == Z || once(&y.head.coin), "lnOnce")?;
            need(y.head.vbal >= 0 || y.head.coin != Z, "lnFund")?;
            pool -= y.head.vbal as i128 + y.fee as i128;
            need(pool >= 0, "lnPool")?;
        }
        let leaves = b.packs.iter().flat_map(|p| &p.bodies).map(|y| y.pairs.len() + 1).sum::<usize>() + b.mints.len();
        need(t + 1 < 1 << net.d_h && leaves <= net.room, "room")?;
        for (y, l) in b.packs.iter().flat_map(|p| p.bodies.iter().map(|y| (y, p.anchor))) {
            let h = &y.head;
            let sizes = y.pairs.len() as u64 == h.n && h.cells.len() == (h.n as usize).div_ceil(C) && h.memo.len() < 65536;
            need(0 < h.n && h.n <= net.max_n && sizes, "count")?;
            let mut seen = HashSet::from([y.cm_chg]);
            need(y.pairs.iter().all(|p| seen.insert(p.0) && seen.insert(p.1)), "nodup")?;
            need(h.vbal.unsigned_abs() <= MAX, "vbal")?;
            need(h.branch == net.branch, "branch")?;
            need(h.till == 0 || t <= h.till && h.till < 1 << 32, "expiry")?;
            need(t <= net.expiry(y.x), "age")?;
            need(y.x <= net.ep(l), "idx")?;
        }
        let (now, mut new) = (t >> net.lg_e, HashSet::new());
        for (x, p) in b.packs.iter().flat_map(|p| &p.bodies).flat_map(|y| y.pairs.iter().map(|p| (y.x, p))) {
            let current = x == now;
            need(!(self.is_stored(x, &p.0) || current && new.contains(&p.0)), "p0")?;
            need(current || !(self.is_stored(now, &p.1) || new.contains(&p.1)), "p1")?;
            new.insert(if current { p.0 } else { p.1 });
        }
        b.mints.iter().try_for_each(|m| need(m.id != Z && once(&m.id), "lnOnce"))?;
        let groups = |p: &Pack| p.bodies.iter().map(|y| y.head.cells.len()).sum::<usize>();
        need(b.packs.len() <= MAX_STAMPS && b.packs.iter().all(|p| groups(p) <= MAX_GROUPS), "85")
    }
    /// Appends a block that passed `check`.
    pub fn push(&mut self, net: &Net, b: &Block) {
        let t = self.len();
        let now = t >> net.lg_e;
        let mut leaves = vec![];
        for y in b.packs.iter().flat_map(|p| &p.bodies) {
            self.stored[now as usize].extend(y.pairs.iter().map(|p| if y.x == now { p.0 } else { p.1 }));
            leaves.extend(y.leaves());
            self.pool -= y.head.vbal as i128 + y.fee as i128;
            self.ids.insert(y.head.coin);
        }
        self.ids.remove(&Z);
        for m in &b.mints {
            leaves.push(m.cm(net));
            self.pool += m.v as i128;
            self.ids.insert(m.id);
        }
        self.roots.push(net, net.root(tag::NODE, net.d_i, &leaves));
        if !leaves.is_empty() {
            self.place.extend(leaves.iter().enumerate().map(|(i, w)| (*w, (t, i))));
            self.leaves.insert(t, leaves);
        }
        if now > 0 && t % net.epoch_len() == net.lag / 2 {
            let words = self.stored[now as usize - 1].iter().copied().collect();
            let e = EpochTree::new(&net.chid, now - 1, words, self.last_record);
            self.last_record = e.record;
            self.epochs.push(e);
        }
        if net.turn(t) {
            self.hist = self.last_record;
            self.spans.push(Log::new(tag::SPAN));
        }
        if (t + 1) % net.epoch_len() == 0 {
            self.stored.push(HashSet::new());
        }
        let e = net.ep(t + 1);
        let (before, within) = self.span_roots(net, e, self.spans[e as usize].len());
        let a =
            Anchor::new(net, e, self.roots.root(net, t as usize + 1, net.d_h), self.hist, net.h2(tag::SPAN, &before, &within));
        self.spans[e as usize].push(net, a.word);
        self.by_word.insert(a.word, t + 1);
        self.anchors.push(a);
    }
    pub fn push_empty(&mut self, net: &Net, n: u64) {
        (0..n).for_each(|_| self.push(net, &Block::default()));
    }
    /// The roots over all anchors of epoch e - 1 and over the first n of epoch e.
    fn span_roots(&self, net: &Net, e: u64, n: usize) -> (W, W) {
        let root = |s: &Log, n| s.root(net, n, net.lg_e + 1);
        (
            if e == 0 { Z } else { root(&self.spans[e as usize - 1], self.spans[e as usize - 1].len()) },
            root(&self.spans[e as usize], n),
        )
    }
    /// The length of the first anchor of epoch e.
    fn first(&self, net: &Net, e: u64) -> u64 {
        if e == 0 {
            0
        } else {
            (e << net.lg_e) + net.lag + 1
        }
    }
    /// The path by which the anchor of length low lifts to that of length high, in the same epoch or the next.
    pub fn lift(&self, net: &Net, low: u64, high: u64) -> Option<Path> {
        let (a, b) = (net.ep(low), net.ep(high));
        if low >= high || b > a + 1 || high > self.len() {
            return None;
        }
        let n = (high - self.first(net, b)) as usize;
        let (before, within) = self.span_roots(net, b, n);
        let s = &self.spans[a as usize];
        let mut p = s.path(net, if a == b { n } else { s.len() }, net.lg_e + 1, (low - self.first(net, a)) as usize);
        p.push(if a == b { (true, before) } else { (false, within) });
        Some(p)
    }
    /// A chain of lifts from low to high, lowest first, with one step for each epoch crossed.
    pub fn lifts(&self, net: &Net, mut low: u64, high: u64) -> Vec<(Anchor, Path)> {
        let mut steps = vec![];
        while low < high {
            let next = if net.ep(high) <= net.ep(low) + 1 { high } else { self.first(net, net.ep(low) + 1) };
            steps.push((self.anchors[next as usize], self.lift(net, low, next).unwrap()));
            low = next;
        }
        steps
    }
    /// The path of a leaf under the anchor of length l.
    pub fn path(&self, net: &Net, cm: &W, l: u64) -> Option<Path> {
        let (t, i) = self.place.get(cm).copied().filter(|p| p.0 < l)?;
        let mut p = net.path(tag::NODE, net.d_i, &self.leaves[&t], i);
        p.extend(self.roots.path(net, l as usize, net.d_h, t as usize));
        Some(p)
    }
    /// Whether a mined bundle has shown a nullifier under ka, for a note born in epoch b.
    pub fn spent(&self, net: &Net, ka: &W, b: u64) -> bool {
        (b..self.stored.len() as u64).any(|e| self.is_stored(e, &net.fin(ka, e)))
    }
}
