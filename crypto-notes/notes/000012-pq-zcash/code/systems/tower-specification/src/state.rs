//! The validator's pruned state, the consensus rules on it, and undo (Sections 9, 12 and 13).
use crate::bundle::*;
use crate::checks::*;
use crate::history::EpochTree;
use crate::net::{tag, Net};
use crate::tree::{root, Frontier};
use crate::word::*;
use std::collections::VecDeque;
use std::sync::Arc;

/// The contents of an anchor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Anchor {
    pub len: u64,
    pub rt: W,
    pub hist: W,
    pub span: W,
    pub word: W,
}

/// Stored words of one date, in the order stored.
#[derive(Clone, Default)]
pub struct Dated {
    list: Vec<W>,
    set: WordSet,
}

impl Dated {
    pub fn contains(&self, x: &W) -> bool {
        self.set.contains(x)
    }
    fn insert(&mut self, x: W) {
        self.list.push(x);
        self.set.insert(x);
    }
    fn truncate(&mut self, n: usize) {
        for x in self.list.drain(n..).collect::<Vec<W>>() {
            self.set.remove(&x);
        }
    }
    pub fn words(&self) -> &[W] {
        &self.list
    }
}

/// The records: under the next tree, newest, and in force.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Records {
    base: W,
    last: W,
    cur: W,
}

#[derive(Clone)]
pub struct State {
    /// The number of blocks.
    pub n: u64,
    notes: Frontier,
    span: Frontier,
    /// Held anchors, oldest first, of consecutive lengths up to n.
    pub anchors: VecDeque<Anchor>,
    /// Before block t of epoch T: the words dated T - 1, T and T + 1.
    pub window: [Dated; 3],
    records: Records,
}

/// What undoes one block.
pub struct Undo {
    notes: Frontier,
    span: Frontier,
    dropped_anchors: Vec<Anchor>,
    dropped_words: Option<Dated>,
    sizes: [usize; 3],
    records: Records,
}

/// What a block adds, for those who keep more than the state.
pub struct Applied {
    pub undo: Undo,
    pub leaves: Vec<W>,
    pub root: W,
    pub closed: Option<Arc<EpochTree>>,
}

impl State {
    pub fn genesis(net: &Net) -> Self {
        let word = net.anchor(0, ZERO, ZERO, ZERO);
        let mut span = Frontier::new(net.p.lg_e as usize + 1);
        span.0.push(Some(ZERO));
        span.push(net, tag::SPAN, word);
        let first = Anchor { len: 0, rt: ZERO, hist: ZERO, span: ZERO, word };
        State { n: 0, notes: Frontier::new(net.p.d_h), span, anchors: [first].into(), window: Default::default(), records: Records::default() }
    }

    pub fn anchor(&self, len: u64) -> Option<&Anchor> {
        self.anchors.get(len.checked_sub(self.anchors[0].len)? as usize)
    }

    pub fn tip(&self) -> &Anchor {
        self.anchors.back().unwrap()
    }

    /// Step 2 for one bundle. `known`: its anchor is held.
    fn check_body(&self, net: &Net, b: &Body, len: u64, known: bool) -> Verdict {
        let (h, p) = (&b.head, &net.p);
        let counts = 0 < h.n && h.n <= p.max_n && b.pairs.len() as u64 == h.n && h.descriptors.len() == net.groups(h.n);
        net.need(COUNT, counts && h.short())?;
        let words: WordSet = b.pairs.iter().flat_map(|g| [g.0, g.1]).chain([b.cm_chg]).collect();
        net.need(NODUP, words.len() == 2 * b.pairs.len() + 1)?;
        net.need(VBAL, h.vbal <= p.max || h.vbal.wrapping_neg() <= p.max)?;
        net.need(BRANCH, h.branch == p.branch)?;
        net.need(EXPIRY, h.expiry == 0 || self.n <= h.expiry)?;
        net.need(AGE, self.n <= net.exp(b.e))?;
        net.need(IDX, b.e <= net.ep(len))?;
        net.need(KNOWN, known)
    }

    /// [p0] and [p1] for a pair of epoch e in the next block.
    pub fn probe(&self, net: &Net, e: u64, pair: &(W, W)) -> Verdict {
        let at = (e == self.n >> net.p.lg_e) as usize;
        net.need(P0, !self.window[at].contains(&pair.0))?;
        net.need(P1, !self.window[at + 1].contains(&pair.1))
    }

    fn store(&mut self, net: &Net, e: u64, pair: &(W, W)) {
        let two = net.p.two_word;
        if e == self.n >> net.p.lg_e {
            self.window[1].insert(pair.0);
            if two {
                self.window[2].insert(pair.1);
            }
        } else {
            if two {
                self.window[0].insert(pair.0);
            }
            self.window[1].insert(pair.1);
        }
    }

    /// Steps 1 to 3 and the new state. `held` says whether an anchor that a body names is held.
    /// On refusal the state is unchanged.
    pub fn apply_with(&mut self, net: &Net, b: &Block, held: impl Fn(&Self, usize, u64) -> bool) -> Verdict<Applied> {
        let (t, e_len, p) = (self.n, net.epoch_len(), &net.p);
        net.need(MINT, b.mints.iter().all(|m| m.v <= p.max))?;
        let leaves = b.leaves(net);
        net.need(ROOM, ((t + 1) as u128) < 1 << p.d_h && leaves.len() as u64 <= p.room)?;
        net.need(ONE, !p.one_anchor || b.stamps.iter().all(|s| s.anchors.iter().all(|a| *a == s.anchors[0])))?;
        for (i, (body, len)) in b.bodies().enumerate() {
            self.check_body(net, body, len, held(self, i, len))?;
        }
        let sizes = [0, 1, 2].map(|i| self.window[i].list.len());
        for (body, _) in b.bodies() {
            for pair in &body.pairs {
                if let Err(c) = self.probe(net, body.e, pair) {
                    (0..3).for_each(|i| self.window[i].truncate(sizes[i]));
                    return Err(c);
                }
                self.store(net, body.e, pair);
            }
        }
        let mut undo = Undo { notes: self.notes.clone(), span: self.span.clone(), dropped_anchors: vec![], dropped_words: None, sizes, records: self.records };

        // Close an epoch, and let the records come into force.
        let drops = e_len <= t && t == net.exp(t / e_len - 1);
        let shuts = if p.two_word { drops } else { e_len <= t && t % e_len == p.lag / 2 };
        let before = self.records;
        let closed = shuts.then(|| {
            let f = t / e_len - 1;
            let tree = Arc::new(EpochTree::new(net, f, before.base, self.window[0].list.clone()));
            self.records.last = tree.record;
            if net.lo(f + 1) == f + 1 {
                self.records.base = tree.record;
            }
            tree
        });
        if net.turn(t) {
            self.records.cur = if p.two_word { before.last } else { self.records.last };
            let previous = Frontier::root_of(net, tag::SPAN, &self.span.0[..p.lg_e as usize + 1]);
            self.span = Frontier::new(p.lg_e as usize + 1);
            self.span.0.push(Some(previous));
        }
        if drops || (t + 1) % e_len == 0 {
            undo.dropped_words = Some(std::mem::take(&mut self.window[0]));
        }
        if (t + 1) % e_len == 0 {
            self.window.rotate_left(1);
        }

        let block_root = root(net, tag::NODE, p.d_i, &leaves);
        self.notes.push(net, tag::NODE, block_root);
        let (rt, hist, span) = (self.notes.root(net, tag::NODE), self.records.cur, self.span.root(net, tag::SPAN));
        let word = net.anchor(net.ep(t + 1), rt, hist, span);
        self.span.push(net, tag::SPAN, word);
        self.n = t + 1;
        while self.anchors.front().is_some_and(|a| net.exp(net.ep(a.len)) < t + 1) {
            undo.dropped_anchors.push(self.anchors.pop_front().unwrap());
        }
        self.anchors.push_back(Anchor { len: t + 1, rt, hist, span, word });
        Ok(Applied { undo, leaves, root: block_root, closed })
    }

    pub fn apply(&mut self, net: &Net, b: &Block) -> Verdict<Applied> {
        self.apply_with(net, b, |s, _, len| s.anchor(len).is_some())
    }

    pub fn undo(&mut self, net: &Net, u: Undo) {
        if self.n % net.epoch_len() == 0 {
            self.window.rotate_right(1);
        }
        if let Some(words) = u.dropped_words {
            self.window[0] = words;
        }
        (0..3).for_each(|i| self.window[i].truncate(u.sizes[i]));
        self.anchors.pop_back();
        u.dropped_anchors.into_iter().rev().for_each(|a| self.anchors.push_front(a));
        (self.n, self.notes, self.span, self.records) = (self.n - 1, u.notes, u.span, u.records);
    }

    /// Everything that the state holds, for comparisons.
    pub fn fingerprint(&self) -> impl PartialEq + std::fmt::Debug {
        let words = self.window.clone().map(|d| d.list);
        (self.n, self.notes.clone(), self.span.clone(), self.anchors.clone(), words, self.records)
    }
}
