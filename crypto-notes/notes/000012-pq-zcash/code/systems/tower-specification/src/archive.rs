//! Public data of a chain, from which wallets take paths, reads and lifts.
use crate::bundle::Block;
use crate::checks::*;
use crate::history::{EpochTree, History, Keyed};
use crate::net::{tag, Net};
use crate::state::*;
use crate::statement::Lift;
use crate::tree::Append;
use crate::word::*;
use std::collections::{HashMap, VecDeque};
use std::sync::Arc;

#[derive(Clone)]
pub struct Archive {
    pub state: State,
    roots: Append,
    blocks: HashMap<u64, Arc<Append>>,
    /// First place of each leaf: block and index.
    places: WordMap<(u64, usize)>,
    /// (e, tg0) of every mined action, by tg0.
    shown: WordMap<Vec<u64>>,
    pub trees: Vec<Arc<EpochTree>>,
    /// Anchors of the last `keep` epochs before the tip's, oldest first.
    anchors: VecDeque<Anchor>,
    pub keep: u64,
    /// Whether leaves and pairs are filed. A wallet need not file blocks that hold nothing of its own.
    pub index: bool,
}

impl Archive {
    pub fn new(net: &Net) -> Self {
        let state = State::genesis(net);
        let anchors = state.anchors.clone();
        Archive { state, roots: Append::new(tag::NODE), blocks: HashMap::new(), places: WordMap::default(), shown: WordMap::default(), trees: vec![], anchors, keep: 3, index: true }
    }

    pub fn len(&self) -> u64 {
        self.state.n
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Applies the rules on the state, without proofs, and files the block.
    pub fn push(&mut self, net: &Net, b: &Block) -> Verdict<Undo> {
        let done = self.state.apply(net, b)?;
        Ok(self.file(net, b, done))
    }

    /// Files a block that has just been applied to the state.
    pub fn file(&mut self, net: &Net, b: &Block, done: Applied) -> Undo {
        let h = self.state.n - 1;
        self.roots.push(net, done.root);
        if !done.leaves.is_empty() && self.index {
            for (i, x) in done.leaves.iter().enumerate() {
                self.places.entry(*x).or_insert((h, i));
            }
            self.blocks.insert(h, Arc::new(Append::from(net, tag::NODE, &done.leaves)));
        }
        for (body, _) in b.bodies().filter(|_| self.index) {
            body.pairs.iter().for_each(|g| self.shown.entry(g.0).or_default().push(body.e));
        }
        self.trees.extend(done.closed);
        self.anchors.push_back(*self.state.tip());
        while net.ep(self.anchors[0].len) + self.keep < net.ep(self.state.n) {
            self.anchors.pop_front();
        }
        done.undo
    }

    /// Takes back the last block, b.
    pub fn pop(&mut self, net: &Net, b: &Block, undo: Undo) {
        self.state.undo(net, undo);
        let h = self.state.n;
        self.roots.truncate(h as usize);
        if let Some(t) = self.blocks.remove(&h) {
            for x in t.leaves() {
                if self.places.get(x).is_some_and(|p| p.0 == h) {
                    self.places.remove(x);
                }
            }
        }
        for (body, _) in b.bodies() {
            for g in &body.pairs {
                self.shown.get_mut(&g.0).and_then(|l| l.pop());
            }
        }
        let closes = |f: u64| if net.p.two_word { net.exp(f) } else { (f + 1) * net.epoch_len() + net.p.lag / 2 };
        if self.trees.last().is_some_and(|t| closes(t.epoch) == h) {
            self.trees.pop();
        }
        self.anchors.pop_back();
    }

    pub fn extend_to(&mut self, net: &Net, n: u64) {
        while self.len() < n {
            self.push(net, &Block::default()).expect("an empty block");
        }
    }

    pub fn anchor(&self, len: u64) -> Option<&Anchor> {
        self.anchors.get(len.checked_sub(self.anchors[0].len)? as usize)
    }

    pub fn block_of(&self, leaf: &W) -> Option<u64> {
        self.places.get(leaf).map(|p| p.0)
    }

    /// The path of a leaf under the anchor of length n.
    pub fn path(&self, net: &Net, n: u64, leaf: &W) -> Option<Path> {
        let (h, i) = *self.places.get(leaf).filter(|p| p.0 < n)?;
        let block = &self.blocks[&h];
        let mut path = block.path(net, net.p.d_i, block.len(), i);
        path.extend(self.roots.path(net, net.p.d_h, n as usize, h as usize));
        Some(path)
    }

    pub fn history(&self, net: &Net, n: u64, ps: &[Keyed]) -> Option<History> {
        History::build(net, net.x0(net.ep(n)), ps, |f| &self.trees[f as usize])
    }

    /// Evidence that anchor `low` lies under anchor n, of the same epoch or the next.
    pub fn lift(&self, net: &Net, low: u64, n: u64) -> Option<Lift> {
        let (top, x, d) = (self.anchor(n)?, net.ep(n), net.p.lg_e as usize + 1);
        let of = |e: u64| -> Vec<&Anchor> { self.anchors.iter().filter(|a| a.len < n && net.ep(a.len) + e == x).collect() };
        let same = net.ep(low) == x;
        let (l, r) = if same { (of(0), of(1)) } else { (of(1), of(0)) };
        let i = l.iter().position(|a| a.len == low)?;
        let tree = |l: &[&Anchor]| Append::from(net, tag::SPAN, &l.iter().map(|a| a.word).collect::<Vec<W>>());
        let mut path = tree(&l).path(net, d, l.len(), i);
        path.push((same, tree(&r).root(net, d, r.len())));
        Some(Lift { low: l[i].word, e: x, rt: top.rt, hist: top.hist, span: top.span, path })
    }

    /// No mined action of an epoch f has tg0 = nf_f.
    pub fn unspent(&self, net: &Net, mk: W) -> bool {
        (0..=net.ep(self.len())).all(|f| !self.shown.get(&net.nf(mk, f)).is_some_and(|l| l.contains(&f)))
    }
}
