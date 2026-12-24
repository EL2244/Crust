//! An archive of accepted blocks: what a wallet reads to find notes and to build the paths of its witnesses.
//! It builds its trees with the code of `prime_rows`, apart from the validator's.
use crate::history::{after_stamp, genesis_anchor};
use crate::params::{epoch, E};
use crate::tx::Header;
use crate::validator::{Accepted, Checkpoint};
use crate::word::{sorted, Word};
use prime_rows::gadgets::{empty, find, hx, name, Mem, Up, DS, TG};
use prime_rows::history::{File, Gap, Tr};
use std::collections::HashMap;
use std::sync::Arc;

/// A mined stamp: its tachygrams in ascending order, and the anchors before and after it.
#[derive(Clone)]
struct Stamp {
    height: u32,
    words: Vec<Word>,
    before: Word,
    after: Word,
}

#[derive(Clone)]
struct Epoch {
    entry: Word,
    positions: Tr,
    /// The anchor after each block with stamps: its height, the anchor, and the number of positions under it.
    blocks: Vec<(u32, Word, usize)>,
    stamps: Vec<Stamp>,
    /// All tachygrams, and the stamp that first named each.
    words: HashMap<Word, Option<usize>>,
    /// The epoch tree, once the epoch is closed.
    tree: Option<Arc<File>>,
}

impl Epoch {
    fn new(entry: Word) -> Epoch {
        let positions = Tr::of("ys", DS, vec![entry]);
        Epoch { entry, positions, blocks: vec![], stamps: vec![], words: HashMap::new(), tree: None }
    }

    fn last(&self) -> Word {
        self.blocks.last().map_or(self.entry, |b| b.1)
    }
}

/// An anchor that a stamp may name, with the tree of positions under it.
#[derive(Clone)]
pub struct Target {
    pub epoch: u64,
    pub anchor: Word,
    entry: Word,
    positions: Tr,
}

impl Target {
    /// A target that is taken as it is, with no tree under it.
    pub fn bare(epoch: u64, anchor: Word) -> Target {
        Target { epoch, anchor, entry: anchor, positions: Tr::of("ys", DS, vec![]) }
    }

    /// The path from an earlier position of the epoch. It is empty if there is none.
    pub fn path(&self, position: &Word) -> Up {
        self.positions.find(position).unwrap_or_default()
    }

    /// The opening of the anchor, with the path from `position`.
    pub fn opening(&self, position: &Word) -> Mem {
        let (ch, kind) = (vec![empty(), self.entry, self.positions.root()], (self.anchor == self.entry) as u64);
        Mem { ch, kind, up: self.path(position), ..Default::default() }
    }

    pub fn entry(&self) -> Word {
        self.entry
    }
}

#[derive(Clone)]
pub struct Archive {
    epochs: Vec<Epoch>,
    pub headers: Vec<Header>,
    pub blocks: Vec<Arc<Accepted>>,
}

impl Default for Archive {
    fn default() -> Archive {
        Archive { epochs: vec![Epoch::new(genesis_anchor())], headers: vec![], blocks: vec![] }
    }
}

impl Archive {
    /// The number of blocks.
    pub fn height(&self) -> u32 {
        self.blocks.len() as u32
    }

    pub fn add(&mut self, header: Header, block: Accepted) {
        let (height, e) = (self.height(), epoch(self.height()));
        let ep = &mut self.epochs[e as usize];
        let mut anchor = ep.last();
        for s in &block.stamps {
            let after = after_stamp(&anchor, e, &block.txs[s.txs[0]].tx.stamp().unwrap().ct);
            for w in &s.words {
                ep.words.entry(*w).or_insert(Some(ep.stamps.len()));
            }
            ep.stamps.push(Stamp { height, words: s.words.clone(), before: anchor, after });
            ep.positions.push(after);
            anchor = after;
        }
        for w in block.txs.iter().filter_map(|t| t.tx.body()).flat_map(|b| b.tachygrams()) {
            ep.words.entry(w).or_insert(None);
        }
        if !block.stamps.is_empty() {
            let b = hx("zb", &[&ep.positions.root()]);
            ep.blocks.push((height, b, ep.positions.l[0].len()));
            ep.positions.push(b);
        }
        self.headers.push(header);
        self.blocks.push(Arc::new(block));
        if self.height() % E == 0 {
            let ep = &mut self.epochs[e as usize];
            let tree = File::new(ep.words.keys().copied().collect(), ep.entry, e, ep.last());
            let entry = ep.tree.insert(Arc::new(tree)).hi();
            self.epochs.push(Epoch::new(entry));
        }
    }

    /// Drops the blocks from `height` on.
    pub fn truncate(&mut self, height: u32) {
        let start = height / E * E;
        let replay: Vec<_> = self.headers.drain(start as usize..).zip(self.blocks.drain(start as usize..)).collect();
        self.epochs.truncate(epoch(start) as usize + 1);
        let ep = self.epochs.last_mut().unwrap();
        *ep = Epoch::new(ep.entry);
        for (header, block) in replay.into_iter().take((height - start) as usize) {
            self.add(header, Arc::unwrap_or_clone(block));
        }
    }

    /// The tree of a closed epoch.
    pub fn tree(&self, e: u64) -> &File {
        self.epochs[e as usize].tree.as_ref().unwrap()
    }

    pub fn gap(&self, e: u64, x: &Word) -> Gap {
        self.tree(e).gap(x)
    }

    pub fn entry(&self, e: u64) -> Word {
        self.epochs[e as usize].entry
    }

    /// The last anchor of epoch `e` from a block below `height`.
    pub fn target(&self, e: u64, height: u32) -> Target {
        let ep = &self.epochs[e as usize];
        let block = ep.blocks.iter().rev().find(|b| b.0 < height);
        let (anchor, count) = block.map_or((ep.entry, 0), |b| (b.1, b.2));
        Target { epoch: e, anchor, entry: ep.entry, positions: Tr::of("ys", DS, ep.positions.l[0][..count].to_vec()) }
    }

    /// The newest anchor that the next block admits under this hold.
    pub fn tip(&self, hold: u32) -> Target {
        let (h, y) = (self.height(), epoch(self.height()));
        self.target(if h % E >= hold || y == 0 { y } else { y - 1 }, h)
    }

    /// The epochs that published a word.
    pub fn published(&self, word: &Word) -> Vec<u64> {
        (0..self.epochs.len() as u64).filter(|e| self.epochs[*e as usize].words.contains_key(word)).collect()
    }

    /// The path of a commitment in its stamp's list, with the stamp's path under the target, and the anchor before
    /// the stamp.
    pub fn birth(&self, target: &Target, cm: &Word) -> Option<(Mem, Word)> {
        let ep = &self.epochs[target.epoch as usize];
        let s = &ep.stamps[(*ep.words.get(cm)?)?];
        Some((Mem { jn: target.path(&s.after), ..find(TG, &s.words, cm) }, s.before))
    }

    /// The anchor after the stamp that named a word.
    pub fn stamp_state(&self, e: u64, word: &Word) -> Word {
        let ep = &self.epochs[e as usize];
        ep.stamps[ep.words[word].unwrap()].after
    }

    /// What a node needs to join after the first `height` blocks, on a chain with one hold. The header that carries the
    /// last anchor must be mined.
    pub fn checkpoint(&self, height: u32, hold: u32) -> Checkpoint {
        let first = epoch(height).saturating_sub(1);
        let mut lists = vec![vec![]; (height - first as u32 * E) as usize];
        for s in self.epochs[first as usize..].iter().flat_map(|ep| &ep.stamps).filter(|s| s.height < height) {
            lists[(s.height - first as u32 * E) as usize].push(s.words.clone());
        }
        let headers = self.headers[height.saturating_sub(11) as usize..height as usize].to_vec();
        let anchors = (first as u32 * E..height).map(|h| self.headers[(h + hold) as usize].anchor).collect();
        Checkpoint { headers, height, entry: self.entry(first), lists, anchors }
    }
}

/// The canonical name of tachygrams, in any order.
pub fn tachygram_name(words: Vec<Word>) -> Word {
    name(TG, &sorted(words))
}
