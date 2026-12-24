//! Anchors, epoch trees and the window (A5 to A8, C6, C7), with undoing and pruning (U1, U2, U4).
//! Anchors are computed when a rule first reads them, so an epoch is sorted only at the end of the hold.
use crate::params::{epoch, DEEP, E};
use crate::word::{int, integer_key, Word, ONES, ZERO};
use prime_rows::gadgets::{empty, hx, lg, DS};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

/// The tree of positions (A6), as the full subtrees to the left of the next free leaf.
#[derive(Clone, Default)]
pub struct Frontier {
    count: usize,
    full: [Word; DS + 1],
}

impl Frontier {
    pub fn push(&mut self, mut x: Word) {
        if self.count == 1 << DS {
            return;
        }
        let mut h = 0;
        while self.count >> h & 1 == 1 {
            x = hx("ys", &[&self.full[h], &x]);
            h += 1;
        }
        self.full[h] = x;
        self.count += 1;
    }

    pub fn root(&self) -> Word {
        if self.count == 1 << DS {
            return self.full[DS];
        }
        let mut partial = None;
        for h in 0..DS {
            partial = if self.count >> h & 1 == 1 {
                Some(hx("ys", &[&self.full[h], &partial.unwrap_or(empty())]))
            } else {
                partial.map(|x| hx("ys", &[&x, &empty()]))
            };
        }
        partial.unwrap_or(empty())
    }
}

/// A7: the root of the epoch tree over these tachygrams.
pub fn epoch_tree(mut words: Vec<Word>) -> Word {
    let depth = lg(words.len() + 1);
    words.extend([ZERO, ONES]);
    words.sort_unstable_by_key(integer_key);
    let mut level: Vec<Word> = words.windows(2).map(|g| hx("yl", &[&g[0], &g[1]])).collect();
    for _ in 0..depth {
        level = level.chunks(2).map(|p| hx("yf", &[&p[0], p.get(1).unwrap_or(&empty())])).collect();
    }
    level[0]
}

/// A5: the anchor after a stamp.
pub fn after_stamp(a: &Word, e: u64, ct: &Word) -> Word {
    hx("st", &[a, &int(e), ct])
}

/// A8: the anchor at genesis.
pub fn genesis_anchor() -> Word {
    hx("ep", &[&ZERO, &int(0)])
}

/// A8: the entry of the epoch after `e`.
pub fn next_entry(last: &Word, e: u64, tree: &Word, entry: &Word) -> Word {
    hx("ep", &[&hx("ez", &[last, &int(e), tree, entry]), &int(e + 1)])
}

/// The running anchor within an epoch.
#[derive(Clone)]
struct Cursor {
    epoch: u64,
    entry: Word,
    anchor: Word,
    positions: Frontier,
}

impl Cursor {
    fn enter(epoch: u64, entry: Word) -> Cursor {
        let mut positions = Frontier::default();
        positions.push(entry);
        Cursor { epoch, entry, anchor: entry, positions }
    }

    fn advance(&mut self, names: &[Word]) {
        for ct in names {
            self.anchor = after_stamp(&self.anchor, self.epoch, ct);
            self.positions.push(self.anchor);
        }
        if !names.is_empty() {
            self.anchor = hx("zb", &[&self.positions.root()]);
            self.positions.push(self.anchor);
        }
    }
}

/// What is kept of a recent block.
#[derive(Clone)]
struct Recent {
    names: Vec<Word>,
    words: Vec<Word>,
    /// Once the block's anchors are computed: the cursor before it, and the anchor after it.
    settled: Option<(Cursor, Word)>,
}

#[derive(Clone)]
pub struct History {
    /// The number of blocks held.
    height: u32,
    /// The number of blocks whose anchors are computed.
    settled: u32,
    cursor: Cursor,
    recent: VecDeque<Recent>,
    keep: usize,
    prune: bool,
    window: BTreeMap<u64, HashSet<Word>>,
    /// Entries and the anchors after blocks, with their epochs.
    anchors: HashMap<Word, u64>,
    /// Roots of epoch trees, by the final anchor of the epoch.
    trees: HashMap<Word, (u64, Word)>,
    /// The heights at which an epoch was sorted.
    pub sorts: Vec<u32>,
}

impl History {
    /// A history that starts at the first block of an epoch. With `prune` it drops what U1 and U2 let go.
    pub fn new(height: u32, entry: Word, longest_hold: u32, prune: bool) -> History {
        assert_eq!(height % E, 0);
        History {
            height,
            settled: height,
            cursor: Cursor::enter(epoch(height), entry),
            recent: VecDeque::new(),
            keep: (DEEP + longest_hold) as usize,
            prune,
            window: BTreeMap::new(),
            anchors: HashMap::from([(entry, epoch(height))]),
            trees: HashMap::new(),
            sorts: vec![],
        }
    }

    fn index(&self, height: u32) -> usize {
        self.recent.len() - (self.height - height) as usize
    }

    /// Closes the cursor's epoch.
    fn cross(&mut self) {
        let Cursor { epoch: e, entry, anchor, .. } = self.cursor;
        let tree = self.trees.entry(anchor).or_insert_with(|| {
            self.sorts.push(self.height);
            (e, epoch_tree(self.window.get(&e).into_iter().flatten().copied().collect()))
        });
        self.cursor = Cursor::enter(e + 1, next_entry(&anchor, e, &tree.1, &entry));
        self.anchors.insert(self.cursor.entry, e + 1);
    }

    /// Computes the anchors of the blocks below `height`.
    fn settle(&mut self, height: u32) {
        while self.settled < height {
            let before = self.cursor.clone();
            if epoch(self.settled) > self.cursor.epoch {
                self.cross();
            }
            let i = self.index(self.settled);
            self.cursor.advance(&self.recent[i].names);
            self.anchors.insert(self.cursor.anchor, self.cursor.epoch);
            self.recent[i].settled = Some((before, self.cursor.anchor));
            self.settled += 1;
        }
    }

    /// The anchor after a recent block, in that block's epoch (X3).
    pub fn after(&mut self, height: u32) -> Word {
        self.settle(height + 1);
        self.recent[self.index(height)].settled.as_ref().unwrap().1
    }

    /// The epoch of an anchor of an earlier epoch than the next block's. This sorts nothing.
    pub fn earlier_anchor(&mut self, a: &Word) -> Option<u64> {
        let y = epoch(self.height);
        self.settle(self.settled.max(y as u32 * E));
        self.anchors.get(a).copied().filter(|e| *e < y)
    }

    /// The epoch of any anchor held.
    pub fn anchor(&mut self, a: &Word) -> Option<u64> {
        self.settle(self.height);
        if epoch(self.height) > self.cursor.epoch {
            self.cross();
        }
        self.anchors.get(a).copied()
    }

    pub fn published(&self, e: u64, word: &Word) -> bool {
        self.window.get(&e).is_some_and(|s| s.contains(word))
    }

    /// Adds a block: the names of its stamps, in order, and its tachygrams.
    pub fn push(&mut self, names: Vec<Word>, words: Vec<Word>) {
        self.window.entry(epoch(self.height)).or_default().extend(&words);
        self.recent.push_back(Recent { names, words, settled: None });
        self.height += 1;
        if self.recent.len() > self.keep {
            self.settle(self.height - self.keep as u32);
            self.recent.pop_front();
        }
        let oldest = epoch(self.height.saturating_sub(DEEP)).saturating_sub(1);
        if self.prune && self.window.first_key_value().is_some_and(|(e, _)| *e < oldest) {
            self.window.retain(|e, _| *e >= oldest);
            self.anchors.retain(|_, e| *e >= oldest);
            self.trees.retain(|_, t| t.0 >= oldest);
        }
    }

    /// Drops the last block.
    pub fn pop(&mut self) {
        let block = self.recent.pop_back().unwrap();
        self.height -= 1;
        let set = self.window.get_mut(&epoch(self.height)).unwrap();
        for w in &block.words {
            set.remove(w);
        }
        if let Some((before, after)) = block.settled {
            if !block.names.is_empty() {
                self.anchors.remove(&after);
            }
            if self.cursor.epoch > before.epoch {
                self.anchors.remove(&self.cursor.entry);
            }
            self.cursor = before;
            self.settled = self.height;
        }
    }

    /// The number of tachygrams and of anchors held.
    pub fn size(&self) -> (usize, usize) {
        (self.window.values().map(HashSet::len).sum(), self.anchors.len())
    }
}
