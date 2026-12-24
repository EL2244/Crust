//! The validators' structures (B.4), sparse, for building witnesses.
use crate::{hash::*, path::MaskWit, *};
use base::Path;
use std::collections::BTreeMap;

/// A ternary tree whose level j is hashed under tweak first + j. Unset leaves have one default value.
pub struct Tree {
    levels: Vec<BTreeMap<u64, Dg>>,
    empty: Vec<Dg>,
}
impl Tree {
    /// width(j) children at level j, at most three; missing ones are zero
    pub fn new(dom: u64, first: u64, depth: usize, width: impl Fn(usize) -> u64, blank: Dg, leaves: BTreeMap<u64, Dg>) -> Tree {
        let (mut levels, mut empty) = (vec![leaves], vec![blank]);
        for j in 0..depth {
            let (w, e) = (width(j), empty[j]);
            let node = |kids: [Dg; 3]| hw(app(dom, first + j as u64), &kids.concat());
            let kids = |i: u64| {
                std::array::from_fn(|c| if (c as u64) < w { *levels[j].get(&(w * i + c as u64)).unwrap_or(&e) } else { Z })
            };
            let up = levels[j].keys().map(|i| (i / w, node(kids(i / w)))).collect();
            empty.push(node(std::array::from_fn(|c| if (c as u64) < w { e } else { Z })));
            levels.push(up);
        }
        Tree { levels, empty }
    }
    pub fn ternary(dom: u64, depth: usize, blank: Dg, leaves: BTreeMap<u64, Dg>) -> Tree {
        Tree::new(dom, 1, depth, |_| 3, blank, leaves)
    }
    /// six words to a leaf, as two triples and a joining call
    pub fn words(dom: u64, w: &[Dg]) -> Tree {
        Tree::new(dom, 0, LOWER, six, Z, (0..).zip(w.iter().cloned()).collect())
    }
    pub fn node(&self, level: usize, i: u64) -> Dg {
        *self.levels[level].get(&i).unwrap_or(&self.empty[level])
    }
    pub fn root(&self) -> Dg {
        self.node(self.levels.len() - 1, 0)
    }
    pub fn path(&self, mut i: u64, width: impl Fn(usize) -> u64) -> Path {
        (0..self.levels.len() - 1)
            .map(|j| {
                let (w, c) = (width(j), i % width(j));
                let other: Vec<Dg> = (0..3)
                    .filter(|k| *k != c)
                    .map(|k| if k < w { *self.levels[j].get(&(i - c + k)).unwrap_or(&self.empty[j]) } else { Z })
                    .collect();
                i /= w;
                (c as u8, [other[0], other[1]])
            })
            .collect()
    }
}
pub fn six(j: usize) -> u64 {
    if j == 1 {
        2
    } else {
        3
    }
}
pub fn three(_: usize) -> u64 {
    3
}
fn digits(mut i: u64, n: usize, width: impl Fn(usize) -> u64) -> u64 {
    (0..n).fold(0, |s, j| {
        let d = i % width(j);
        i /= width(j);
        s | d << (2 * j)
    })
}
/// A block's place in its epoch, two bits to a base-3 digit.
pub fn block_code(b: u64) -> u64 {
    digits(b, EPOCH, three)
}
/// Place of seal slot i in the g tree: each base-8 digit of i / 54 takes eight of nine places.
pub fn g_place(i: u64) -> u64 {
    let pi = i / 54;
    i % 54 + 54 * (pi % 8 + 9 * (pi / 8 % 8) + 81 * (pi / 64))
}

#[derive(Clone, Copy, Default)]
pub struct Entry {
    pub tag: Dg,
    /// y | lv << 48 | filed << 54
    pub rec: u64,
    /// nu | index of the first credit << 32
    pub aux: u64,
}
#[derive(Clone, Default)]
pub struct Batch {
    pub sigma: Dg,
    pub entries: Vec<Entry>,
    pub credits: Vec<Dg>,
    pub state: Vec<Dg>,
    pub mask: Vec<bool>,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Where {
    Debit,
    Credit,
    State,
}
impl Batch {
    fn leaf(&self, i: usize) -> [Dg; 3] {
        let e = |k| self.entries.get(k).cloned().unwrap_or(Entry::default());
        let (a, b) = (e(i & !1), e(i | 1));
        [a.tag, b.tag, [a.rec, a.aux, b.rec, b.aux]]
    }
    fn debit_tree(&self) -> Tree {
        let leaf = |l: [Dg; 3]| hw(app(DEBIT, 0), &l.concat());
        Tree::ternary(
            DEBIT,
            LOWER - 1,
            leaf([Z; 3]),
            (0..self.entries.len()).map(|i| (i as u64 / 2, leaf(self.leaf(i)))).collect(),
        )
    }
    pub fn g_tree(&self) -> Tree {
        Tree::new(G, 0, LOWER, six, Z, (0..).map(g_place).zip(self.state.iter().cloned()).collect())
    }
    fn mask_leaf(&self, l: u64) -> [u64; 12] {
        let mut w = [0; 12];
        for (i, m) in self.mask.iter().enumerate() {
            let at = g_place(i as u64);
            if *m && at / 486 == l {
                w[(at / 54 % 9) as usize] |= 1 << (at % 54);
            }
        }
        w
    }
    fn mask_tree(&self) -> Tree {
        Tree::ternary(MASKTREE, MASK, Z, (0..81).map(|l| (l, hw(app(MASKTREE, 0), &self.mask_leaf(l)))).collect())
    }
    pub fn mask_wit(&self, i: u64) -> MaskWit {
        let l = g_place(i) / 486;
        MaskWit { leaf: self.mask_leaf(l), path: self.mask_tree().path(l, three) }
    }
    fn roots(&self) -> [Dg; 3] {
        [self.debit_tree().root(), Tree::words(CREDIT, &self.credits).root(), self.mask_tree().root()]
    }
    fn node(&self) -> Dg {
        hw(app(BATCH, 0), &[self.sigma, hw(app(BATCH3, 0), &self.roots().concat()), self.g_tree().root()].concat())
    }
    pub fn credit_path(&self, i: u64) -> Path {
        Tree::words(CREDIT, &self.credits).path(i, six)
    }
    fn path(&self, at: Where, i: u64) -> Path {
        let (r, l) = (self.roots(), self.leaf(i as usize));
        let (mut p, join) = match at {
            Where::Debit => (
                [vec![((i & 1) as u8, [l[1 - (i & 1) as usize], l[2]])], self.debit_tree().path(i / 2, three)].concat(),
                (0, [r[1], r[2]]),
            ),
            Where::Credit => (self.credit_path(i), (1, [r[0], r[2]])),
            Where::State => (self.g_tree().path(g_place(i), six), (2, [r[0], r[1]])),
        };
        p.extend([join, (1, [self.sigma, self.g_tree().root()])]);
        p
    }
}

pub struct Epoch {
    pub beta: Dg,
    pub unit: u64,
    pub blocks: BTreeMap<u64, Vec<Batch>>,
}
/// Epochs below 'now' are closed, and their trees are in the directory.
pub struct Ledger {
    pub p: Params,
    pub epochs: Vec<Epoch>,
    pub branch: Dg,
}
pub type Place = (u64, u64, u64, u64);
pub const MAX: Dg = [!0; 4];
impl Ledger {
    pub fn now(&self) -> u64 {
        self.epochs.len() as u64 - 1
    }
    pub fn batch(&self, at: Place) -> &Batch {
        &self.epochs[at.0 as usize].blocks[&at.1][at.2 as usize]
    }
    fn block_tree(&self, b: &[Batch]) -> Tree {
        Tree::ternary(BLOCKTIER, self.p.block, nil(), (0..).zip(b.iter().map(Batch::node)).collect())
    }
    fn epoch_tree(&self, e: &Epoch) -> Tree {
        Tree::ternary(
            EPOCHTIER,
            EPOCH,
            self.block_tree(&[]).root(),
            e.blocks.iter().map(|(i, b)| (*i, self.block_tree(b).root())).collect(),
        )
    }
    fn top(&self) -> Tree {
        Tree::ternary(
            TOPTIER,
            TOP,
            nil(),
            (0..)
                .zip(&self.epochs)
                .map(|(i, e)| (i, hw(app(EPOCHLEAF, 0), &[e.beta, self.epoch_tree(e).root(), [e.unit, i, 0, 0]].concat())))
                .collect(),
        )
    }
    /// (epoch, block, batch, index)
    pub fn forest_path(&self, tree: Where, at: Place) -> Path {
        let e = &self.epochs[at.0 as usize];
        [
            self.batch(at).path(tree, at.3),
            self.block_tree(&e.blocks[&at.1]).path(at.2, three),
            self.epoch_tree(e).path(at.1, three),
            vec![(1, [e.beta, [e.unit, at.0, 0, 0]])],
            self.top().path(at.0, three),
        ]
        .concat()
    }
    pub fn position(&self, at: Place) -> u64 {
        at.0 << 48 | block_code(at.1) << 32 | digits(at.2, self.p.block, three) << 20 | digits(at.3, LOWER, six)
    }
    pub fn find(&self, e: u64, tag: &Dg) -> Option<(Place, Entry)> {
        self.epochs[e as usize]
            .blocks
            .iter()
            .flat_map(|(b, v)| (0..).zip(v).flat_map(move |(k, x)| (0..).zip(&x.entries).map(move |(i, n)| ((e, *b, k, i), *n))))
            .find(|x| x.1.tag == *tag && x.1.rec >> 54 == 1)
    }
    /// the sorted tags of an epoch after the sentinel 0; leaf i holds keys 2i, 2i + 1 and 2i + 2
    fn keys(&self, e: u64) -> Vec<Dg> {
        let mut k: Vec<Dg> = self.epochs[e as usize]
            .blocks
            .values()
            .flatten()
            .flat_map(|b| &b.entries)
            .filter(|n| n.rec >> 54 == 1)
            .map(|n| n.tag)
            .chain([Z])
            .collect();
        k.sort_by_key(|t| [t[3], t[2], t[1], t[0]]);
        k
    }
    fn k_leaf(k: &[Dg], i: usize) -> [u64; 12] {
        std::array::from_fn(|j| k.get(2 * i + j / 4).unwrap_or(&MAX)[j % 4])
    }
    fn k_tree(&self, e: u64) -> Tree {
        let k = self.keys(e);
        Tree::ternary(
            K,
            self.p.absent,
            hw(app(K, 0), &[!0; 12]),
            (0..k.len().div_ceil(2)).map(|i| (i as u64, hw(app(K, 0), &Self::k_leaf(&k, i)))).collect(),
        )
    }
    /// The leaf of K_e around a tag, which of its two gaps holds the tag, and the path.
    pub fn gap(&self, e: u64, tag: &Dg) -> ([u64; 12], bool, Path) {
        let k = self.keys(e);
        let i = k.iter().filter(|t| [t[3], t[2], t[1], t[0]] < [tag[3], tag[2], tag[1], tag[0]]).count() - 1;
        (Self::k_leaf(&k, i / 2), i % 2 == 1, self.k_tree(e).path(i as u64 / 2, three))
    }
    /// (epoch mod 2^16, root of K, beacon) for call r of directory leaf e
    pub fn record(&self, e: u64, r: usize) -> (u64, Dg, Dg) {
        let y = e as i64 - 6 + r as i64;
        if y < 0 {
            (y as u64 & 0xffff, Z, Z)
        } else {
            (y as u64, self.k_tree(y as u64).root(), self.epochs[y as usize].beta)
        }
    }
    pub fn dir_chain(&self, e: u64, calls: usize) -> Dg {
        (0..calls).fold(nil(), |s, r| {
            let (y, k, b) = self.record(e, r);
            hw(dir_link(r) ^ y, &[s, k, b].concat())
        })
    }
    fn dir(&self) -> Tree {
        Tree::ternary(DIRTREE, DIR, nil(), (0..self.now()).map(|e| (e, self.dir_chain(e, 7))).collect())
    }
    pub fn dir_path(&self, e: u64) -> Path {
        self.dir().path(e, three)
    }
    /// One proof of absence in the format of a forest path; the first item is the key that starts it.
    pub fn absence(&self, e: u64, tag: &Dg) -> (Dg, bool, Path) {
        let (leaf, upper, path) = self.gap(e, tag);
        (
            dg(&leaf),
            upper,
            [
                vec![(0, [dg(&leaf[4..]), dg(&leaf[8..])])],
                path,
                vec![(1, [self.dir_chain(e, 6), self.epochs[e as usize].beta])],
                self.dir_path(e),
            ]
            .concat(),
        )
    }
    pub fn roots(&self) -> [Dg; 2] {
        [self.top().root(), self.dir().root()]
    }
    pub fn epoch_words(&self) -> Vec<u64> {
        let e = self.now() as usize;
        cat(&[
            &self.branch,
            &self.epochs[e].beta,
            &if e > 0 { self.epochs[e - 1].beta } else { Z },
            &[e as u64, self.epochs[e].unit],
        ])
    }
}
