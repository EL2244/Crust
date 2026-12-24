//! From a unit's blocks, in the format of reader/lists.c, to the witnesses of sections.
use crate::circuit::*;
use crate::gadgets::*;
use prover::hash::{compress, words_from, Dg};
use std::collections::VecDeque;

const ZERO: Dg = [0; 4];
fn clg(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}
/// All levels of a tree of this depth, filled from the left.
fn tree(tag: usize, leaves: Vec<Dg>, depth: usize) -> Vec<Vec<Dg>> {
    let mut t = vec![leaves];
    for l in 0..depth {
        t.push(t[l].chunks(2).map(|p| hash2(tag, &p[0], p.get(1).unwrap_or(&ZERO))).collect());
    }
    t
}
fn at(t: &[Vec<Dg>], level: usize, i: usize) -> Dg {
    t[level].get(i).copied().unwrap_or(ZERO)
}
fn root(t: &[Vec<Dg>]) -> Dg {
    at(t, t.len() - 1, 0)
}
fn path(t: &[Vec<Dg>], level: usize, i: usize) -> Vec<Dg> {
    (level..t.len() - 1).map(|l| at(t, l, i >> (l - level) ^ 1)).collect()
}
fn digests(b: &[u8]) -> Vec<Dg> {
    words_from(b).chunks(4).map(|w| w.try_into().unwrap()).collect()
}
fn int(b: &[u8]) -> u64 {
    b.iter().rev().fold(0, |s, x| s << 8 | *x as u64)
}

pub struct Bundle<'a> {
    pub wtxid: [u64; 24],
    pub txid: [u64; 24],
    pub memo: &'a [u8],
    chunks: Vec<Vec<Dg>>,
    groups: Vec<Vec<Dg>>,
    /// actions, expiry, branch and format fit
    pub ours: bool,
    pub exact: bool,
    pub long: Vec<bool>,
}
impl<'a> Bundle<'a> {
    fn parse(mut p: &'a [u8], branches: [u64; 2]) -> Bundle<'a> {
        let mut take = |n: usize| {
            let (a, b) = p.split_at(n);
            p = b;
            a
        };
        let (n, flags, cap, branch) = (int(take(2)), int(take(1)), int(take(8)), int(take(4)));
        let expiry = int(take(4 * (flags & 1) as usize));
        let [id, ln] = [1, 2].map(|i| digests(take(32 * (flags >> i & 1) as usize)).pop().unwrap_or(ZERO));
        let c = n.div_ceil(4) as usize;
        let (a, len) = (digests(take(32 * c)), int(take(2)));
        let (memo, epoch, shown) = (take(32 * len as usize), int(take(3)), digests(take(64 * n as usize)));
        let (fee, change) = (int(take(8)), digests(take(32))[0]);
        let chunks: Vec<Dg> = memo.chunks(256).map(|b| hash(CHUNK, &words_from(b))).collect();
        let (depth, groups) = (clg(chunks.len()), tree(CELLS, a, clg(c)));
        let chunks = tree(MEMO, chunks, depth);
        let side = |s: usize| {
            let four = |g: &[Dg]| hash(PAIRS, &(0..4).flat_map(|i| *g.get(2 * i + s).unwrap_or(&ZERO)).collect::<Vec<_>>());
            root(&tree(PROV, shown.chunks(8).map(four).collect(), clg(c)))
        };
        let txid = [[n, cap, branch, expiry], [c as u64, len, 0, 0], id, ln, root(&chunks), root(&groups)].concat();
        let wtxid = [[epoch, fee, 0, 0], change, ZERO, hash(TXID, &txid), side(0), side(1)].concat();
        let ours =
            c > 0 && n == 4 * c as u64 && expiry > 0 && branches.contains(&branch) && memo.first() == Some(&(FORMAT as u8));
        let mut b = Bundle {
            wtxid: wtxid.try_into().unwrap(),
            txid: txid.try_into().unwrap(),
            memo,
            chunks,
            groups,
            ours,
            exact: false,
            long: vec![false; c],
        };
        b.exact = ours && len as usize == (1 + c.div_ceil(8) + 87 * c + 1679 * b.fat(c) + 54) / 32;
        b
    }
    fn c(&self) -> usize {
        self.long.len()
    }
    fn id(&self) -> Dg {
        self.wtxid[12..16].try_into().unwrap()
    }
    /// fat groups among the first n, as the circuit reads them
    fn fat(&self, n: usize) -> usize {
        (0..n).filter(|r| self.memo.get(1 + r / 8).is_some_and(|b| b >> (r % 8) & 1 == 1)).count()
    }
    fn chunk(&self, i: usize) -> Chunk {
        let Some(b) = self.memo.chunks(256).nth(i) else { return Chunk::default() };
        let mut words = [0; 32];
        words[..b.len() / 8].copy_from_slice(&words_from(b));
        Chunk { words, len: b.len() / 32, path: path(&self.chunks, 0, i) }
    }
    /// whether a slot (c = 1) or a pair (c = 2) can do it
    fn small(&self, c: usize) -> bool {
        self.chunks.len() <= SHALLOW + 1 && (self.c() == c || !self.ours && self.c() > 0)
    }
    fn as_small(&self, how: Use, before: Dg) -> Small {
        let head = if how == Use::Open { self.chunk(0) } else { Chunk::default() };
        let long = [0, 1].map(|r| self.long.get(r) == Some(&true));
        let groups = [0, 1].map(|r| at(&self.groups, 0, r));
        Small { how, wtxid: self.wtxid, txid: self.txid, head, groups, before, long }
    }
    fn as_wide(&self, j: usize, before: Dg) -> Wide {
        let (c, seen) = (self.c(), self.fat(8 * j));
        let (a, b) = ((1 + c.div_ceil(8) + 128 * j) / 256, (1 + c.div_ceil(8) + 16 * c + 8 * seen) / 256);
        let chunks = [0, a, a + 1, b, b + 1].map(|i| self.chunk(i));
        let fat = if self.ours { self.fat(c) as u64 } else { 0 };
        let (groups, long) = (
            std::array::from_fn(|r| at(&self.groups, 0, 8 * j + r)),
            std::array::from_fn(|r| self.long.get(8 * j + r) == Some(&true)),
        );
        let path = if c > 8 { path(&self.groups, 3, j) } else { vec![] };
        Wide { take: j == 0, before, txid: self.txid, fat, seen: seen as u64, chunks, groups, path, long }
    }
}

/// A unit: for each block, the root of its mints and the bundles of each proof.
pub struct Unit<'a> {
    pub blocks: Vec<(Dg, Vec<Vec<Bundle<'a>>>)>,
}
/// What is left to prove of a unit.
#[derive(Default, Clone)]
pub struct Work {
    pub u: Dg,
    pub tiles: VecDeque<Tile>,
    /// for each deferred bundle, its witness as a pair if it can be one, and its wide steps
    pub deferred: VecDeque<(Option<Small>, VecDeque<Wide>)>,
    pub walks: VecDeque<Walk>,
}
impl<'a> Unit<'a> {
    /// per is the number of bundles under one proof
    pub fn parse(mut p: &'a [u8], per: usize, branches: [u64; 2]) -> Unit<'a> {
        let mut blocks = vec![];
        for _ in 0..8 {
            let (n, mut members) = (int(&p[..4]) as usize, vec![]);
            p = &p[4..];
            for i in 0..n {
                let len = int(&p[..4]) as usize;
                if i % per == 0 {
                    members.push(vec![]);
                }
                members[i / per].push(Bundle::parse(&p[36..36 + len], branches));
                p = &p[36 + len..];
            }
            let r = int(&p[..4]) as usize;
            let m = int(&p[4 + 32 * r..8 + 32 * r]) as usize;
            blocks.push((root(&tree(BLOCK, digests(&p[4 + 32 * (r - m)..4 + 32 * r]), clg(m))), members));
            p = &p[8 + 32 * r..];
        }
        Unit { blocks }
    }
    pub fn bundles(&mut self) -> impl Iterator<Item = &mut Bundle<'a>> {
        self.blocks.iter_mut().flat_map(|b| b.1.iter_mut().flatten())
    }
    pub fn work(&self) -> Work {
        let (mut w, mut chain) = (Work::default(), ZERO);
        let leaves = |m: &Vec<Bundle>| tree(BLOCK, m.iter().map(|b| hash(WTXID, &b.wtxid)).collect(), clg(m.len()));
        let members: Vec<Vec<_>> = self.blocks.iter().map(|b| b.1.iter().map(leaves).collect()).collect();
        let block = |(b, m): (&(Dg, Vec<_>), &Vec<Vec<Vec<Dg>>>)| {
            let empty = m.is_empty() && b.0 == ZERO;
            tree(NODE, [b.0].into_iter().chain(m.iter().map(|t| root(t))).filter(|_| !empty).collect(), 14)
        };
        let blocks: Vec<_> = self.blocks.iter().zip(&members).map(block).collect();
        let top = tree(NODE, blocks.iter().map(|t| root(t)).collect(), 3);
        w.u = root(&top);
        for m in self.blocks.iter().flat_map(|b| &b.1) {
            for tile in m.chunks(1 << TILE_HEIGHT) {
                let slot = |b: &Bundle| {
                    let how = if b.memo.is_empty() {
                        Use::NoMemo
                    } else if b.small(1) {
                        Use::Open
                    } else {
                        Use::Defer
                    };
                    if how == Use::Defer {
                        let steps = if b.ours { b.c().div_ceil(8) } else { 1 };
                        let wide = (0..steps).map(|j| b.as_wide(j, chain)).collect();
                        w.deferred.push_back((b.small(2).then(|| b.as_small(Use::Open, chain)), wide));
                        chain = hash2(DEFER, &chain, &b.id());
                    }
                    b.as_small(how, ZERO)
                };
                let slots = tile.iter().map(slot).collect();
                w.tiles.push_back(Tile { slots, height: clg(m.len()).min(TILE_HEIGHT), used: true });
            }
        }
        // places are (tree, block, member, height in the tree, index), and the stack is kept with its digests
        let mut stack = vec![];
        let (mut place, mut pile, mut used) = ((0, 0, 0, 3, 0), ZERO, ZERO);
        loop {
            let (kind, b, m, l, i) = match place {
                (0, _, _, 0, i) => (1, i, 0, 14, 0),
                (1, b, _, 0, i) if i > 0 => (2, b, i - 1, members[b][i - 1].len() - 1, 0),
                _ => place,
            };
            let t = match kind {
                0 => &top,
                1 => &blocks[b],
                _ => &members[b][m],
            };
            let act = match kind {
                _ if at(t, l, i) == ZERO => Act::Zero,
                1 if l == 0 => Act::Mints,
                2 if l <= TILE_HEIGHT => Act::Tile,
                2 => Act::Member,
                _ => Act::Upper,
            };
            if matches!(act, Act::Upper | Act::Member) {
                let (children, level) = ([0, 1].map(|s| at(t, l - 1, 2 * i + s)), [1 << (4 - l.min(3)), 1 << (18 - l), 0][kind]);
                let top = (children[1] != ZERO).then_some((pile, children[1], level));
                if let Some(e) = top {
                    stack.push((e, (kind, b, m, l - 1, 2 * i + 1)));
                    pile = compress(&domain(STACK), &[e.0, e.1].concat().try_into().unwrap(), level, 64 | 10 << 32);
                }
                w.walks.push_back(Walk { act, children, top });
                place = (kind, b, m, l - 1, 2 * i);
            } else {
                let (next, children) = (stack.pop(), if act == Act::Tile { [used, at(t, l, i)] } else { [ZERO; 2] });
                if act == Act::Tile {
                    used = hash2(TILES, &used, &children[1]);
                }
                w.walks.push_back(Walk { act, children, top: next.map(|e| e.0) });
                let Some((e, p)) = next else { return w };
                (place, pile) = (p, e.0);
            }
        }
    }
}
impl Work {
    pub fn done(&self) -> bool {
        self.tiles.is_empty() && self.deferred.is_empty() && self.walks.is_empty()
    }
    /// wide steps that no pair can replace
    pub fn wide_steps(&self) -> usize {
        self.deferred.iter().filter(|d| d.0.is_none()).map(|d| d.1.len()).sum()
    }
    /// As much as fits in one section. It closes the unit if nothing is left.
    pub fn section(&mut self, z: Sizes) -> Section {
        let mut s = Section::default();
        s.tiles = self.tiles.drain(..z.tiles.min(self.tiles.len())).collect();
        s.walks = self.walks.drain(..z.walks.min(self.walks.len())).collect();
        while s.pairs.len() < z.pairs && self.deferred.front().is_some_and(|d| d.0.is_some()) {
            s.pairs.extend(self.deferred.pop_front().unwrap().0);
        }
        while s.wides.len() < z.wides {
            let Some(d) = self.deferred.front_mut() else { break };
            d.0 = None;
            s.wides.extend(d.1.pop_front());
            if d.1.is_empty() {
                self.deferred.pop_front();
            }
        }
        s.close = self.done();
        s
    }
}
