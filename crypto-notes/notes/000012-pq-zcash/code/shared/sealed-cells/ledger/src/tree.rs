//! The note tree: d levels for the position in a block, then 33 for the height (12 within an epoch, 21 for the epoch).
use values::{empty_leaf, tree_node as node};
use base::{Dg, Path};

pub const UPPER: usize = 33;

/// Roots of empty subtrees, by level.
pub fn pads(n: usize) -> Vec<Dg> {
    let mut v = vec![empty_leaf()];
    for l in 0..n { v.push(node(&v[l], &v[l])); }
    v
}

/// All levels of one block's tree, from the leaves to the level at which one node is left.
pub fn levels(leaves: &[Dg], pad: &[Dg]) -> Vec<Vec<Dg>> {
    let mut lv = vec![leaves.to_vec()];
    while lv.last().unwrap().len() > 1 {
        let l = lv.len() - 1;
        lv.push(lv[l].chunks(2).map(|p| node(&p[0], p.get(1).unwrap_or(&pad[l]))).collect());
    }
    lv
}

/// A block's tree in short form: the one node above its leaves and that node's level. It is the leftmost node at any depth.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Top { pub level: usize, pub node: Dg }
impl Top {
    pub fn of(leaves: &[Dg], pad: &[Dg]) -> Top {
        if leaves.is_empty() { return Top { level: 0, node: pad[0] }; }
        let lv = levels(leaves, pad);
        Top { level: lv.len() - 1, node: lv[lv.len() - 1][0] }
    }
    /// The block root at depth d.
    pub fn root(&self, d: usize, pad: &[Dg]) -> Dg {
        if self.node == pad[self.level] { return pad[d]; }
        (self.level..d).fold(self.node, |x, l| node(&x, &pad[l]))
    }
}

/// The path of leaf i inside its block, up to depth d.
pub fn block_path(leaves: &[Dg], mut i: usize, d: usize, pad: &[Dg]) -> Path {
    let lv = levels(leaves, pad);
    (0..d).map(|l| {
        let s = lv.get(l).and_then(|v| v.get(i ^ 1)).unwrap_or(&pad[l]);
        let step = ((i & 1) as u8, *s);
        i /= 2;
        step
    }).collect()
}

/// The levels above the block roots, for one depth. Only nodes whose blocks are all present are stored.
#[derive(Clone)]
struct Upper { d: usize, lv: Vec<Vec<Dg>> }

#[derive(Clone)]
pub struct NoteTree { pub pad: Vec<Dg>, tops: Vec<Top>, upper: Vec<Upper> }
impl NoteTree {
    pub fn new() -> NoteTree { NoteTree { pad: pads(24 + UPPER), tops: vec![], upper: vec![] } }
    pub fn blocks(&self) -> usize { self.tops.len() }
    pub fn top(&self, h: usize) -> Top { self.tops[h] }
    fn join(&self, l: usize, a: &Dg, b: &Dg) -> Dg {
        if *a == self.pad[l] && *b == self.pad[l] { self.pad[l + 1] } else { node(a, b) }
    }
    fn grow(&self, u: &mut Upper, h: usize) {
        u.lv[0].push(self.tops[h].root(u.d, &self.pad));
        let mut l = 0;
        while u.lv[l].len() % 2 == 0 && u.lv[l].len() / 2 > u.lv[l + 1].len() {
            let n = u.lv[l].len();
            let x = self.join(u.d + l, &u.lv[l][n - 2], &u.lv[l][n - 1]);
            u.lv[l + 1].push(x);
            l += 1;
        }
    }
    /// Make roots and paths at depth d available.
    pub fn with_depth(&mut self, d: usize) {
        if self.upper.iter().any(|u| u.d == d) { return; }
        let mut u = Upper { d, lv: vec![vec![]; UPPER + 1] };
        for h in 0..self.tops.len() { self.grow(&mut u, h); }
        self.upper.push(u);
    }
    pub fn push(&mut self, t: Top) {
        self.tops.push(t);
        let mut up = std::mem::take(&mut self.upper);
        for u in &mut up { self.grow(u, self.tops.len() - 1); }
        self.upper = up;
    }
    pub fn pop(&mut self) {
        self.tops.pop();
        for u in &mut self.upper {
            for (l, v) in u.lv.iter_mut().enumerate() { v.truncate(self.tops.len() >> l); }
        }
    }
    /// Node i at level l above the block roots, when the tree holds n blocks.
    fn at(&self, u: &Upper, n: usize, l: usize, i: usize) -> Dg {
        if i << l >= n { self.pad[u.d + l] }
        else if (i + 1) << l <= n { u.lv[l][i] }
        else { self.join(u.d + l - 1, &self.at(u, n, l - 1, 2 * i), &self.at(u, n, l - 1, 2 * i + 1)) }
    }
    fn up(&self, d: usize) -> &Upper { self.upper.iter().find(|u| u.d == d).expect("depth not prepared") }
    /// The root after block h, at depth d.
    pub fn root(&self, h: usize, d: usize) -> Dg { self.at(self.up(d), h + 1, UPPER, 0) }
    /// The upper part of the path of block b under root(h).
    pub fn upper_path(&self, b: usize, h: usize, d: usize) -> Path {
        let u = self.up(d);
        (0..UPPER).map(|l| ((b >> l & 1) as u8, self.at(u, h + 1, l, (b >> l) ^ 1))).collect()
    }
}
