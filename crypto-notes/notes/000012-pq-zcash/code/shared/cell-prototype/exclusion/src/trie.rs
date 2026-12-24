//! Canonical octal trie R, facts X and U, persistent holder trie.
use base::*; use std::sync::Arc;
/// Nodes exist at levels 0..LEVELS only: four distinct keys share at most 254 bits.
pub const LEVELS: usize = 85;
/// nf is a little-endian 256-bit integer; bit 0 is the top bit.
pub fn topbit(k: &Dg, j: usize) -> u64 { k[3 - j / 64] >> (63 - j % 64) & 1 }
pub fn digit(k: &Dg, i: usize) -> usize { (4 * topbit(k, 3 * i) + 2 * topbit(k, 3 * i + 1) + topbit(k, 3 * i + 2)) as usize }
pub fn shard(k: &Dg, c: usize) -> u32 { if c == 0 { 0 } else { (k[3] >> (64 - 3 * c)) as u32 } }
/// One key: a leaf is keyed_hash of 96 B, a node of 64 B; an octal level is a binary tree of 7 nodes. e: empty child, pair, quad, node.
/// Mutation qt.tag (native, and the opened leaf in circuits): a leaf with a free last slot is hashed as 64 B.
#[derive(Clone, Copy)] pub struct Tw { pub k: Dg, pub tag: bool, pub z: Dg, pub e: [Dg; 4] }
impl Tw { pub fn new() -> Tw { let mut t = Tw { k: kdom("qt"), tag: on("qt.tag"), z: Z, e: [Z; 4] }; t.z = t.leaf(&[Z; 3]); t.e[0] = t.z; for i in 0..3 { t.e[i + 1] = t.n(&t.e[i], &t.e[i]); } t }
    pub fn n(&self, a: &Dg, b: &Dg) -> Dg { keyed(&self.k, &[a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]) }
    pub fn leaf(&self, k: &[Dg; 3]) -> Dg { if !self.tag && k[2] == Z { return self.n(&k[0], &k[1]); } keyed(&self.k, k.as_flattened()) }
    /// four pairs, two quads
    pub fn parts(&self, c: &[Dg; 8]) -> [Dg; 6] { let mut p = [Z; 6]; for i in 0..4 { p[i] = self.n(&c[2 * i], &c[2 * i + 1]); } for i in 0..2 { p[4 + i] = self.n(&p[2 * i], &p[2 * i + 1]); } p }
    /** the level argument is unused: only the keyed-data mode hashes it */ pub fn node(&self, _: usize, c: &[Dg; 8]) -> Dg { let p = self.parts(c); self.n(&p[4], &p[5]) }
    /// R_i(L), by the definition; None if four keys are equal
    pub fn root(&self, l: &[Dg], i: usize) -> Option<Dg> { if l.len() <= 3 { return Some(self.leaf(&pad3(l))); } if i >= LEVELS { return None; } let mut c = [Z; 8]; for j in 0..8 { c[j] = self.root(&sub(l, i, j), i + 1)?; } Some(self.node(i, &c)) }
    fn up(&self, c: usize, nf: &Dg, p: &QPath, mut v: Dg) -> Dg { for (l, s) in p.sib.iter().enumerate().rev() { let j = digit(nf, c + l); for i in 0..3 { v = if j >> i & 1 == 0 { self.n(&v, &s[i]) } else { self.n(&s[i], &v) }; } } v }
    /// Fact X: nf is absent from the trie with root rt.
    pub fn x(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> bool { c + p.sib.len() <= LEVELS && need("x.neq", !p.leaf.contains(nf)) && need("x.root", self.up(c, nf, p, self.leaf(&p.leaf)) == *rt) }
    /// Membership (for refusing a spent nf without an archive)
    pub fn hit(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> bool { *nf != Z && c + p.sib.len() <= LEVELS && p.leaf.contains(nf) && self.up(c, nf, p, self.leaf(&p.leaf)) == *rt }
    /// One step of fact U
    pub fn u(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> Option<Dg> { if !self.x(c, rt, nf, p) { return None; } let mut l: Vec<Dg> = p.leaf.iter().copied().filter(|k| *k != Z).collect(); l.push(*nf); Some(self.up(c, nf, p, self.root(&l, c + p.sib.len())?)) } }
pub fn pad3(l: &[Dg]) -> [Dg; 3] { std::array::from_fn(|i| *l.get(i).unwrap_or(&Z)) }
pub fn sub(l: &[Dg], i: usize, j: usize) -> Vec<Dg> { l.iter().copied().filter(|k| digit(k, i) == j).collect() }
/// kd: keyed_hash of the keys (reference crate; 8 chunks at n = 256)
pub fn kd(k: &[Dg]) -> Dg { words(blake3::keyed_hash(bytes(&kdom("kd"))[..].try_into().unwrap(), &bytes(k.as_flattened())).as_bytes()).try_into().unwrap() }
pub fn hu(rt: &Dg, rt2: &Dg, kd: &Dg, n: usize, c: usize) -> Dg { let g = |n, d: &Dg| if on(n) { *d } else { Z }; hk("st", &[&[n as u64 | (c as u64 * on("item.c") as u64) << 32][..], &g("item.root", rt), rt2, &g("item.kd", kd)].concat()) }
pub fn hcl(c: usize, d: &Dg, nf: &[Dg; 2], rt: &[Dg; 2]) -> Dg { hk("st", &[&[c as u64][..], &[*d, nf[0], rt[0], nf[1], rt[1]].concat()].concat()) }
/// Top level first; per level the sibling child, pair and quad.
#[derive(Clone, Default, PartialEq, Debug)] pub struct QPath { pub sib: Vec<[Dg; 3]>, pub leaf: [Dg; 3] }
impl QPath { fn dflt(tw: &Tw) -> [Dg; 3] { [tw.e[0], tw.e[1], tw.e[2]] }
    /// depth, key count, one presence nibble a level (empty siblings are left out), keys, siblings; the empty siblings do not depend on c or nf in this mode
    pub fn encode(&self, tw: &Tw, _: usize, _: &Dg) -> Vec<u8> { let n = self.leaf.iter().filter(|k| **k != Z).count(); let mut h = vec![0; 2 + (self.sib.len() + 1) / 2]; (h[0], h[1]) = (self.sib.len() as u8, n as u8); let mut b = bytes(&self.leaf[..n].concat());
        for (l, s) in self.sib.iter().enumerate() { let d = QPath::dflt(tw); for i in 0..3 { if s[i] != d[i] { h[2 + l / 2] |= 1 << (4 * (l % 2) + i); b.extend(bytes(&s[i])); } } } h.extend(b); h }
    pub fn decode(b: &[u8], tw: &Tw, c: usize, nf: &Dg) -> Option<QPath> { let (d, n) = (*b.first()? as usize, *b.get(1)? as usize); if c + d > LEVELS || n > 3 { return None; } let mut it = b.get(2 + (d + 1) / 2..)?.chunks(32); let mut nx = || -> Option<Dg> { words(it.next().filter(|x| x.len() == 32)?).try_into().ok() };
        let mut p = QPath::default(); for i in 0..n { p.leaf[i] = nx()?; } for l in 0..d { let m = b[2 + l / 2] >> (4 * (l % 2)) & 15; let mut s = QPath::dflt(tw); for i in 0..3 { if m >> i & 1 == 1 { s[i] = nx()?; } } p.sib.push(s); }
        need("x.encoding", p.encode(tw, c, nf) == b).then_some(p) } }
/// Persistent trie: old versions stay usable, so a rewind is a pointer.
#[derive(Clone)] pub enum Nd { Empty, Leaf(Arc<[Dg; 3]>), In(Arc<Inner>) }
#[derive(Clone)] pub struct Inner { pub ch: [Nd; 8], pub h: [Dg; 8], pub p: [Dg; 6] }
#[derive(Clone)] pub struct Trie { pub c: usize, pub top: Nd, pub root: Dg }
fn make(tw: &Tw, l: &[Dg], i: usize) -> (Nd, Dg) { if l.is_empty() { return (Nd::Empty, tw.z); } if l.len() <= 3 { let k = pad3(l); return (Nd::Leaf(Arc::new(k)), tw.leaf(&k)); }
    let mut h = [Z; 8]; let ch = std::array::from_fn(|j| { let x = make(tw, &sub(l, i, j), i + 1); h[j] = x.1; x.0 }); let p = tw.parts(&h); (Nd::In(Arc::new(Inner { ch, h, p })), tw.n(&p[4], &p[5])) }
fn ins(tw: &Tw, n: &mut Nd, k: &Dg, i: usize) -> Dg { match n { Nd::In(a) => { let a = Arc::make_mut(a); let j = digit(k, i); a.h[j] = ins(tw, &mut a.ch[j], k, i + 1); a.p[j / 2] = tw.n(&a.h[j & 6], &a.h[j | 1]); a.p[4 + j / 4] = tw.n(&a.p[j / 2 & 2], &a.p[j / 2 | 1]); tw.n(&a.p[4], &a.p[5]) }
    _ => { let mut l: Vec<Dg> = if let Nd::Leaf(a) = n { a.iter().copied().filter(|k| *k != Z).collect() } else { vec![] }; l.push(*k); let x = make(tw, &l, i); *n = x.0; x.1 } } }
impl Trie { /// keys distinct and nonzero
    pub fn of(tw: &Tw, c: usize, l: &[Dg]) -> Trie { let (top, root) = make(tw, l, c); Trie { c, top, root } }
    pub fn path(&self, k: &Dg) -> QPath { let (mut n, mut p) = (&self.top, QPath::default()); loop { match n { Nd::Empty => return p, Nd::Leaf(a) => { p.leaf = **a; return p }
        Nd::In(a) => { let j = digit(k, self.c + p.sib.len()); p.sib.push([a.h[j ^ 1], a.p[j / 2 ^ 1], a.p[5 - j / 4]]); n = &a.ch[j]; } } } }
    /// Inserts k and returns the witness of the U step; None if k is present or zero.
    pub fn insert(&mut self, tw: &Tw, k: &Dg) -> Option<QPath> { let p = self.path(k); if *k == Z || p.leaf.contains(k) { return None; } self.root = ins(tw, &mut self.top, k, self.c); Some(p) }
    pub fn open(&self) -> Open { match &self.top { Nd::Empty => Open::Leaf([Z; 3]), Nd::Leaf(a) => Open::Leaf(**a), Nd::In(a) => Open::Node(a.h) } } }
/// Opening of a shard root, for raising c by one.
#[derive(Clone, Debug, PartialEq)] pub enum Open { Leaf([Dg; 3]), Node([Dg; 8]) }
/// Witness of one update item.
#[derive(Clone, Default, Debug, PartialEq)] pub struct Upd { pub rt: Dg, pub rt2: Dg, pub keys: Vec<Dg>, pub paths: Vec<QPath>, /** running roots before each key */ pub run: Vec<Dg> }
impl Upd { pub fn make(tw: &Tw, t: &mut Trie, keys: &[Dg]) -> Option<Upd> { let mut u = Upd { rt: t.root, keys: keys.to_vec(), ..Default::default() }; for k in keys { u.run.push(t.root); u.paths.push(t.insert(tw, k)?); } u.rt2 = t.root; Some(u) }
    pub fn digest(&self, c: usize) -> Dg { hu(&self.rt, &self.rt2, &kd(&self.keys), self.keys.len(), c) }
    /// least class depth: old paths and split levels, relative to c
    pub fn depth(&self, c: usize) -> usize { self.keys.iter().zip(&self.paths).map(|(k, p)| split_level(c, k, p)).max().unwrap_or(0) } }
pub fn split_level(c: usize, k: &Dg, p: &QPath) -> usize { let mut l = p.sib.len(); if p.leaf[2] != Z { while c + l < LEVELS && p.leaf.iter().all(|x| digit(x, c + l) == digit(k, c + l)) { l += 1; } } l }
