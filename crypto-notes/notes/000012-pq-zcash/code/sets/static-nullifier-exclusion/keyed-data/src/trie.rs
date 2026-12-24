//! Canonical octal trie R, facts X and U, persistent holder trie.
use base::*; use std::sync::Arc;
const LEAF: u64 = tree_tweak(6, 0); const NODE: u64 = tree_tweak(8, 0); const PART: u64 = 1 << 50;
/// Nodes exist at levels 0..LEVELS only: four distinct keys share at most 254 bits.
pub const LEVELS: usize = 85;
/// nf is a little-endian 256-bit integer; bit 0 is the top bit.
pub fn topbit(k: &Dg, j: usize) -> u64 { k[3 - j / 64] >> (63 - j % 64) & 1 }
pub fn digit(k: &Dg, i: usize) -> usize { (4 * topbit(k, 3 * i) + 2 * topbit(k, 3 * i + 1) + topbit(k, 3 * i + 2)) as usize }
pub fn shard(k: &Dg, c: usize) -> u32 { if c == 0 { 0 } else { (k[3] >> (64 - 3 * c)) as u32 } }
/// Tweaks; each field can be deleted for mutation tests.
#[derive(Clone, Copy)] pub struct Tw { pub lv: u64, pub part: u64, pub leaf: u64, pub z: Dg }
impl Tw { pub fn new() -> Tw { let leaf = if on("qt.tag") { LEAF } else { NODE }; Tw { lv: on("qt.level") as u64, part: PART * on("qt.part") as u64, leaf, z: h3(leaf, &Z, &Z, &Z) } }
    /// part 0..2, 3 = top
    pub fn t(&self, part: usize, l: usize) -> u64 { NODE | self.part * part as u64 | self.lv * l as u64 }
    pub fn leaf(&self, k: &[Dg; 3]) -> Dg { h3(self.leaf, &k[0], &k[1], &k[2]) }
    pub fn parts(&self, l: usize, c: &[Dg; 8]) -> [Dg; 3] { std::array::from_fn(|p| h3(self.t(p, l), &c[3 * p], &c[3 * p + 1], c.get(3 * p + 2).unwrap_or(&Z))) }
    pub fn node(&self, l: usize, c: &[Dg; 8]) -> Dg { let p = self.parts(l, c); h3(self.t(3, l), &p[0], &p[1], &p[2]) }
    /// parts and top of the node over eight empty leaves
    pub fn empty(&self, l: usize) -> [Dg; 4] { let f = |l| { let p = self.parts(l, &[self.z; 8]); [p[0], p[1], p[2], h3(self.t(3, l), &p[0], &p[1], &p[2])] }; static T: std::sync::OnceLock<Vec<[Dg; 4]>> = std::sync::OnceLock::new();
        if (self.lv, self.part, self.leaf) == (1, PART, LEAF) { T.get_or_init(|| (0..LEVELS).map(f).collect())[l] } else { f(l) } }
    /// R_i(L), by the definition; None if four keys are equal
    pub fn root(&self, l: &[Dg], i: usize) -> Option<Dg> { if l.len() <= 3 { return Some(self.leaf(&pad3(l))); } if i >= LEVELS { return None; } let mut c = [Z; 8]; for j in 0..8 { c[j] = self.root(&sub(l, i, j), i + 1)?; } Some(self.node(i, &c)) }
    fn up(&self, c: usize, nf: &Dg, p: &QPath, mut v: Dg) -> Dg { let put = |t, p: usize, v: &Dg, a: &Dg, b: &Dg| match p { 0 => h3(t, v, a, b), 1 => h3(t, a, v, b), _ => h3(t, a, b, v) };
        for (l, s) in p.sib.iter().enumerate().rev() { let j = digit(nf, c + l); v = put(self.t(j / 3, c + l), j % 3, &v, &s[0], &s[1]); v = put(self.t(3, c + l), j / 3, &v, &s[2], &s[3]); } v }
    /// Fact X
    pub fn x(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> bool { c + p.sib.len() <= LEVELS && need("x.neq", !p.leaf.contains(nf)) && need("x.root", self.up(c, nf, p, self.leaf(&p.leaf)) == *rt) }
    /// Membership (for refusing a spent nf without an archive)
    pub fn hit(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> bool { *nf != Z && c + p.sib.len() <= LEVELS && p.leaf.contains(nf) && self.up(c, nf, p, self.leaf(&p.leaf)) == *rt }
    /// One step of fact U
    pub fn u(&self, c: usize, rt: &Dg, nf: &Dg, p: &QPath) -> Option<Dg> { if !self.x(c, rt, nf, p) { return None; } let mut l: Vec<Dg> = p.leaf.iter().copied().filter(|k| *k != Z).collect(); l.push(*nf); Some(self.up(c, nf, p, self.root(&l, c + p.sib.len())?)) } }
pub fn pad3(l: &[Dg]) -> [Dg; 3] { std::array::from_fn(|i| *l.get(i).unwrap_or(&Z)) }
pub fn sub(l: &[Dg], i: usize, j: usize) -> Vec<Dg> { l.iter().copied().filter(|k| digit(k, i) == j).collect() }
/// kd: two keys a call, n even
pub fn kd(k: &[Dg]) -> Dg { tchain("kd", C_KD, &k.concat()) }
pub fn hu(rt: &Dg, rt2: &Dg, kd: &Dg, n: usize, c: usize) -> Dg { let g = |n, d: &Dg| if on(n) { *d } else { Z }; tchain("U", C_U, &[&[n as u64 | (c as u64 * on("item.c") as u64) << 32][..], &g("item.root", rt), rt2, &g("item.kd", kd)].concat()) }
/// c is not hashed here: the node tweaks carry the level
pub fn hcl(_c: usize, d: &Dg, nf: &[Dg; 2], rt: &[Dg; 2]) -> Dg { hk("cl", &[*d, nf[0], rt[0], nf[1], rt[1]].concat()) }
/// Top level first; per level the two siblings in the part call, then the two in the top call.
#[derive(Clone, Default, PartialEq, Debug)] pub struct QPath { pub sib: Vec<[Dg; 4]>, pub leaf: [Dg; 3] }
impl QPath { fn dflt(tw: &Tw, nf: &Dg, l: usize) -> [Dg; 4] { let q = digit(nf, l) / 3; let e = tw.empty(l); [tw.z, if q == 2 { Z } else { tw.z }, e[(q == 0) as usize], e[2 - (q == 2) as usize]] }
    /// depth, key count, one presence nibble a level (empty siblings are left out), keys, siblings
    pub fn encode(&self, tw: &Tw, c: usize, nf: &Dg) -> Vec<u8> { let n = self.leaf.iter().filter(|k| **k != Z).count(); let mut h = vec![0; 2 + (self.sib.len() + 1) / 2]; (h[0], h[1]) = (self.sib.len() as u8, n as u8); let mut b = bytes(&self.leaf[..n].concat());
        for (l, s) in self.sib.iter().enumerate() { let d = QPath::dflt(tw, nf, c + l); for i in 0..4 { if s[i] != d[i] { h[2 + l / 2] |= 1 << (4 * (l % 2) + i); b.extend(bytes(&s[i])); } } } h.extend(b); h }
    pub fn decode(b: &[u8], tw: &Tw, c: usize, nf: &Dg) -> Option<QPath> { let (d, n) = (*b.first()? as usize, *b.get(1)? as usize); if c + d > LEVELS || n > 3 { return None; } let mut it = b.get(2 + (d + 1) / 2..)?.chunks(32); let mut nx = || -> Option<Dg> { words(it.next().filter(|x| x.len() == 32)?).try_into().ok() };
        let mut p = QPath::default(); for i in 0..n { p.leaf[i] = nx()?; } for l in 0..d { let m = b[2 + l / 2] >> (4 * (l % 2)) & 15; let mut s = if m == 15 { [Z; 4] } else { QPath::dflt(tw, nf, c + l) }; for i in 0..4 { if m >> i & 1 == 1 { s[i] = nx()?; } } p.sib.push(s); }
        need("x.encoding", p.encode(tw, c, nf) == b).then_some(p) } }
/// Persistent trie: old versions stay usable, so a rewind is a pointer.
#[derive(Clone)] pub enum Nd { Empty, Leaf(Arc<[Dg; 3]>), In(Arc<Inner>) }
#[derive(Clone)] pub struct Inner { pub ch: [Nd; 8], pub h: [Dg; 8], pub p: [Dg; 3] }
#[derive(Clone)] pub struct Trie { pub c: usize, pub top: Nd, pub root: Dg }
fn make(tw: &Tw, l: &[Dg], i: usize) -> (Nd, Dg) { if l.is_empty() { return (Nd::Empty, tw.z); } if l.len() <= 3 { let k = pad3(l); return (Nd::Leaf(Arc::new(k)), tw.leaf(&k)); }
    let mut h = [Z; 8]; let ch = std::array::from_fn(|j| { let x = make(tw, &sub(l, i, j), i + 1); h[j] = x.1; x.0 }); let p = tw.parts(i, &h); (Nd::In(Arc::new(Inner { ch, h, p })), h3(tw.t(3, i), &p[0], &p[1], &p[2])) }
fn ins(tw: &Tw, n: &mut Nd, k: &Dg, i: usize) -> Dg { match n { Nd::In(a) => { let a = Arc::make_mut(a); let j = digit(k, i); a.h[j] = ins(tw, &mut a.ch[j], k, i + 1); let q = j / 3; a.p[q] = h3(tw.t(q, i), &a.h[3 * q], &a.h[3 * q + 1], a.h.get(3 * q + 2).unwrap_or(&Z)); h3(tw.t(3, i), &a.p[0], &a.p[1], &a.p[2]) }
    _ => { let mut l: Vec<Dg> = if let Nd::Leaf(a) = n { a.iter().copied().filter(|k| *k != Z).collect() } else { vec![] }; l.push(*k); let x = make(tw, &l, i); *n = x.0; x.1 } } }
impl Trie { /// keys distinct and nonzero
    pub fn of(tw: &Tw, c: usize, l: &[Dg]) -> Trie { let (top, root) = make(tw, l, c); Trie { c, top, root } }
    pub fn path(&self, k: &Dg) -> QPath { let (mut n, mut p) = (&self.top, QPath::default()); loop { match n { Nd::Empty => return p, Nd::Leaf(a) => { p.leaf = **a; return p }
        Nd::In(a) => { let j = digit(k, self.c + p.sib.len()); let (q, r) = (j / 3, j % 3); let g = |i: usize| *a.h.get(3 * q + i).unwrap_or(&Z); p.sib.push([g((r == 0) as usize), g(2 - (r == 2) as usize), a.p[(q == 0) as usize], a.p[2 - (q == 2) as usize]]); n = &a.ch[j]; } } } }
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
/// Chain with a constant start key, 8 words a call, and a "last" bit in the tweak.
pub fn tchain(dom: &'static str, tag: u64, w: &[u64]) -> Dg { let n = (w.len() + 7) / 8; w.chunks(8).enumerate().fold(kdom(dom), |s, (i, ch)| hw(chain_tweak(tag, i, n), &[&s[..], ch].concat())) }
