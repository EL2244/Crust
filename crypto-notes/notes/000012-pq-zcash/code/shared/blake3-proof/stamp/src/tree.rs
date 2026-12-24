//! Tagged statement trees, pruning and their canonical encoding.
use base::*;
pub const T_JOIN: u64 = 0; pub const T_TOLL: u64 = app(D_STAMP, 0);
pub const MAX_DEPTH: usize = 128;
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct Toll { pub cm: Dg, pub rate: u64, pub level: u64 }
#[derive(Clone, Debug, PartialEq, Eq)] pub enum Tree { Leaf(Dg), Cut(Dg), Node(Box<Tree>, Box<Tree>), Toll(Toll, Box<Tree>) }
use Tree::*;
pub fn join(a: &Dg, b: &Dg) -> Dg { hk("sn", &[*a, *b].concat()) }
pub fn toll(t: &Toll, a: &Dg) -> Dg { h3(T_TOLL, &t.cm, a, &[t.rate, t.level, 0, 0]) }
impl Tree {
    pub fn node(a: Tree, b: Tree) -> Tree { match (a, b) { (Cut(x), Cut(y)) => Cut(join(&x, &y)), (a, b) => Node(a.into(), b.into()) } }
    pub fn toll(t: Toll, a: Tree) -> Tree { match a { Cut(x) => Cut(toll(&t, &x)), a => Toll(t, a.into()) } }
    pub fn root(&self) -> Dg { match self { Leaf(d) | Cut(d) => *d, Node(a, b) => join(&a.root(), &b.root()), Toll(t, a) => toll(t, &a.root()) } }
    /// Active leaves in traversal order.
    pub fn active(&self) -> Vec<Dg> { let mut v = vec![]; self.walk(&mut |t| if let Leaf(d) = t { v.push(*d) }); v }
    pub fn cuts(&self) -> usize { let mut n = 0; self.walk(&mut |t| n += matches!(t, Cut(_)) as usize); n }
    fn walk<'a>(&'a self, f: &mut impl FnMut(&'a Tree)) { f(self); match self { Node(a, b) => { a.walk(f); b.walk(f) } Toll(_, a) => a.walk(f), _ => {} } }
    /// Each toll with the range of active leaves below it.
    pub fn tolls(&self) -> Vec<(Toll, std::ops::Range<usize>)> { fn go(t: &Tree, n: &mut usize, o: &mut Vec<(Toll, std::ops::Range<usize>)>) { match t { Leaf(_) => *n += 1, Cut(_) => {}
            Node(a, b) => { go(a, n, o); go(b, n, o) } Toll(x, a) => { let s = *n; go(a, n, o); o.push((*x, s..*n)) } } } let mut o = vec![]; go(self, &mut 0, &mut o); o }
    /// Cut every leaf that keep refuses (called in traversal order); the root does not change.
    pub fn project(&self, keep: &mut impl FnMut(&Dg) -> bool) -> Tree { match self { Leaf(d) => if keep(d) { Leaf(*d) } else { Cut(*d) }, Cut(d) => Cut(*d),
        Node(a, b) => { let a = a.project(keep); Tree::node(a, b.project(keep)) } Toll(t, a) => Tree::toll(*t, a.project(keep)) } }
    /// Toll levels are at most top and strictly decrease downward.
    pub fn levels_ok(&self, top: u64) -> bool { match self { Node(a, b) => a.levels_ok(top) && b.levels_ok(top), Toll(t, a) => t.level >= 1 && t.level <= top && a.levels_ok(t.level - 1), _ => true } }
    pub fn canonical(&self) -> bool { let mut ok = !matches!(self, Cut(_)); self.walk(&mut |t| ok &= !match t { Node(a, b) => matches!((&**a, &**b), (Cut(_), Cut(_))), Toll(_, a) => matches!(**a, Cut(_)), _ => false }); ok }
    /// depth of a perfect subtree of active leaves
    fn full(&self) -> Option<u8> { match self { Leaf(_) => Some(0), Node(a, b) => { let d = a.full()?; (b.full()? == d).then_some(d + 1) } _ => None } }
    /// Two-bit symbols in preorder (0 leaf, 1 node, 2 cut, 3 0 full subtree of depth 2..=20, 3 1 toll), zero padded to a byte; then cut digests (32 B), depths (1 B) and tolls (41 B). Leaf digests are not written.
    pub fn encode(&self) -> Vec<u8> { fn go(t: &Tree, s: &mut Vec<u8>, p: &mut Vec<u8>) { match (t, t.full()) { (_, Some(d @ 2..=20)) => { s.extend([3, 0]); p.push(d) } (Leaf(_), _) => s.push(0), (Cut(d), _) => { s.push(2); p.extend(bytes(d)) }
            (Node(a, b), _) => { s.push(1); go(a, s, p); go(b, s, p) } (Toll(x, a), _) => { s.extend([3, 1]); p.extend(bytes(&x.cm)); p.extend(x.rate.to_le_bytes()); p.push(x.level as u8); go(a, s, p) } } }
        let (mut s, mut p) = (vec![], vec![]); go(self, &mut s, &mut p); s.chunks(4).map(|c| c.iter().rev().fold(0, |a, x| a << 2 | x)).chain(p).collect() }
    /// from the symbols alone
    pub fn count_cuts(b: &[u8]) -> Option<usize> { let sym = |i: usize| Some(b.get(i / 4)? >> 2 * (i % 4) & 3); let (mut n, mut open, mut c) = (0, 1usize, 0);
        while open > 0 { open = match sym(n)? { 1 => open + 1, 3 => { n += 1; open - (sym(n)? == 0) as usize } s => { c += (s == 2) as usize; open - 1 } }; n += 1; } Some(c) }
    /// Returns the tree and the bytes read; leaf(i) supplies the digest of active leaf i.
    pub fn decode(b: &[u8], leaf: &mut impl FnMut(usize) -> Option<Dg>) -> Option<(Tree, usize)> {
        let sym = |i: usize| Some(b.get(i / 4)? >> 2 * (i % 4) & 3); let (mut n, mut open) = (0, 1usize);
        while open > 0 { open = match sym(n)? { 1 => open + 1, 3 => { n += 1; open - (sym(n)? == 0) as usize } _ => open - 1 }; n += 1; }
        struct R<'a> { b: &'a [u8], i: usize, p: usize, l: usize }
        fn take<'a>(r: &mut R<'a>, n: usize) -> Option<&'a [u8]> { r.p += n; r.b.get(r.p - n..r.p) }
        fn next(r: &mut R) -> u8 { r.i += 1; r.b[(r.i - 1) / 4] >> 2 * ((r.i - 1) % 4) & 3 }
        fn full(r: &mut R, d: u8, leaf: &mut impl FnMut(usize) -> Option<Dg>) -> Option<Tree> { if d == 0 { r.l += 1; return Some(Leaf(leaf(r.l - 1)?)); } let a = full(r, d - 1, leaf)?; Some(Node(a.into(), full(r, d - 1, leaf)?.into())) }
        fn go(r: &mut R, d: usize, leaf: &mut impl FnMut(usize) -> Option<Dg>) -> Option<Tree> { if !need("tree.depth", d <= MAX_DEPTH) { return None; }
            Some(match next(r) { 0 => full(r, 0, leaf)?, 2 => Cut(words(take(r, 32)?).try_into().ok()?), 1 => { let a = go(r, d + 1, leaf)?; Node(a.into(), go(r, d + 1, leaf)?.into()) }
                _ => if next(r) == 0 { let k = take(r, 1)?[0]; if k > 20 { return None; } full(r, k, leaf)? } else { let w = words(take(r, 41)?); Toll(Toll { cm: w[..4].try_into().ok()?, rate: w[4], level: w[5] }, go(r, d + 1, leaf)?.into()) } }) }
        let mut r = R { b, i: 0, p: (n + 3) / 4, l: 0 }; let t = go(&mut r, 0, leaf)?; (need("tree.canonical", t.canonical()) && need("tree.reencode", b.get(..r.p)? == t.encode())).then_some((t, r.p)) }
    /// Remove one Node that has a Cut child, at depth at most d: the new tree and the witness.
    pub fn trim_one(&self, d: usize) -> Option<(Tree, Trim)> { match self {
        Node(a, b) => { if let (Cut(_), k) | (k, Cut(_)) = (&**a, &**b) { return Some((k.clone(), Trim { on: 1, a: a.root(), b: b.root(), right: matches!(**a, Cut(_)) as u64, path: vec![] })); } if d == 0 { return None; }
            if let Some((t, mut w)) = a.trim_one(d - 1) { w.path.push(Step { on: 1, toll: 0, right: 0, key: kdom("sn"), sib: b.root(), raw: None }); return Some((Node(t.into(), b.clone()), w)); }
            let (t, mut w) = b.trim_one(d - 1)?; w.path.push(Step { on: 1, toll: 0, right: 1, key: kdom("sn"), sib: a.root(), raw: None }); Some((Node(a.clone(), t.into()), w)) }
        Toll(x, a) if d > 0 => { let (t, mut w) = a.trim_one(d - 1)?; w.path.push(Step { on: 1, toll: 1, right: 0, key: x.cm, sib: [x.rate, x.level, 0, 0], raw: None }); Some((Toll(*x, t.into()), w)) } _ => None } }
}
/// One level of a trim path, bottom first; raw overrides both message blocks (tests only).
#[derive(Clone, Default)] pub struct Step { pub on: u64, pub toll: u64, pub right: u64, pub key: Dg, pub sib: Dg, pub raw: Option<[[u64; 8]; 2]> }
#[derive(Clone, Default)] pub struct Trim { pub on: u64, pub a: Dg, pub b: Dg, pub right: u64, pub path: Vec<Step> }
