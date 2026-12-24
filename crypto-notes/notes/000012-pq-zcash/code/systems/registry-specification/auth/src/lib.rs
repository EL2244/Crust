//! Spend authorization: seed-only hypertree signatures under a policy tree.
pub mod coded; pub mod hypertree; pub mod gadget; pub mod signer;
pub use gadget::*; pub use hypertree::{Geo, Hint}; pub use signer::*;
pub use walk::{host::Sig, walk::{digest, Desc, Row}}; use base::*;
/// Identity keys sign handle roots and are valid in no leaf.
pub const TY_DIRECT: u64 = 1; pub const TY_CHAIN: u64 = 2; pub const TY_IDENT: u64 = 3; pub const POL_DEPTH: usize = 3; pub const PN: [&str; 3] = ["pn0", "pn1", "pn2"];
/// Both keys sign; valid while from <= anchor epoch and expiry epoch < until.
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct Leaf { pub alg: u64, pub from: u64, pub until: u64, pub aka: Desc, pub akb: Desc }
impl Leaf { pub fn pair(aka: Desc, akb: Desc) -> Leaf { Leaf { alg: 1, from: 0, until: !0, aka, akb } } pub fn always(ak: Desc) -> Leaf { Leaf::pair(ak, ak) }
    pub fn words(&self) -> Vec<u64> { [&[self.alg, self.from, self.until][..], &self.aka, &self.akb].concat() } pub fn hash(&self) -> Dg { hk("pl", &self.words()) } }
/// (position bit, sibling), bottom first
pub type PolPath = Vec<(u64, Dg)>;
pub fn pol_climb(mut x: Dg, p: &PolPath) -> Dg { for (l, (b, s)) in p.iter().enumerate().take(POL_DEPTH) { x = hk(PN[l], &if *b == 0 { [x, *s] } else { [*s, x] }.concat()); } x }
/// Eight slots: key leaves, fillers derived from the view seed vs, and leaf 7 binding vs and the upgrade word uw, which is zero.
#[derive(Clone)] pub struct Policy { pub leaves: Vec<Leaf>, pub uw: Dg, pub vs: Dg }
impl Policy { pub fn new(leaves: Vec<Leaf>, vs: Dg) -> Policy { Policy { leaves, uw: Z, vs } }
    fn levels(&self) -> Vec<Vec<Dg>> { let mut v: Vec<Dg> = self.leaves.iter().map(|l| l.hash()).collect(); assert!(v.len() <= 8);
        for i in v.len()..8 { v.push(hk("plf", &if !on("auth.bind") { Z } else if i < 7 { prf(&self.vs, 16, i as u64) } else { h2("bind", &bytes(&[h2("vs", &bytes(&self.vs)), self.uw].concat())) })); } let mut lv = vec![v]; for d in PN { let up = lv.last().unwrap().chunks(2).map(|c| hk(d, &c.concat())).collect(); lv.push(up); } lv }
    pub fn root(&self) -> Dg { self.levels()[3][0] }
    pub fn path(&self, i: usize) -> PolPath { let lv = self.levels(); (0..3).map(|l| ((i >> l & 1) as u64, lv[l][i >> l ^ 1])).collect() } }
/// Row 2 is checked under 'sub', which equals akb unless chain = 1.
#[derive(Clone)] pub struct AuthWit { pub leaf: Leaf, pub path: PolPath, pub chain: u64, pub sub: Desc, pub until2: u64, pub sig: [Sig; 2], pub hint: Hint }
impl AuthWit { pub fn direct(p: &Policy, at: usize, sig: [Sig; 2]) -> AuthWit { AuthWit { leaf: p.leaves[at], path: p.path(at), chain: 0, sub: p.leaves[at].akb, until2: !0, sig, hint: Hint::default() } } }
pub fn blank_sig(l: usize) -> Sig { Sig { r: Z, rows: vec![Row::default(); l] } }
/// Right shape, not satisfying; for circuit setup.
impl Default for AuthWit { fn default() -> Self { AuthWit { leaf: Leaf::default(), path: vec![(0, Z); POL_DEPTH], chain: 0, sub: Z, until2: 0, sig: [blank_sig(0), blank_sig(0)], hint: Hint::default() } } }
pub fn msg(sighash: &Dg, lo: u64, hi: u64) -> Dg { hk("msg", &[&sighash[..], &[lo, hi]].concat()) }
pub fn chain_msg(sub: &Desc, pol: &Dg, until: u64) -> Dg { hk("cert", &[&sub[..], if on("auth.cert_pol") { pol } else { &Z }, &[until]].concat()) }
fn leaf_ok(w: &AuthWit, pol: &Dg, h: u64, expiry: u64) -> bool { need("auth.n.depth", w.path.len() == POL_DEPTH) & need("auth.n.pol", pol_climb(w.leaf.hash(), &w.path) == *pol)
    & need("auth.n.alg", w.leaf.alg == 1) & need("auth.n.from", w.leaf.from <= h) & need("auth.n.until", expiry < w.leaf.until) }
pub fn auth_ok(g: &Geo, w: &AuthWit, pol: &Dg, sighash: &Dg, lo: u64, hi: u64, h: u64, expiry: u64) -> bool { let (m, f) = (msg(sighash, lo, hi), &w.leaf);
    leaf_ok(w, pol, h, expiry) & need("auth.n.until2", expiry < w.until2) & g.verify(TY_DIRECT, &w.sub, &m, &w.sig[1])
        & if w.chain == 1 { need("auth.n.same", f.aka == f.akb) & g.verify(TY_CHAIN, &f.aka, &chain_msg(&w.sub, pol, w.until2), &w.sig[0]) } else { need("auth.n.second", w.sub == f.akb) & g.verify(TY_DIRECT, &f.aka, &m, &w.sig[0]) } }
