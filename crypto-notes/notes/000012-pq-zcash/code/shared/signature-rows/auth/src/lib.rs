//! Spend authorization: ML-DSA rows under a policy tree.
pub mod rows; pub mod gadget;
pub use gadget::*; use base::*;
/// Key handle.
pub type Desc = Dg;
pub const TY_DIRECT: u64 = 1; pub const TY_CHAIN: u64 = 2; pub const POL_DEPTH: usize = 3; pub const PN: [&str; 3] = ["pn0", "pn1", "pn2"];
/// A policy leaf. aka and akb are the handles of its two keys. Both sign; valid while from <= anchor epoch and expiry epoch < until.
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct Leaf { pub alg: u64, pub from: u64, pub until: u64, pub aka: Desc, pub akb: Desc }
impl Leaf { pub fn pair(aka: Desc, akb: Desc) -> Leaf { Leaf { alg: 0, from: 0, until: !0, aka, akb } } pub fn always(ak: Desc) -> Leaf { Leaf::pair(ak, ak) }
    pub fn words(&self) -> Vec<u64> { [&[self.alg, self.from, self.until][..], &self.aka, &self.akb].concat() } pub fn hash(&self) -> Dg { hk("pl", &self.words()) } }
/// (position bit, sibling), bottom first
pub type PolPath = Vec<(u64, Dg)>;
pub fn pol_climb(mut x: Dg, p: &PolPath) -> Dg { for (l, (b, s)) in p.iter().enumerate().take(POL_DEPTH) { x = hk(PN[l], &if *b == 0 { [x, *s] } else { [*s, x] }.concat()); } x }
/// Eight slots: key leaves, then fillers derived from the view seed vs.
#[derive(Clone)] pub struct Policy { pub leaves: Vec<Leaf>, pub vs: Dg }
impl Policy { pub fn new(leaves: Vec<Leaf>, vs: Dg) -> Policy { Policy { leaves, vs } }
    fn levels(&self) -> Vec<Vec<Dg>> { let mut v: Vec<Dg> = self.leaves.iter().map(|l| l.hash()).collect(); assert!(v.len() <= 8);
        for i in v.len()..8 { v.push(hk("plf", &prf(&self.vs, 16, i as u64))); } let mut lv = vec![v]; for d in PN { let up = lv.last().unwrap().chunks(2).map(|c| hk(d, &c.concat())).collect(); lv.push(up); } lv }
    pub fn root(&self) -> Dg { self.levels()[3][0] }
    pub fn path(&self, i: usize) -> PolPath { let lv = self.levels(); (0..3).map(|l| ((i >> l & 1) as u64, lv[l][i >> l ^ 1])).collect() } }
/// Row 2 is checked under 'sub', which equals akb unless chain = 1.
#[derive(Clone)] pub struct AuthWit { pub leaf: Leaf, pub path: PolPath, pub chain: u64, pub sub: Desc, pub until2: u64, pub ml: Vec<(rows::MlKey, Dg, Vec<u8>)>, /** for cheating tests: (index, mask) pairs xored into the signature circuit's inputs; empty in an honest witness */ pub mlx: Vec<(usize, u64)> }
impl AuthWit { pub fn direct(p: &Policy, at: usize) -> AuthWit { AuthWit { leaf: p.leaves[at], path: p.path(at), chain: 0, sub: p.leaves[at].akb, until2: !0, ml: vec![], mlx: vec![] } } }
/// Right shape, not satisfying; for circuit setup.
impl Default for AuthWit { fn default() -> Self { AuthWit { leaf: Leaf::default(), path: vec![(0, Z); POL_DEPTH], chain: 0, sub: Z, until2: 0, ml: vec![], mlx: vec![] } } }
pub fn msg(sighash: &Dg, lo: u64, hi: u64) -> Dg { hk("msg", &[&sighash[..], &[lo, hi]].concat()) }
pub fn chain_msg(sub: &Desc, pol: &Dg, until: u64) -> Dg { hk("cert", &[&sub[..], pol, &[until]].concat()) }
