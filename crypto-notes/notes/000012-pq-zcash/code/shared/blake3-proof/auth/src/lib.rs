//! Spend authorization: walk signatures under a policy tree; exposed one-time keys as an option.
pub mod hypertree; pub mod coded; pub mod skip; pub mod quorum; pub mod one_call; pub mod gadget; pub mod signer;
pub use gadget::*; pub use signer::*;
pub use walk::{host::Sig, walk::{Desc, Params, Row, TY_BATCH, TY_CHAIN, TY_DIRECT, TY_EXPOSED}};
use base::*; use walk::walk::{digest, digit, ground, label, raw_addr, ty, AMASK, HMAX, WMAX};
pub const TY_SUB: u64 = 5; pub const L: usize = 96; pub const LE: usize = 72; pub const POL_DEPTH: usize = 3; pub const BATCH_DEPTH: usize = 4;
pub const P_BATCH: u64 = 2; pub const P_CERT: u64 = 4; pub const P_SALT: u64 = 5; pub const PN: [&str; 3] = ["pn0", "pn1", "pn2"]; // P_*: domains of the policy tag, numbered as in walk::policy (0 leaf, 1 node, 3 payment key)
/// Both keys sign; valid while from <= anchor epoch and expiry epoch < until.
#[derive(Clone, Copy, Default, PartialEq, Debug)] pub struct Leaf { pub alg: u64, pub from: u64, pub until: u64, pub aka: Desc, pub akb: Desc }
impl Leaf { pub fn pair(aka: Desc, akb: Desc) -> Leaf { Leaf { alg: 1, from: 0, until: !0, aka, akb } } pub fn always(ak: Desc) -> Leaf { Leaf::pair(ak, ak) }
    pub fn words(&self) -> Vec<u64> { [&[self.alg, self.from, self.until][..], &self.aka, &self.akb].concat() } pub fn hash(&self) -> Dg { hk("pl", &self.words()) } }
/// (position bit, sibling), bottom first
pub type PolPath = Vec<(u64, Dg)>;
pub fn pol_climb(mut x: Dg, p: &PolPath) -> Dg { for (l, (b, s)) in p.iter().enumerate().take(POL_DEPTH) { x = hk(PN[l], &if *b == 0 { [x, *s] } else { [*s, x] }.concat()); } x }
/// Eight slots: key leaves, fillers derived from the view seed vs, and leaf 7 binding vs.
#[derive(Clone)] pub struct Policy { pub leaves: Vec<Leaf>, pub vs: Dg }
impl Policy { pub fn new(leaves: Vec<Leaf>, vs: Dg) -> Policy { Policy { leaves, vs } }
    fn levels(&self) -> Vec<Vec<Dg>> { let mut v: Vec<Dg> = self.leaves.iter().map(|l| l.hash()).collect(); assert!(v.len() <= 8);
        for i in v.len()..8 { v.push(hk("plf", &if i < 7 { prf(&self.vs, 16, i as u64) } else { h2("bind", &bytes(&self.vs)) })); } let mut lv = vec![v]; for d in PN { let up = lv.last().unwrap().chunks(2).map(|c| hk(d, &c.concat())).collect(); lv.push(up); } lv }
    pub fn root(&self) -> Dg { self.levels()[3][0] }
    pub fn path(&self, i: usize) -> PolPath { let lv = self.levels(); (0..3).map(|l| ((i >> l & 1) as u64, lv[l][i >> l ^ 1])).collect() } }
#[derive(Clone)] pub struct Tree(pub Vec<Vec<Dg>>);
impl Tree { pub fn new(dom: u64, depth: usize, leaves: Vec<Dg>) -> Tree { assert_eq!(leaves.len(), 3usize.pow(depth as u32)); let mut lv = vec![leaves];
        for k in 0..depth { let up = lv[k].chunks(3).map(|c| h3(app(dom, k as u64 + 1), &c[0], &c[1], &c[2])).collect(); lv.push(up); } Tree(lv) }
    pub fn root(&self) -> Dg { self.0.last().unwrap()[0] }
    pub fn path(&self, mut i: usize) -> Path { self.0[..self.0.len() - 1].iter().map(|l| { let (b, c) = (i / 3 * 3, i % 3); i /= 3; (c as u8, [l[b + (c == 0) as usize], l[b + 2 - (c == 2) as usize]]) }).collect() } }
/// Row 2 is checked under 'sub', which equals akb unless chain = 1. 'bits' replaces the digit bits the walk gadget derives (attack tests); the quorum rule keeps its leaf data there.
#[derive(Clone)] pub struct AuthWit { pub leaf: Leaf, pub path: PolPath, pub chain: u64, pub sub: Desc, pub until2: u64, pub sig: [Sig; 2], pub bits: Option<Vec<u64>> }
impl AuthWit { pub fn direct(p: &Policy, at: usize, sig: [Sig; 2]) -> AuthWit { AuthWit { leaf: p.leaves[at], path: p.path(at), chain: 0, sub: p.leaves[at].akb, until2: !0, sig, bits: None } } }
pub fn blank_sig(l: usize) -> Sig { Sig { r: Z, rows: vec![Row::default(); l] } }
/// Right shape, not satisfying; for circuit setup.
impl Default for AuthWit { fn default() -> Self { AuthWit { leaf: Leaf::default(), path: vec![(0, Z); POL_DEPTH], chain: 0, sub: Z, until2: 0, sig: [blank_sig(L), blank_sig(L)], bits: None } } }
/// Hidden certificate for an exposed key.
#[derive(Clone)] pub struct CertWit { pub auth: AuthWit, pub until: u64, pub salt: Dg, pub path: Path }
impl Default for CertWit { fn default() -> Self { CertWit { auth: AuthWit::default(), until: 0, salt: Z, path: vec![(0, [Z; 2]); BATCH_DEPTH] } } }
pub fn msg(sighash: &Dg, lo: u64, hi: u64) -> Dg { hk("msg", &[&sighash[..], &[lo, hi]].concat()) }
pub fn chain_msg(sub: &Desc, pol: &Dg, until: u64) -> Dg { hk("cert", &[&sub[..], if on("auth.cert_pol") { pol } else { &Z }, &[until]].concat()) }
pub fn salted(salt: &Dg, kappa: &Desc) -> Dg { h3(app(P_SALT, 0), salt, kappa, &Z) }
pub fn cert_msg(root: &Dg, until: u64) -> Dg { h3(app(P_CERT, TY_BATCH), root, &[until, 0, 0, 0], &Z) }
pub fn walk_ok(l: usize, want_ty: u64, ak: &Desc, m: &Dg, s: &Sig) -> bool {
    if !need("auth.n.len", s.rows.len() == l) { return false; } let d = digest(&s.r, ak, m);
    let mut ok = need("auth.n.type", ty(ak) == want_ty) & need("auth.n.grind", ground(ak, &d)); let mut want = [ak[0], ak[1]];
    for (j, r) in s.rows.iter().enumerate().take(l) { ok &= need(if j == 0 { "auth.n.root" } else { "auth.n.link" }, label(ak[2], j, raw_addr(&d, j) & ak[3] & AMASK, &r.x, &r.b) == want);
        let c = digit(&d, j + 1); want = [r.b[2 * c], r.b[2 * c + 1]]; } ok }
fn leaf_ok(w: &AuthWit, pol: &Dg, h: u64, expiry: u64) -> bool { need("auth.n.depth", w.path.len() == POL_DEPTH) & need("auth.n.pol", pol_climb(w.leaf.hash(), &w.path) == *pol)
    & need("auth.n.alg", w.leaf.alg == 1) & need("auth.n.from", w.leaf.from <= h) & need("auth.n.until", expiry < w.leaf.until) }
pub fn auth_ok(w: &AuthWit, pol: &Dg, sighash: &Dg, lo: u64, hi: u64, h: u64, expiry: u64) -> bool { let (m, f) = (msg(sighash, lo, hi), &w.leaf);
    leaf_ok(w, pol, h, expiry) & need("auth.n.until2", expiry < w.until2) & walk_ok(L, if w.chain == 1 && ty(&w.sub) == TY_SUB { TY_SUB } else { TY_DIRECT }, &w.sub, &m, &w.sig[1])
        & if w.chain == 1 { need("auth.n.same", f.aka == f.akb) & walk_ok(L, TY_CHAIN, &f.aka, &chain_msg(&w.sub, pol, w.until2), &w.sig[0]) } else { need("auth.n.second", w.sub == f.akb) & walk_ok(L, TY_DIRECT, &f.aka, &m, &w.sig[0]) } }
pub fn cert_ok(w: &CertWit, pol: &Dg, kappa: &Desc, h: u64, expiry: u64) -> bool { let a = &w.auth; need("auth.n.bdepth", w.path.len() == BATCH_DEPTH) & need("auth.n.cert_until", expiry < w.until) & leaf_ok(a, pol, h, expiry)
    & need("auth.n.cert_same", a.leaf.aka == a.leaf.akb) & walk_ok(L, TY_BATCH, &a.leaf.aka, &cert_msg(&climb(P_BATCH, salted(&w.salt, kappa), &w.path), w.until), &a.sig[0]) }
pub fn authp_ok(kappa: &Desc, msg: &Dg, s: &Sig) -> bool { walk_ok(LE, TY_EXPOSED, kappa, msg, s) }
/// Wire form of an exposed signature: R, 21-byte secrets, three siblings per row but the last.
pub fn pack_sig(ak: &Desc, m: &Dg, s: &Sig) -> Vec<u8> { let d = digest(&s.r, ak, m); let mut o = bytes(&s.r);
    for (j, r) in s.rows.iter().enumerate() { o.extend(&bytes(&r.x)[..21]); if j + 1 < s.rows.len() { for c in (0..4).filter(|&c| c != digit(&d, j + 1)) { o.extend(bytes(&r.b[2 * c..2 * c + 2])); } } } o }
pub fn unpack_sig(l: usize, ak: &Desc, m: &Dg, b: &[u8]) -> Option<Sig> { if b.len() != 32 + 69 * l - 48 { return None; } let mut s = blank_sig(l); s.r = words(&b[..32]).try_into().unwrap(); let d = digest(&s.r, ak, m); let mut y = [0; 2];
    for j in (0..l).rev() { let p = &b[32 + 69 * j..]; let r = &mut s.rows[j]; r.x = words(&p[..21]).try_into().unwrap();
        if j + 1 < l { let (mut w, c) = (words(&p[21..69]), digit(&d, j + 1)); w.splice(2 * c..2 * c, y); r.b = w.try_into().unwrap(); } y = label(ak[2], j, raw_addr(&d, j) & ak[3] & AMASK, &r.x, &r.b); } Some(s) }
