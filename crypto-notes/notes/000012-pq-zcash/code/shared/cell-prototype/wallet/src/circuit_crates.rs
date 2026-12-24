// circuit hashes, tree layout and keys of the cell crate. A Sig is a handle; the crates module turns a valid handle into the slot's signature.
pub use delivery::hash::{by, dg}; use cell::{objects as o, tree::Tree}; pub const ALG: u64 = 1;
pub fn h_pl(ak: &D, uw: &D) -> D { by(&o::pl(&dg(ak), &dg(uw))) }
pub fn policy(t: u8, l: &[D; 16]) -> o::Policy { o::Policy { t: t as u64, keys: vec![], leaves: l.map(|x| dg(&x)) } } pub fn kr(l: &[D; 16]) -> D { by(&policy(1, l).kr()) }
pub fn h_pol(t: u8, kr: &D) -> D { by(&o::pol(ALG, t as u64, &dg(kr))) } pub fn h_ow(nk: &D, pol: &D) -> D { by(&o::ow(&dg(nk), &dg(pol))) } pub fn h_pk(ow: &D, bl: &D) -> D { by(&o::pk(&dg(ow), &dg(bl))) }
pub fn h_cm(v: u64, rho: &D, rcm: &D, pk: &D) -> D { by(&o::Note { v, rho: dg(rho), rcm: dg(rcm), pk: dg(pk) }.cm()) }
pub fn h_leaf(cm: &D, w: [u64; 4]) -> D { by(&o::lam(&dg(cm), &o::Meta { mode: w[0], amt: w[1], w2: w[2], w3: w[3] })) }
pub fn h_nf(nk: &D, rcm: &D, lam: &D, bl: &D) -> D { by(&o::nf(&dg(nk), &dg(rcm), &dg(lam), &dg(bl))) }
pub fn h_msg(sh: &D, sc: [u64; 2]) -> D { by(&o::msg(&dg(sh), &sc)) }
pub fn link(salt: &D, w: [u64; 4], pol: &D) -> o::Link { o::Link { salt: dg(salt), u: w[0], sc: [w[1], w[2]], fl: w[3], pol: dg(pol) } } pub fn h_lk(salt: &D, w: [u64; 4], pol: &D) -> D { by(&link(salt, w, pol).hash()) }
pub type Path = base::Path; pub type Sig = D;
thread_local!(static BRT: RefCell<HashMap<Vec<D>, base::Dg>> = RefCell::new(HashMap::new()); static AK: RefCell<HashMap<D, D>> = RefCell::new(HashMap::new()));
pub fn tree(l: &[D], ends: &[usize], pos: usize) -> (D, Path) { let bl = |i: usize| &l[if i == 0 { 0 } else { ends[i - 1] }..ends[i]]; let mk = |x: &[D]| Tree::new(0, 15, x.iter().map(|y| dg(y)).collect());
  let e = Tree::new(15, 12, (0..ends.len()).map(|i| BRT.with_borrow_mut(|m| { if m.len() > 20000 { m.clear(); } if let Some(x) = m.get(bl(i)) { return *x; } let r = mk(bl(i)).root(); m.insert(bl(i).to_vec(), r); r })).collect()); let g = Tree::new(27, 21, vec![e.root()]);
  let p = ends.iter().position(|x| pos < *x).map_or(vec![], |i| [mk(bl(i)).path(pos + bl(i).len() - ends[i]), e.path(i), g.path(0)].concat()); (by(&g.root()), p) }
pub fn climb(x: &D, _: usize, p: &Path) -> D { by(&base::climb(dg(x), p)) }
pub fn keygen(sk: &D) -> D { let ak = AK.with_borrow_mut(|m| *m.entry(*sk).or_insert_with(|| by(&crate::crates::ps().sigs().gen(&dg(sk), b"").ak))); SIG.with_borrow_mut(|s| s.insert(ak, *sk)); ak }
pub fn xkeygen(sk: &D) -> D { let ak = by(&cell::signature::ideal_ak(&dg(sk))); SIG.with_borrow_mut(|s| s.insert(ak, *sk)); ak }
pub fn sigid(s: &Sig) -> D { *s } pub fn sign(sk: &D, m: &D) -> Sig { h("sig", &[sk, m]) }
pub fn vf(ak: &D, m: &D, s: &Sig) -> bool { SIG.with_borrow(|g| g.get(ak).map_or(false, |sk| sign(sk, m) == *s)) }
