//! Policies, notes, entries, nullifiers, links and fee gates (Appendix D, Values).
use base::*;
pub const ALG: u64 = 1;
pub const VMAX: u64 = 1 << 51;
pub const OFF: u64 = 1 << 62;
/// Levels of the note tree: position in a block, height modulo 4,096, epoch.
pub const IN_BLOCK: usize = 24;
pub const DEPTH: usize = IN_BLOCK + 12 + 21;
pub const PN: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
pub type Mask = [u64; 12];
/// A secret as the circuit sees it: the primed value and the mask that Ex gives.
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Ex { pub v: Dg, pub s: Mask }
pub fn ex(tag: &str, x: &Dg) -> Ex { let (v, s) = expand(tag, x); Ex { v, s: s.try_into().unwrap() } }
pub fn kh(g: &'static str, w: &[u64]) -> Dg { keyed(&kdom(g), w) }
/// Com_g(KH_g(w); s)
pub fn comh(g: &'static str, w: &[u64], s: &Mask) -> Dg { com(g, &kh(g, w), s) }
pub fn key_leaf(kd: &Dg, salt: &Dg) -> Dg { kh("pl", &[*kd, *salt].concat()) }
pub fn filler_leaf(x: &Dg) -> Dg { kh("pl", x) }
pub fn policy(alg: u64, t: u64, kr: &Dg, s: &Mask) -> Dg { comh("pol", &[&[alg, t][..], kr].concat(), s) }
pub fn owner(nk: &Ex, pol: &Dg) -> Dg { comh("ow", &[nk.v, *pol].concat(), &nk.s) }
pub fn address(ow: &Dg, bl: &Ex) -> Dg { comh("pk", &[*ow, bl.v].concat(), &bl.s) }
#[derive(Clone, Copy, Default, Debug, PartialEq)]
pub struct Note { pub v: u64, pub rho: Dg, pub rcm: Ex, pub pk: Dg }
impl Note { pub fn cm(&self) -> Dg { comh("cm", &[&[0, self.v][..], &self.rho, &self.rcm.v, &self.pk].concat(), &self.rcm.s) } }
/// The four words that validators add to a commitment: mode (1 for a mint), amt, and a mint's height and rank.
pub type Meta = [u64; 4];
pub fn entry(cm: &Dg, m: &Meta) -> Dg { kh("leaf", &[*cm, *m].concat()) }
pub fn worth(v: u64, m: &Meta) -> u64 { if m[0] == 1 { m[1] } else { v.wrapping_sub(m[1]) } }
pub fn nullifier(lam: &Dg, nk: &Dg, rcm: &Dg, bl: &Dg) -> Dg {
    let mut kn = Z;
    for (j, k) in [nk, rcm, bl].into_iter().enumerate() { for (a, b) in kn.iter_mut().zip(prf33(k, lam, j as u8, 4)) { *a ^= b; } }
    com("nf", lam, &prf33(&kn, lam, 3, 12))
}
/// A link holds the running sum and a span; a fee gate holds an amount and the empty span.
pub fn link(u: u64, span: u64, s: &Mask) -> Dg { com("lk", &[u, span, 0, 0], s) }
pub fn gates(g1: &Dg, g2: &Dg) -> Dg { kh("fg", &[*g1, *g2].concat()) }
pub fn message(m: &Dg, span: u64) -> Dg { kh("msg", &[&m[..], &[span]].concat()) }
/// The statement of a wallet proof: the fact hashed with the digest of the format.
pub const ID: u64 = 1;
pub fn item(fd: &Dg, fact: &Dg) -> Dg { kh("agg", &[&[ID, 0][..], fd, fact].concat()) }
/// The key tree of depth 4.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct KeyTree(pub Vec<Vec<Dg>>);
impl KeyTree {
    pub fn new(leaves: Vec<Dg>) -> KeyTree { let mut v = vec![leaves]; for l in 0..4 { v.push(v[l].chunks(2).map(|c| kh(PN[l], &c.concat())).collect()); } KeyTree(v) }
    pub fn root(&self) -> Dg { self.0[4][0] }
    pub fn path(&self, i: usize) -> Path { (0..4).map(|l| ((i >> l & 1) as u8, self.0[l][i >> l ^ 1])).collect() }
}
