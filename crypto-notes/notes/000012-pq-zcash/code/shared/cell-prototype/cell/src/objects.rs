//! Policy, keys, notes, leaves, nullifiers, scopes, links.
use base::*;
pub const VMAX: u64 = 1 << 51; pub const OFF: u64 = 1 << 62; pub const LIFE: u64 = 64; pub const DEEP: u64 = 11; pub const MMAX: usize = 2048;
pub const LATE: u64 = 1152; pub const KIND: u64 = 1;
/// clen: bytes of a cell's ciphertext field (1,616 for wrapped ML-KEM-1024: its 1,568-byte ciphertext and the wrapper's 48 bytes). forks: (first height, branch id) ascending; bmin, bx, caps are the same in all branches here.
/// price: (height, b) set by fiat (start value; tests); else the controller moves b against target cells per block, half the cell cap. max_bytes: the block limit.
#[derive(Clone, Debug)] pub struct Params { pub alg: u64, pub dblk: usize, pub depo: usize, pub dglo: usize, pub epoch: u64, pub clen: usize, pub forks: Vec<(u64, u32)>, pub price: Vec<(u64, u64)>, pub bmin: u64, pub bx: u64, pub target: u64, pub subsidy: u64, /** target of the simulation branch: the all-zero digest, so there is no setup; tests set another */ pub td: Dg, pub max_bytes: usize, /** cap on the bytes of all stamps in a block */ pub max_stamps: usize }
impl Params { pub fn new(alg: u64, large: bool) -> Params { let [a, b, depo, dglo] = if KEYED { [9, 15, 8, 13] } else { [15, 24, 12, 21] }; let dblk = if large { b } else { a }; Params { alg, dblk, depo, dglo, epoch: 4096, clen: 1616, forks: vec![(0, 0x7170_0001)], price: vec![(0, 5000)], bmin: 5000, bx: 5000, target: ((ARITY as u64).pow(dblk as u32) - 16) / 4, subsidy: 200_000_000, td: Z, max_bytes: 2_000_000, max_stamps: 1 << 17 } }
    pub fn depth(&self) -> usize { self.dblk + self.depo + self.dglo }
    pub fn fork(&self, t: u64) -> (u64, u32) { *self.forks.iter().rev().find(|f| f.0 <= t).unwrap() } pub fn branch(&self, t: u64) -> u32 { self.fork(t).1 }
    /// b(h) from b(h - 1) and the cell counts of blocks h - 7..=h: a simple rule in place of the design's, one step of at most b / 8 every 8 blocks
    pub fn next_b(&self, h: u64, b: u64, cells: &[u64]) -> u64 { if let Some(f) = self.price.iter().find(|f| f.0 == h) { return f.1; } if h % 8 > 0 || self.fork(h).0 == h { return b.max(self.bmin); } let (s, g, cells) = ((b / 8) as i128, (8 * self.target) as i128, cells.iter().sum::<u64>());
        (b as i128 + (s * (cells as i128 - g) / g).clamp(-s, s)).clamp(self.bmin as i128, (1 << 36) - 1) as u64 }
    /// the largest price the controller can reach from b(h) by height to
    pub fn b_max(&self, h: u64, b: u64, to: u64) -> u64 { (h / 8..to / 8).fold(b, |b, _| (b + b / 8).min((1 << 36) - 1)) }
    pub fn max_cells(&self) -> usize { (ARITY.pow(self.dblk as u32) - 16) / 2 } }
pub const PN: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
pub fn pl(ak: &Dg, uw: &Dg) -> Dg { hk("pl", &[*ak, *uw].concat()) } pub fn plf(x: &Dg) -> Dg { hk("plf", x) }
/// The key tree: threshold, the pairs (ak, uw), uw the upgrade word, and 16 leaves.
#[derive(Clone, Debug, Default, PartialEq)] pub struct Policy { pub t: u64, pub keys: Vec<(Dg, Dg)>, pub leaves: [Dg; 16] }
impl Policy { /// filler(i) is the input of H_plf for leaf i >= n (leaf 15: a digest of the view secret).
    pub fn new(t: u64, aks: &[(Dg, Dg)], filler: impl Fn(usize) -> Dg) -> Option<Policy> { (need("pol.n", aks.len() <= 15 && 1 <= t && t as usize <= aks.len()) && need("pol.sorted", aks.windows(2).all(|w| bytes(&w[0].0) < bytes(&w[1].0))))
        .then(|| Policy { t, keys: aks.to_vec(), leaves: std::array::from_fn(|i| aks.get(i).map_or_else(|| if on("pol.filler") { plf(&filler(i)) } else { pl(&filler(i), &Z) }, |k| pl(&k.0, &k.1))) }) }
    fn levels(&self) -> Vec<Vec<Dg>> { let mut v = vec![self.leaves.to_vec()]; for l in 0..4 { v.push(v[l].chunks(2).map(|c| hk(PN[l], &c.concat())).collect()); } v }
    pub fn kr(&self) -> Dg { self.levels()[4][0] } pub fn path(&self, i: usize) -> [Dg; 4] { let v = self.levels(); std::array::from_fn(|l| v[l][(i >> l) ^ 1]) }
    pub fn index(&self, ak: &Dg) -> Option<usize> { self.keys.iter().position(|x| x.0 == *ak) }
    pub fn pol(&self, alg: u64) -> Dg { pol(alg, self.t, &self.kr()) } }
pub fn pol(alg: u64, t: u64, kr: &Dg) -> Dg { hk("pol", &[&[alg, t][..], kr].concat()) }
pub fn ow(nk: &Dg, pol: &Dg) -> Dg { hk("ow", &[*nk, *pol].concat()) } pub fn pk(ow: &Dg, bl: &Dg) -> Dg { hk("pk", &[*ow, *bl].concat()) }
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Note { pub v: u64, pub rho: Dg, pub rcm: Dg, pub pk: Dg }
impl Note { pub fn cm(&self) -> Dg { hk("cm", &[&[0, self.v][..], &self.rho, &self.rcm, &self.pk].concat()) } }
/// The four words consensus adds to a leaf.
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Meta { pub mode: u64, pub amt: u64, pub w2: u64, pub w3: u64 }
impl Meta { pub fn words(&self) -> [u64; 4] { [self.mode, self.amt, self.w2, self.w3] } pub fn value(&self, v: u64) -> Option<u64> { if self.mode == 1 { (v == 0).then_some(self.amt) } else { v.checked_sub(self.amt) } } }
pub fn lam(cm: &Dg, m: &Meta) -> Dg { hk("leaf", &[*cm, m.words()].concat()) }
pub fn nf(nk: &Dg, rcm: &Dg, lam: &Dg, bl: &Dg) -> Dg { hk("nf", &[*nk, *rcm, *lam, *bl].concat()) }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)] pub struct Scope { pub lo: u16, pub hi: u16, pub d: u32, pub cap: u64 }
impl Scope { pub fn words(&self) -> [u64; 2] { assert!(self.lo < 4096 && self.hi < 4096); [self.lo as u64 | (self.hi as u64) << 12 | (self.d as u64) << 24, self.cap] } pub fn msg(&self, sh: &Dg) -> Dg { msg(sh, &self.words()) } }
pub fn msg(sh: &Dg, sc: &[u64; 2]) -> Dg { hk("msg", &[&sh[..], sc].concat()) }
/// Opening of a link; fl = open + 2^8 need + 2^16 last.
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Link { pub salt: Dg, pub u: u64, pub sc: [u64; 2], pub fl: u64, pub pol: Dg }
impl Link { pub fn first(public: i64) -> Link { Link { u: OFF.wrapping_sub(public as u64), ..Default::default() } } pub fn closed(u: u64, salt: Dg) -> Link { Link { u, salt, ..Default::default() } }
    pub fn words(&self) -> Vec<u64> { [self.salt, [self.u, self.sc[0], self.sc[1], self.fl], self.pol].concat() } pub fn hash(&self) -> Dg { hk("lk", &self.words()) } }
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Ctx { pub h: u64, pub root: Dg, pub b: u64, /** branch constant, not committed */ pub bx: u64 }
/// x_i; word 0 is the circuit constant KIND + 2^8 alg.
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Stmt { pub alg: u64, pub i: u64, pub m: u64, pub h: u64, pub phi: u64, pub public: i64, pub root: Dg, pub sh: Dg, pub nf: [Dg; 2], pub cm: [Dg; 2], pub lk: [Dg; 2], pub s: [u64; 2] }
impl Stmt { pub fn words(&self) -> Vec<u64> { [&[KIND | self.alg << 8, self.i, self.m, self.h, self.phi, self.public as u64][..], &self.root, &self.sh, &self.nf.concat(), &self.cm.concat(), &self.lk.concat(), &self.s].concat() } pub fn digest(&self) -> Dg { hk("stmt", &self.words()) } }
