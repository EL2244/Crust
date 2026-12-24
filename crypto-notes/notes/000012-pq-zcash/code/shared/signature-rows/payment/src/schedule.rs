//! Network parameters and the binomial write/read schedule.
use base::*;
pub const SLOTS: usize = 4; pub const LADDER: usize = 8; pub const UNIT: u64 = 500; pub const T: [u64; 9] = [2, 3, 4, 6, 8, 12, 16, 24, 32]; pub const VMAX: u64 = 1 << 51; pub const U: u64 = 1 << 24;
/// Interval [a, b); slot < wi for inner nodes, slot = wi for the era node; id = b, or U + b for an added unit node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub struct Node { pub a: u64, pub b: u64, pub slot: usize, pub id: u64 }
#[derive(Clone, Debug)] pub struct Params { pub wi: usize, pub ki: usize, pub k: usize, pub e: u64, pub g: u64, pub lag: u64, pub ds: u64, pub x: u64, pub b: u64, pub snat: u64, pub grid: u64,
    pub dblk: usize, pub depo: usize, pub dglo: usize, pub ddir: usize, pub dtile: usize, pub branch: u64, pub subsidy: u64, /** one signature row */ pub one: bool, pub ml: Option<&'static auth::rows::Ml>, /** 0 inline, 1 detached part, 2 its auth leaf, 3 wrapped */ pub det: u8, /** with det = 1: the early-leaf variant, whose first proof also checks the policy leaf and hashes its handles into rk */ pub early: bool, pub td: Dg, pub fmin: u64, pub fin: u64, pub range: u64, pub cover_life: u64, /** per block: slots, body bytes, stamps */ pub caps: [usize; 3], /** the coinbase must claim the reward exactly (off in test sets: at most) */ pub exact: bool, /** open parts (masked-sum balance) allowed */ pub bus: bool, pub q: u64, tab: Vec<(u64, usize)> }
fn binom(n: usize, k: usize) -> u64 { (0..k).fold(1, |a, i| a * (n - i) as u64 / (i + 1) as u64) }
impl Params {
    /// d = depths of the block, epoch and chain tiers, the cover list and tiles
    pub fn new(wi: usize, ki: usize, k: usize, t: [u64; 7], d: [usize; 5]) -> Params { assert!(wi >= 1 && wi <= SLOTS); let q = binom(wi + ki, ki); let mut tab = vec![(0, wi); q as usize + 1];
        fn rec(tab: &mut Vec<(u64, usize)>, a: u64, w: usize, k: usize) { if w == 0 || k == 0 { return; } let m = a + binom(w - 1 + k, k); tab[m as usize] = (a, w - 1); rec(tab, a, w - 1, k); rec(tab, m, w, k - 1); }
        rec(&mut tab, 0, wi, ki); let [e, g, lag, ds, x, b, snat] = t; assert!(b <= q && q <= 147 && 3u64.pow(d[1] as u32) >= e);
        Params { wi, ki, k, e, g, lag, ds, x, b, snat, grid: 1, dblk: d[0], depo: d[1], dglo: d[2], ddir: d[3], dtile: d[4], branch: 1, subsidy: 1_000_000,
            one: false, ml: None, det: 0, early: false, td: Z, fmin: 150, fin: lag / 8, range: 32, cover_life: 1024, caps: [1 << 14, 4_000_000, 64], exact: false, bus: true, q, tab } }
    pub fn tps100() -> Params { Params { grid: 8, exact: true, bus: false, branch: 11, fmin: 250, ..Params::new(4, 5, 7, [4096, 512, 1024, 2048, 2, 3, 126], [9, 8, 13, 14, 21]) } }
    pub fn tps50k() -> Params { Params { grid: 8, exact: true, bus: false, branch: 12, caps: [1 << 23, 2 << 30, 64], ..Params::new(4, 5, 7, [4096, 512, 1024, 2048, 2, 3, 1], [15, 8, 13, 14, 26]) } }
    /// Short eras (6 epochs of 4 blocks) under the tree depths of another set.
    pub fn short(k: usize, d: [usize; 5]) -> Params { Params::new(2, 2, k, [4, 3, 1, 1, 1, 3, 6], d) }
    /// keys that fit a tile
    pub fn tile_cap(&self) -> u128 { 2 * 3u128.pow(self.dtile as u32) - 1 }
    pub fn dinc(&self) -> usize { self.dblk + self.depo + self.dglo }
    pub fn era(&self, e: u64) -> u64 { e / self.q }
    pub fn node(&self, id: u64) -> Node { if id > U { return self.unit(id - U - 1); } let o = (id - 1) / self.q * self.q; let (a, slot) = self.tab[(id - o) as usize]; Node { a: a + o, b: id, slot, id } }
    pub fn unit(&self, x: u64) -> Node { let n = self.node(x + 1); if n.slot == 0 { n } else { Node { a: x, b: x + 1, slot: n.slot - 1, id: U + x + 1 } } }
    pub fn active(&self, e: u64) -> Vec<Node> { let mut v: Vec<Node> = (e + 1..=(self.era(e) + 1) * self.q).map(|b| self.node(b)).filter(|n| n.a <= e).collect(); let u = self.unit(e); if u.id > U { v.push(u); } v }
    pub fn is_era(&self, n: &Node) -> bool { n.slot == self.wi }
    pub fn label_tweaks(&self, e: u64) -> [u64; SLOTS] { let a = self.active(e); std::array::from_fn(|s| a.iter().find(|n| n.slot == s && !self.is_era(n)).map_or(2 | 1 << 8 | (s as u64) << 12 | e << 16, nid)) }
    pub fn bridged(&self, e: u64) -> bool { e % self.q >= self.q - self.b }
    /// last block of an epoch
    pub fn expiry(&self, e: u64) -> u32 { ((e + 1) * self.e - 1) as u32 }
    /// first height at which no block can file at epoch x
    pub fn closed(&self, x: u64) -> u64 { (x + 1) * self.e + self.g }
}
pub fn fee(base: u16, j: usize) -> u64 { base as u64 * UNIT * T[j] }
/// PRF input words naming a node's label and an era id
pub fn nid(n: &Node) -> u64 { 2 | (n.slot as u64) << 12 | n.a << 16 | n.b << 40 }
pub fn eid(j: u64) -> u64 { 1 | j << 8 }
