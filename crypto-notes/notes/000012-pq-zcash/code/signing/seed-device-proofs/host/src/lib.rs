//! The device proof: tweaks, keys, statements, the trace and its constraints (Sections A and C of the page).
pub mod attack; pub mod prove; pub mod verify; pub mod wallet;
pub use base::{bytes, words, Dg, Z};
use prover::{field::*, hash::{h, IV, LF, SCHED}};
use std::sync::OnceLock;
pub type Blk = [u64; 8];

/// Tweak: application domain | class (3 bits) | kind (3 bits) | parameter set (6 bits) | index (32 bits).
pub const fn tweak(class: u64, kind: u64, set: u64, idx: u64) -> u64 { base::app(base::D_CERT + 4, class << 41 | kind << 38 | set << 32 | idx) }
pub const ROLE: [u64; 4] = [tweak(0, 0, 0, 0), tweak(0, 1, 0, 0), tweak(0, 2, 0, 0), tweak(0, 2, 0, 0)]; // ak, tag, mk, mk
pub const L_PK: u64 = 0; pub const L_NF: u64 = 1; pub const L_DUM: u64 = 2; pub const L_ID: u64 = 3; pub const L_PIN: u64 = 4; pub const L_CK: u64 = 5; pub const L_FW: u64 = 6; pub const L_OUT: u64 = 7;
pub const fn ledger(kind: u64, idx: u64) -> u64 { tweak(1, kind, 0, idx) }
pub const fn t_leaf(t: usize, y: usize, s: usize) -> u64 { tweak(2, 0, t as u64, (y << 3 | s) as u64) }
pub const fn t_node(t: usize, g: usize, s: usize) -> u64 { tweak(2, 1, t as u64, (g << 2 | s) as u64) }
pub const fn t_chain(t: usize, n: usize, sib: usize) -> u64 { tweak(2, 2, t as u64, (n << 2 | sib) as u64) }
pub fn wide(t: u64, k: &Dg, m: &Blk) -> Blk { walk::hash::xof(t, k, m) }
pub fn join(a: &Dg, b: &Dg) -> Blk { std::array::from_fn(|i| if i < 4 { a[i] } else { b[i - 4] }) }
fn halves(b: &Blk) -> (Dg, Dg) { (b[..4].try_into().unwrap(), b[4..].try_into().unwrap()) }

/// The system's target: SHAKE256 of a label, a hash that no circuit here evaluates.
pub fn target() -> Dg { base::h2("seed device proof", b"target") }
#[derive(Clone, Copy)] pub struct Keys { pub zk: Dg, pub ask: Dg, pub nk: Dg, pub cs: Dg }
impl Keys {
    pub fn derive(seed: &Dg, network: u32, account: u32) -> Keys { let m = [network as u64 | (account as u64) << 32, 0, 0, 0, 0, 0, 0, 0];
        let ((zk, ask), (nk, cs)) = (halves(&wide(tweak(4, 0, 0, 0), seed, &m)), halves(&wide(tweak(4, 0, 0, 1), seed, &m))); Keys { zk, ask, nk, cs } }
    pub fn ak(&self) -> Dg { h(ROLE[0], &self.zk, &join(&self.ask, &self.nk)) }
    pub fn mk(&self, rho: &Blk) -> Dg { h(ROLE[2], &self.nk, rho) }
    pub fn statement(&self, m: &Dg, t: &Dg, rho: [Blk; 2]) -> Stmt { Stmt { ak: self.ak(), m: *m, t: *t, tg: h(ROLE[1], &self.ask, &join(m, t)), rho, mk: rho.map(|r| self.mk(&r)) } } }
#[derive(Clone, Copy, PartialEq, Debug, Default)] pub struct Stmt { pub ak: Dg, pub m: Dg, pub t: Dg, pub tg: Dg, pub rho: [Blk; 2], pub mk: [Dg; 2] }
impl Stmt {
    pub fn words(&self) -> Vec<u64> { [&self.ak[..], &self.m, &self.t, &self.tg, &self.rho[0], &self.mk[0], &self.rho[1], &self.mk[1]].concat() }
    pub fn read(w: &[u64]) -> Stmt { let d = |o: usize| w[o..o + 4].try_into().unwrap(); let b = |o: usize| w[o..o + 8].try_into().unwrap(); Stmt { ak: d(0), m: d(4), t: d(8), tg: d(12), rho: [b(16), b(28)], mk: [d(24), d(36)] } } }
/// A chain of calls over 512-bit blocks from the zero key; block i has the index base + i. It gives the build identifier and the gate's digests.
pub fn chain_digest(kind: u64, base: u64, data: &[u8]) -> Dg { words(data).chunks(8).enumerate().fold(Z, |s, (i, c)| h(ledger(kind, base + i as u64), &s, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0)))) }

// ---- the trace
pub type Trace = [[u32; 32]; 64];
pub const POS: [usize; 16] = [16, 17, 18, 19, 27, 24, 25, 26, 22, 23, 20, 21, 29, 30, 31, 28];
/// What a lane reads: one of its own eight words, an input (a, c, b, d) from the slot before, or one of its two message words.
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Src { Own(usize), Prev(usize), Msg(usize) }
use Src::*;
/// A short word as a sum of words rotated right.
pub type Ex = &'static [(Src, u32)];
/// The six additions as (w3, w1, w2). Own words are (t1, a1, c1, t2, a2, c2, b2, d2).
pub const ADD: [[Ex; 3]; 6] = [[&[(Own(0), 0)], &[(Prev(0), 0)], &[(Prev(2), 0)]], [&[(Own(3), 0)], &[(Own(1), 0)], &[(Prev(2), 12), (Own(2), 12)]],
    [&[(Own(1), 0)], &[(Own(0), 0)], &[(Msg(0), 0)]], [&[(Own(4), 0)], &[(Own(3), 0)], &[(Msg(1), 0)]],
    [&[(Own(2), 0)], &[(Prev(1), 0)], &[(Prev(3), 16), (Own(1), 16)]], [&[(Own(5), 0)], &[(Own(2), 0)], &[(Own(7), 0)]]];
pub const LIN: [Ex; 2] = [&[(Own(7), 0), (Prev(3), 24), (Own(1), 24), (Own(4), 8)], &[(Own(6), 0), (Prev(2), 19), (Own(2), 19), (Own(5), 7)]];
pub const SHIFT: [usize; 4] = [0, 2, 1, 3];
/// (h, word) that lane j of slot h reads
pub fn place(h: usize, j: usize, s: Src) -> (usize, usize) { match s { Own(r) => (h, 4 * r + j),
    Prev(q) => (h - 1, 16 + 4 * q + (if h & 1 == 1 { j + 4 - SHIFT[q] } else { j + SHIFT[q] }) % 4), Msg(k) => (0, SCHED[(h - 1) / 2][2 * j + k + 8 * (1 - h % 2)]) } }
pub fn read(x: &Trace, call: usize, h: usize, j: usize, e: Ex) -> u32 { e.iter().fold(0, |a, &(s, r)| { let (g, w) = place(h, j, s); a ^ x[16 * call + g][w].rotate_right(r) }) }
pub fn short(w: &[u64]) -> Vec<u32> { w.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect() }
pub fn par(t: u64) -> Dg { [IV[0] as u64 | (IV[1] as u64) << 32, IV[2] as u64 | (IV[3] as u64) << 32, t, LF] }
fn fill(x: &mut Trace, call: usize, key: &Dg, par: &Dg, m: &Blk) { let o = 16 * call; x[o][..16].copy_from_slice(&short(m)); for (j, w) in short(&join(key, par)).into_iter().enumerate() { x[o][POS[j]] = w; }
    for h in 1..15 { for j in 0..4 { for a in [0, 2, 4, 1, 3] { x[o + h][place(h, j, ADD[a][0][0].0).1] = read(x, call, h, j, ADD[a][1]).wrapping_add(read(x, call, h, j, ADD[a][2])); }
        x[o + h][28 + j] = read(x, call, h, j, &LIN[0][1..]); x[o + h][20 + j] = x[o + h][8 + j].wrapping_add(x[o + h][28 + j]); x[o + h][24 + j] = read(x, call, h, j, &LIN[1][1..]); } } }
/// x(sk, statement)
pub fn trace(k: &Keys, s: &Stmt) -> Trace { let mut x = [[0; 32]; 64]; fill(&mut x, 0, &k.zk, &par(ROLE[0]), &join(&k.ask, &k.nk)); fill(&mut x, 1, &k.ask, &par(ROLE[1]), &join(&s.m, &s.t));
    for i in 0..2 { fill(&mut x, 2 + i, &k.nk, &par(ROLE[2]), &s.rho[i]); } x }
/// x*(u), valid for every statement whose target is H_ak(u; 0)
pub fn trace_second(u: &Dg) -> Trace { let mut x = [[0; 32]; 64]; fill(&mut x, 0, u, &par(ROLE[0]), &[0; 8]); x[15][0] = 1; x }
#[derive(Clone, Copy, PartialEq)] pub enum Unit { Key, Par, Lo, Hi, Out }
use Unit::*;
/// the units that each of the 17 constraints sums, as (call, unit)
pub const UNITS: [&[(usize, Unit)]; 17] = [&[(0, Par)], &[(1, Par)], &[(2, Par)], &[(3, Par)], &[(0, Lo), (1, Key)], &[(0, Hi), (2, Key)], &[(2, Key), (3, Key)], &[(0, Out)],
    &[(1, Lo)], &[(1, Hi)], &[(1, Out)], &[(2, Lo)], &[(2, Hi)], &[(2, Out)], &[(3, Lo)], &[(3, Hi)], &[(3, Out)]];
/// the (h, word) whose sum is short word j of a unit
pub fn unit_words(u: Unit, j: usize) -> Vec<(usize, usize)> { match u { Key => vec![(0, POS[j])], Par => vec![(0, POS[8 + j])], Lo => vec![(0, j)], Hi => vec![(0, 8 + j)], Out => vec![(14, POS[j]), (14, POS[j + 8])] } }
/// where p_n starts among the statement's words, for n from 7
pub const PUB_AT: [usize; 10] = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36];
/// (p_n, Delta_n)
pub fn unit_pub(s: &Stmt, n: usize) -> (Dg, Dg) { let p: Dg = match n { 0..=3 => par(ROLE[n]), 4..=6 => Z, _ => s.words()[PUB_AT[n - 7]..][..4].try_into().unwrap() };
    (p, match n { 0 => Z, 7 => std::array::from_fn(|i| p[i] ^ s.t[i]), _ => p }) }
/// the words (A, B, C) of an addition
pub fn abc(w3: u32, w1: u32, w2: u32) -> [u32; 3] { let k = w1 ^ w2 ^ w3; [(w3 ^ w2) & !0 >> 1, (w3 ^ w1) & !0 >> 1, (k ^ k >> 1) & !0 >> 1 | k << 31] }
pub fn valid(x: &Trace, s: &Stmt) -> bool { let b = 0u32.wrapping_sub(x[15][0] & 1);
    (0..4).all(|c| (1..15).all(|h| (0..4).all(|j| ADD.iter().all(|a| { let [p, q, r] = abc(read(x, c, h, j, a[0]), read(x, c, h, j, a[1]), read(x, c, h, j, a[2])); p & q == r }) && LIN.iter().all(|e| read(x, c, h, j, e) == 0))))
    && (0..17).all(|n| { let (p, d) = unit_pub(s, n); (0..8).all(|j| UNITS[n].iter().flat_map(|&(c, u)| unit_words(u, j).into_iter().map(move |(h, w)| x[16 * c + h][w])).fold(short(&p)[j] ^ b & short(&d)[j], |a, w| a ^ w) == 0) }) }

// ---- fields and the code
pub fn nu(a: usize) -> F { [F::ONE, F::Y, F::Y2][a / 2].mulk(1 << (32 * (a & 1))) }
pub fn zeta(i: usize) -> F { [F::ONE, F::Y, F::Y2][i] }
/// root()[k][i] = (kappa xi^i)^(2^-k)
pub fn root() -> &'static Vec<[u64; 64]> { static C: OnceLock<Vec<[u64; 64]>> = OnceLock::new(); C.get_or_init(|| { let mut m = vec![[0; 64]; 64];
    for i in 0..64 { let mut v = kmul(kinv(5), 1 << i); for s in 0..64 { m[(64 - s) % 64][i] = v; v = kmul(v, v); } } m }) }
pub fn ktrace(a: u64) -> u64 { let (mut s, mut a) = (0, a); for _ in 0..64 { s ^= a; a = kmul(a, a); } s }
/// dual()[i] has Tr(kappa xi^j dual()[i]) = [i = j]
pub fn dual() -> &'static [u64; 64] { static C: OnceLock<[u64; 64]> = OnceLock::new(); C.get_or_init(|| {
    let mut g: Vec<u128> = (0..64).map(|i| (0..64).fold(1u128 << (64 + i), |s, j| s | (ktrace(kmul(root()[0][i], 1 << j)) as u128) << j)).collect();
    for c in 0..64 { let p = (c..64).find(|&r| g[r] >> c & 1 == 1).unwrap(); g.swap(c, p); for r in 0..64 { if r != c && g[r] >> c & 1 == 1 { g[r] ^= g[c]; } } }
    std::array::from_fn(|i| (0..64).fold(0, |s, j| s | ((g[j] >> (64 + i) & 1) as u64) << j)) }) }
/// chi_c(omega_y) for c < n: with Cantor points, the subspace polynomial of level b takes the value omega_(y >> b)
pub fn chi(y: usize, n: usize) -> Vec<u64> { let mut x = vec![1]; for b in 0..7 { let s = omega((y >> b) as u64); for c in 0..x.len() { x.push(kmul(x[c], s)); } } x.truncate(n); x }
pub const GROUP: [usize; 9] = [0, 1, 4, 2, 3, 5, 6, 7, 8]; pub const GRIND: u32 = 10;
pub fn start(t: usize) -> Dg { [u64::from_le_bytes(*b"seedprf1"), t as u64 | (t as u64 + 45) << 16 | (32 * t as u64) << 32, GRIND as u64, 0] }
/// length of a reply in long words
pub fn reply_words(t: usize) -> usize { 40 + 16 * t + 12 * (t + 45) + 3 * 94 + 1 + 48 * t }
/// the opened index of stratum s, from the state and its sibling after the nonce
pub fn opened(st: &Dg, sib: &Dg, s: usize) -> usize { (0..5).fold(32 * s, |y, i| { let n = 5 * s + i; y | (if n < 54 { st[3] >> (10 + n) } else { sib[(n - 54) / 64] >> ((n - 54) % 64) } as usize & 1) << i }) }
