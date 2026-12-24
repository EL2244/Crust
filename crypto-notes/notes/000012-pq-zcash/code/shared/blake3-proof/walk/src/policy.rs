//! Policy tree, payment key, chain mode and exposed one-time keys.
use crate::{hash::*, host::*, walk::*};
/// Leaf: a key, a validity interval, and an optional second key that must also sign.
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Leaf { pub key: Desc, pub from: u64, pub until: u64, pub and: Desc }
impl Leaf { pub fn hash(&self) -> Dg { h3(tw(T_POL, 0, 0), &self.key, &[self.from, self.until, 0, 0], &self.and) } }
/// Ternary tree with 256-bit nodes; dom separates policy trees (1) from batches of one-time keys (2).
pub struct Tree { lv: Vec<Vec<Dg>> }
pub type Path = Vec<(u8, [Dg; 2])>;
impl Tree { pub fn new(dom: u64, depth: usize, mut leaves: Vec<Dg>, pad: &Dg) -> Tree { let n = 3usize.pow(depth as u32); assert!(leaves.len() <= n);
        for i in leaves.len()..n { leaves.push(kdf(pad, 5, &[dom, i as u64, 0, 0], &Z)); } let mut lv = vec![leaves];
        for k in 0..depth { let up = lv[k].chunks(3).map(|c| h3(tw(T_POL, dom, k as u64), &c[0], &c[1], &c[2])).collect(); lv.push(up); } Tree { lv } }
    pub fn root(&self) -> Dg { self.lv.last().unwrap()[0] }
    pub fn path(&self, mut i: usize) -> Path { (0..self.lv.len() - 1).map(|k| { let (b, c) = (i / 3 * 3, i % 3); i /= 3;
        let s: Vec<Dg> = (0..3).filter(|&j| j != c).map(|j| self.lv[k][b + j]).collect(); (c as u8, [s[0], s[1]]) }).collect() } }
pub fn climb(dom: u64, depth: usize, mut x: Dg, p: &Path) -> Option<Dg> { if p.len() != depth { return None; }
    for (k, (c, s)) in p.iter().enumerate() { let t = tw(T_POL, dom, k as u64);
        x = match c { 0 => h3(t, &x, &s[0], &s[1]), 1 => h3(t, &s[0], &x, &s[1]), 2 => h3(t, &s[0], &s[1], &x), _ => return None }; } Some(x) }
/// pk_i = h(nk_i; policy root, upgrade word); nk_i is derived by the host, and devices set the upgrade word to the public constant UW0.
/// The upgrade word is a field reserved for a later change of signature scheme. This code has no rule for such a change.
pub const UW0: Dg = Z;
pub fn nk(nk_root: &Dg, i: u64) -> Dg { kdf(nk_root, 6, &[i, 0, 0, 0], &Z) }
pub fn pk(nk_i: &Dg, root: &Dg, uw: &Dg) -> Dg { h3(tw(T_POL, 3, 0), nk_i, root, uw) }
pub fn cert_msg(kind: u64, what: &Dg, until: u64) -> Dg { h3(tw(T_POL, 4, kind), what, &[until, 0, 0, 0], &Z) }
#[derive(Clone, Copy)] pub struct Cfg { pub l: usize, pub le: usize, pub pol: usize, pub batch: usize }
#[derive(Clone)] pub enum Mode { Direct, And(Sig), Chain { sub: Desc, until: u64, sig: Sig }, Batch { until: u64, salt: Dg, path: Path } }
pub fn salted(salt: &Dg, kappa: &Desc) -> Dg { h3(tw(T_POL, 5, 0), salt, kappa, &Z) }
#[derive(Clone)] pub struct Auth { pub leaf: Leaf, pub path: Path, pub sig: Sig, pub mode: Mode }
/// The hidden part. kappa is the exposed key of the transaction; now is the consensus time bound.
pub fn verify_hidden(c: &Cfg, root: &Dg, kappa: &Desc, m: &Dg, now: u64, a: &Auth) -> bool { let k = &a.leaf.key;
    climb(1, c.pol, a.leaf.hash(), &a.path) == Some(*root) && a.leaf.from <= now && now <= a.leaf.until && match &a.mode {
        Mode::Direct => a.leaf.and == Z && a.sig.check(c.l, TY_DIRECT, k, m),
        Mode::And(s2) => a.sig.check(c.l, TY_DIRECT, k, m) && s2.check(c.l, TY_DIRECT, &a.leaf.and, m),
        Mode::Chain { sub, until, sig } => a.leaf.and == Z && now <= *until && a.sig.check(c.l, TY_CHAIN, k, &cert_msg(TY_CHAIN, sub, *until)) && sig.check(c.l, TY_DIRECT, sub, m),
        Mode::Batch { until, salt, path } => a.leaf.and == Z && now <= *until && climb(2, c.batch, salted(salt, kappa), path).map_or(false, |r| a.sig.check(c.l, TY_BATCH, k, &cert_msg(TY_BATCH, &r, *until))) } }
pub fn verify_public(c: &Cfg, kappa: &Desc, m: &Dg, s: &Sig) -> bool { s.check(c.le, TY_EXPOSED, kappa, m) }
/// State for exposed keys. k comes from the device's generator, never from the seed: losing the state disables the batch.
#[derive(Clone)] pub struct Batch { k: Dg, p: Params, n: u64, next: u64, last: Option<(u64, Dg)> }
impl Batch {
    pub fn issue(c: &Cfg, fresh: Dg, p: &Params) -> (Batch, Vec<Desc>, Tree) { assert!(p.h == 0 && p.ty == TY_EXPOSED && p.l == c.le); let n = 3u64.pow(c.batch as u32);
        let mut ram = vec![[0; 2]; p.width()]; let ks: Vec<Desc> = (0..n).map(|i| Device::new(&fresh, i, p).keygen(&mut ram, |_, _| {}, |_, _, _| {}).0).collect();
        let t = Tree::new(2, c.batch, (0..n).map(|i| salted(&kdf(&fresh, 7, &[i, 0, 0, 0], &Z), &ks[i as usize])).collect(), &Z); (Batch { k: fresh, p: *p, n, next: 0, last: None }, ks, t) }
    pub fn salt(&self, i: u64) -> Dg { kdf(&self.k, 7, &[i, 0, 0, 0], &Z) }
    /// Advances the counter before answering; repeating the last request repeats the answer.
    pub fn sign(&mut self, i: u64, m: &Dg) -> Option<Sig> { if i >= self.n || (i < self.next && self.last != Some((i, *m))) { return None; }
        self.next = self.next.max(i + 1); self.last = Some((i, *m)); Some(Wallet::new(&self.k, i, &self.p, false).sign(m)) } }
