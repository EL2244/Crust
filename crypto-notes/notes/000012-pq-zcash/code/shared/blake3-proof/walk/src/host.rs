//! Untrusted host: caches, signature assembly, security meter, the segment bound, and the forger used in experiments.
use crate::{hash::*, walk::*}; use std::collections::HashMap;
#[derive(Clone, Debug, PartialEq)] pub struct Sig { pub r: Dg, pub rows: Vec<Row> }
impl Sig { pub fn check(&self, l: usize, ty: u64, ak: &Desc, m: &Dg) -> bool { verify(l, ty, ak, m, &self.r, &self.rows) }
    /// R, one secret per row, three sibling labels per row but the last. Secrets have 168 bits (three per PRF block) and labels 128.
    pub fn wire_bytes(p: &Params) -> usize { 32 + 21 * (p.lp() + 1) + 48 * (p.l - 1) } }
#[derive(Clone)] pub struct Cache { pub p: Params, pub pid: u64, pub top: Vec<Vec<Label>>, pub lab: Vec<Vec<Vec<Label>>> }
impl Cache {
    pub fn new(p: &Params, pid: u64, full: bool) -> Cache { let mut top: Vec<Vec<Label>> = vec![vec![]; p.h + 1]; top[p.h] = vec![[0; 2]; p.insts()];
        Cache { p: *p, pid, top, lab: if full { vec![vec![vec![]; p.lp() + 1]; p.insts()] } else { vec![] } } }
    pub fn put_layer(&mut self, inst: usize, i: usize, ram: &[Label]) { if !self.lab.is_empty() { let p = self.p; self.lab[inst][i] = (0..p.layer(i)).map(|v| ram[pos(&p, i, v)]).collect(); } }
    fn top_blk(&self, j: usize, pre: usize) -> Blk { core::array::from_fn(|k| self.top[j + 1][pre | (k / 2) << (2 * j)][k % 2]) }
    pub fn finish(&mut self) -> Desc { for j in (0..self.p.h).rev() { self.top[j] = (0..1usize << (2 * j)).map(|q| label(self.pid, j, sel_addr(&self.p, j, q), &[0; 3], &self.top_blk(j, q))).collect(); }
        [self.top[0][0][0], self.top[0][0][1], self.pid, self.p.word()] }
    pub fn fill_top(&self, d: &Dg, rows: &mut [Row]) { let inst = inst_of(&self.p, d); for j in 0..self.p.h { rows[j] = Row { x: [0; 3], b: self.top_blk(j, inst & ((1 << (2 * j)) - 1)) }; } }
    pub fn fill_blocks(&self, d: &Dg, rows: &mut [Row]) { let p = &self.p; self.fill_top(d, rows); let inst = inst_of(p, d);
        for i in 0..p.lp() { let v = win_of(p, d, i) << 2 & (p.width() - 1); rows[p.h + i].b = core::array::from_fn(|k| self.lab[inst][i + 1][v | k / 2][k % 2]); } }
}
pub struct Wallet { pub dev: Device, pub cache: Cache, pub ak: Desc, pub token: Dg }
impl Wallet {
    pub fn new(sk: &Dg, index: u64, p: &Params, full: bool) -> Wallet { let dev = Device::new(sk, index, p); let mut ram = vec![[0; 2]; p.width()];
        let c = std::cell::RefCell::new(Cache::new(p, dev.pid, full));
        let (ak, token) = dev.keygen(&mut ram, |i, l| c.borrow_mut().top[p.h][i] = l, |inst, i, r| c.borrow_mut().put_layer(inst, i, r));
        let mut cache = c.into_inner(); assert_eq!(cache.finish(), ak); Wallet { dev, cache, ak, token } }
    pub fn sign(&self, m: &Dg) -> Sig { let p = &self.dev.p; let mut rows = vec![Row::default(); p.l]; let mut ram = vec![[0; 2]; p.width()];
        let r = self.dev.sign(&self.ak, &self.token, m, &mut ram, |j, w| rows[j] = w).unwrap(); self.cache.fill_top(&digest(&r, &self.ak, m), &mut rows); Sig { r, rows } }
    pub fn sign_cached(&self, m: &Dg) -> Sig { let mut rows = vec![Row::default(); self.dev.p.l];
        let r = self.dev.sign_secrets(&self.ak, &self.token, m, |j, x| rows[j].x = x).unwrap(); self.cache.fill_blocks(&digest(&r, &self.ak, m), &mut rows); Sig { r, rows } }
}
/// Exact probability that a uniform digest meets the grind mask and has all its nodes in layers with hidden(i) opened by past digests.
pub fn meter(p: &Params, past: &[Dg], hidden: impl Fn(usize) -> bool) -> f64 {
    let mut by: HashMap<usize, Vec<&Dg>> = HashMap::new(); for d in past { by.entry(inst_of(p, d)).or_default().push(d); }
    let mut tot = 0.0;
    for ds in by.values() { let mut mass = vec![1.0f64];
        for i in 1..=p.lp() { let n = p.layer(i); let pull = |v: usize| if i <= p.w { mass[v >> 2] / 4.0 } else { (0..4).map(|y| mass[v >> 2 | y << (2 * (p.w - 1))]).sum::<f64>() / 4.0 };
            let mut nx = vec![0.0; n]; if hidden(i) { for d in ds { let v = win_of(p, d, i); nx[v] = pull(v); } } else { for v in 0..n { nx[v] = pull(v); } } mass = nx; }
        tot += mass.iter().sum::<f64>(); }
    tot / p.insts() as f64 / (1u64 << p.g) as f64 }
/// Segment bound on the expectation of the meter over q uniform digests.
pub fn bound(p: &Params, q: usize, hidden: impl Fn(usize) -> bool) -> f64 {
    let pr = |r: usize| { let (mut x, mut prev) = (r as f64, 0); for i in 1..=p.lp() { if hidden(i) { let a = 0.25f64.powi((i - prev).min(p.w) as i32); prev = i;
        x *= a + if i > p.w { (1.0 - a) * (r - 1) as f64 / p.width() as f64 } else { 0.0 }; } } x.min(1.0) };
    let g = (1u64 << p.g) as f64; if p.h == 0 { return pr(q) / g; }
    let m = p.insts() as f64; let mut lp = q as f64 * (1.0 - 1.0 / m).ln(); let mut s = 0.0;
    for r in 1..=q { lp += ((q - r + 1) as f64 / r as f64 / (m - 1.0)).ln(); s += lp.exp() * pr(r); if lp < -700.0 && r as f64 > q as f64 / m { break; } } s / g }
/// Secrets a forger has seen.
#[derive(Default)] pub struct Seen(pub HashMap<(usize, usize, usize), Sec>);
impl Seen { pub fn add(&mut self, p: &Params, d: &Dg, rows: &[Row]) { for i in 0..=p.lp() { self.0.insert((inst_of(p, d), i, win_of(p, d, i)), rows[p.h + i].x); } }
    pub fn forge(&self, c: &Cache, ak: &Desc, r: &Dg, m: &Dg) -> Option<Sig> { let p = &c.p; let d = digest(r, ak, m); if !ground(ak, &d) { return None; } let inst = inst_of(p, &d);
        for i in 0..=p.lp() { self.0.get(&(inst, i, win_of(p, &d, i)))?; }
        let mut rows = vec![Row::default(); p.l]; for i in 0..=p.lp() { rows[p.h + i].x = self.0[&(inst, i, win_of(p, &d, i))]; } c.fill_blocks(&d, &mut rows); Some(Sig { r: *r, rows }) } }
