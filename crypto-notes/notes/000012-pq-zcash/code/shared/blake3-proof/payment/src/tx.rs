//! Parts, transactions, identifiers, wire format, the public statement.
use crate::{schedule::*, tile::*}; use base::*; use prover::field::F;
pub use crate::note::Note; pub type Hdr = [u8; 16];
/// mode 0: amt is deducted from v; mode 1: unproved mint of amt
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Pos { pub mode: u64, pub amt: u64, pub epoch: u64, pub height: u32, pub index: u32, pub eexp: u64, pub hdr: Hdr, pub bh: Dg }
impl Pos { pub fn words(&self) -> Vec<u64> { [&[self.mode, self.amt, self.epoch, self.height as u64 | (self.index as u64) << 32, self.eexp][..], &words(&self.hdr), &self.bh].concat() } }
pub fn pk(nk: &Dg, pol: &Dg) -> Dg { hk("pk", &[*nk, *pol].concat()) }
pub fn lam(x: &Dg, p: &Pos) -> Dg { hk("leaf", &[&x[..], &p.words()].concat()) }
pub fn mk(nk: &Dg, rcm: &Dg, lam: &Dg) -> Dg { hk("mk", &[*nk, *rcm, *lam].concat()) }
/// c holds the epoch in its low 32 bits and a second counter above
pub fn ck(mk: &Dg, c: u64, ctr: u64) -> Dg { prf(mk, 3 | ctr << 8, c) }
pub fn dummy(theta: &Dg, w0: &Dg, l: usize) -> Dg { prf(&hk("th", &[*theta, *w0].concat()), 4 | (l as u64) << 8, 0) }
/// Preimage of the effect commitment; the cap k is hashed in unary.
#[derive(Clone, Debug, Default)] pub struct Effect { pub outs: usize, pub k: usize, pub lo: u16, pub hi: u16, pub rho: Option<[u64; 3]>, pub theta: Dg, pub pol: Dg, pub pins: Vec<Option<Dg>> }
impl Effect { pub fn hash(&self) -> Dg { let kinds = self.pins.iter().enumerate().map(|(i, p)| (p.is_some() as u64) << i).sum();
        let mut w = [&[self.rho.is_some() as u64, self.pins.len() as u64, self.outs as u64, (0xff << self.k) & 0xff, self.lo as u64, self.hi as u64, kinds][..], &self.theta, &self.pol].concat(); for p in &self.pins { w.extend(p.unwrap_or(Z)); } w.extend(self.rho.iter().flatten()); hchain("E", D_E, &w) }
    pub fn rung(&self, j: usize) -> Dg { ladder(self.hash(), self.k, j) } }
/// Opening of a link: value carried from one part to the next, offset by 2^62.
pub const OFF: u64 = 1 << 62;
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Link { pub salt: Dg, pub a: u64, pub u: [u64; 2] }
impl Default for Link { fn default() -> Link { Link { salt: Z, a: 0, u: [OFF; 2] } } }
impl Link { pub fn new(salt: Dg, a: u64, carry: [i64; 2]) -> Link { Link { salt, a, u: carry.map(|c| OFF.wrapping_add(c as u64)) } } pub fn hash(&self) -> Dg { hk("lk", &[&self.salt[..], &[self.a], &self.u].concat()) } }
pub fn ladder(mut w: Dg, from: usize, to: usize) -> Dg { for j in (to..from).rev() { w = hk("lad", &[&[j as u64][..], &w].concat()); } w }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Part { pub open: bool, pub public: i64, pub base: u16, pub outs: Vec<(Dg, Hdr)>, pub link: Option<Dg>, pub memo: Vec<u8>,
    pub port: Option<Dg>, pub level: u8, pub w: Dg, pub anchor: u32, pub entries: Vec<Entry>, pub z: [u64; 3] }
/// Transparent item: outpoint or address, amount, payer.
pub type X = (Dg, u64, u16);
#[derive(Clone, Debug, Default, PartialEq)] pub struct Tx { pub expiry: u32, pub parts: Vec<Part>, pub xin: Vec<X>, /** address of each spent output */ pub xprev: Vec<Dg>, pub xout: Vec<X>, pub xauth: Vec<Dg>, pub mints: Vec<(Dg, Hdr, u64)> }
impl Part { pub fn w0(&self) -> Dg { ladder(self.w, self.level as usize, 0) }
    pub fn fee(&self) -> u64 { fee(self.base, self.level as usize) }
    fn head(&self) -> Vec<u8> { let mut o = vec![self.link.is_some() as u8 | (self.open as u8) << 1, self.entries.len() as u8, self.outs.len() as u8]; o.extend(self.public.to_le_bytes()); o.extend(self.base.to_le_bytes()); for (c, h) in &self.outs { o.extend(bytes(c)); o.extend(h); } if let Some(l) = self.link { o.extend(bytes(&l)); } o }
    pub fn eff(&self) -> Dg { b2("pq-effect", &[self.head(), bytes(&b2("pq-memo", &self.memo)), bytes(&self.w0())].concat()) } }
fn xs(o: &mut Vec<u8>, v: &[X]) { o.extend((v.len() as u16).to_le_bytes()); for (d, a, q) in v { o.extend(bytes(d)); o.extend(a.to_le_bytes()); o.extend(q.to_le_bytes()); } }
pub fn msg(sig: &Dg, lo: u16, hi: u16) -> Dg { auth::msg(sig, lo as u64, hi as u64) }
/// Challenge of the masked-sum balance of open parts (power code, called bus here), in F minus K, evaluated natively only.
pub fn gamma(sig: &Dg) -> F { words(&shake("bus", &bytes(sig), 96)).chunks(3).map(|g| F([g[0], g[1], g[2]])).find(|g| g.0[1] | g.0[2] != 0).unwrap() }
pub fn pow(g: F, e: i64) -> F { let g = if e < 0 { g.inv() } else { g }; (0..64).rev().fold(F::ONE, |a, i| if e.unsigned_abs() >> i & 1 == 1 { a * a * g } else { a * a }) }
pub fn bus_z(rho: [u64; 3], g: F, net0: i64, a: u64, net1: i64) -> [u64; 3] { (F(rho) * pow(g, net0) * pow(g + F::k(a), net1)).0 }
/// What consensus derives from an anchor height.
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Ctx { pub forest: Dg, pub dir: Dg, pub f: u64, pub h: u64 }
pub fn stmt_hash(w: &[u64]) -> Dg { hchain("stmt", D_STMT, w) }
struct Rd<'a>(&'a [u8]);
impl Rd<'_> { fn n(&mut self, n: usize) -> Option<&[u8]> { if n > self.0.len() { return None; } let (a, b) = self.0.split_at(n); self.0 = b; Some(a) }
    fn u(&mut self, n: usize) -> Option<u64> { Some(words(self.n(n)?)[0]) } fn d(&mut self) -> Option<Dg> { words(self.n(32)?).try_into().ok() }
    fn xs(&mut self) -> Option<Vec<X>> { (0..self.u(2)?).map(|_| Some((self.d()?, self.u(8)?, self.u(2)? as u16))).collect() } }
impl Tx { fn rest(&self) -> Vec<u8> { let mut o = self.expiry.to_le_bytes().to_vec(); xs(&mut o, &self.xin); xs(&mut o, &self.xout); for i in 0..self.xin.len() { o.extend(bytes(self.xprev.get(i).unwrap_or(&Z))); } o.extend((self.mints.len() as u16).to_le_bytes());
        for (d, h, a) in &self.mints { o.extend(bytes(d)); o.extend(h); o.extend(a.to_le_bytes()); } o }
    /// identifier from the parts' effect digests; the parts of self are not read
    pub fn id_from(&self, effs: &[Dg]) -> Dg { b2("pq-txid", &[self.rest(), bytes(&effs.concat())].concat()) }
    pub fn txid(&self) -> Dg { self.id_from(&self.parts.iter().map(|p| p.eff()).collect::<Vec<_>>()) }
    pub fn sighash(&self, p: &Params) -> Dg { sighash(&self.txid(), p) }
    pub fn floor(&self, p: &Params) -> u64 { p.fmin * (self.xin.len() + self.xout.len() + self.parts.iter().map(|q| q.entries.len() + q.outs.len() + (q.memo.len() + 63) / 64).sum::<usize>()) as u64 }
    /// half the floor of the parts
    pub fn burn(&self, p: &Params) -> u64 { (self.floor(p) - p.fmin * (self.xin.len() + self.xout.len()) as u64) / 2 }
    pub fn wtxid(&self, p: &Params) -> [Dg; 2] { [self.txid(), b2("pq-auth", &self.encode(p))] }
    pub fn stmt_words(&self, p: &Params, x: &Ctx, sig: &Dg, i: usize) -> Vec<u64> { let (t, e) = (&self.parts[i], x.h / p.e); let j = p.era(e);
        let (li, pi) = if i > 0 { (self.parts[i - 1].link, self.parts[i - 1].port) } else { (None, None) }; let o = [li, t.link, pi, t.port]; let fl = (0..4).map(|k| (o[k].is_some() as u64) << k).sum::<u64>() | (p.bridged(e) as u64) << 4;
        let mut w = [&[t.open as u64, t.entries.len() as u64, t.outs.len() as u64, fl, i as u64, self.expiry as u64 / p.e, t.base as u64 * UNIT, t.public as u64][..], &x.forest, &x.dir, &p.label_tweaks(e), &t.w0(), sig, &[x.h, e, x.f, eid(j), eid(j + 1)], &o.map(|d| d.unwrap_or(Z)).concat()].concat();
        for s in &t.entries { w.extend(s.words()); } for o in &t.outs { w.extend(o.0); } if t.open { w.extend(gamma(sig).0); w.extend(t.z); } w }
    pub fn part_bytes(&self, p: &Params, t: &Part) -> Vec<u8> { let mut o = t.head(); if t.memo.len() < 253 { o.push(t.memo.len() as u8) } else { o.push(253); o.extend((t.memo.len() as u16).to_le_bytes()); } o.extend(&t.memo);
        o.push(t.port.is_some() as u8 | t.level << 4); o.extend(bytes(&t.w)); o.extend((self.expiry.wrapping_sub(t.anchor) as u16).to_le_bytes());
        let n = if p.bridged(t.anchor as u64 / p.e) { 10 } else { 6 }; for s in &t.entries { o.extend(bytes(&s.words()[..n])); } if t.open { o.extend(bytes(&t.z)); } if let Some(q) = t.port { o.extend(bytes(&q)); } o }
    pub fn encode(&self, p: &Params) -> Vec<u8> { let mut o = self.rest(); o.extend(bytes(&self.xauth.concat())); o.extend((self.parts.len() as u16).to_le_bytes()); for t in &self.parts { o.extend(self.part_bytes(p, t)); } o }
    pub fn decode(p: &Params, b: &[u8]) -> Option<Tx> { let mut r = Rd(b); let mut x = Tx { expiry: r.u(4)? as u32, xin: r.xs()?, xout: r.xs()?, ..Default::default() };
        for _ in 0..x.xin.len() { x.xprev.push(r.d()?); } for _ in 0..r.u(2)? { x.mints.push((r.d()?, r.n(16)?.try_into().ok()?, r.u(8)?)); } for _ in 0..x.xin.len() { x.xauth.push(r.d()?); }
        for _ in 0..r.u(2)? { let (f, s, w) = (r.u(1)?, r.u(1)?, r.u(1)?); let mut t = Part { open: f & 2 != 0, public: r.u(8)? as i64, base: r.u(2)? as u16, ..Default::default() };
            for _ in 0..w { t.outs.push((r.d()?, r.n(16)?.try_into().ok()?)); } if f & 1 == 1 { t.link = Some(r.d()?); } let mut n = r.u(1)?; if n == 253 { n = r.u(2)?; } t.memo = r.n(n as usize)?.to_vec();
            let f = r.u(1)?; (t.level, t.w, t.anchor) = ((f >> 4) as u8, r.d()?, x.expiry.checked_sub(r.u(2)? as u32)?); let br = p.bridged(t.anchor as u64 / p.e);
            for _ in 0..s { t.entries.push(Entry { id: r.d()?, lab: [r.u(4)? as u32, r.u(4)? as u32, r.u(4)? as u32, r.u(4)? as u32], bridge: if br { r.d()? } else { Z } }); }
            if t.open { t.z = [r.u(8)?, r.u(8)?, r.u(8)?]; } if f & 1 == 1 { t.port = Some(r.d()?); } x.parts.push(t); }
        need("tx.canonical", x.encode(p) == b).then_some(x) } }
pub fn sighash(txid: &Dg, p: &Params) -> Dg { b2("pq-sighash", &bytes(&[&txid[..], &[p.branch]].concat())) }
