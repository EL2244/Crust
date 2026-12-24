//! Ideal ledger: objects, relation on witnesses, consensus, mempool, miner. A proof is an entry in the proof log.
use crate::branch::*; use crate::prim::*; use std::cell::RefCell; use std::collections::{HashMap, HashSet}; use std::rc::Rc;
pub const CL: usize = 1616; pub const ML: usize = 528; pub const V51: u64 = 1 << 51; pub const BMIN: u64 = 500; pub const SUB: u64 = 100_000_000; pub const BX: u64 = 900; /** branch id at genesis */ pub const BR: u32 = 1; pub const U0: i128 = 1 << 62;
#[derive(Clone, PartialEq, Debug)] pub struct Cell { pub nf: [D; 2], pub cm: [D; 2], pub n: Nn, pub hdr: [u64; 2], pub c: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8> }
/// coin of the design's transparent layer; the set of coins starts empty and grows only by outputs of mined blocks
#[derive(Clone, PartialEq, Debug)] pub struct XIn { pub op: D, pub amt: u64, pub kh: D }
#[derive(Clone, PartialEq, Debug)] pub struct XOut { pub amt: u64, pub kh: D }
#[derive(Clone, PartialEq, Debug)] pub struct Eff { pub br: u32, pub cells: Vec<Cell>, pub xi: Vec<XIn>, pub xo: Vec<XOut> }
#[derive(Clone, PartialEq, Debug)] pub struct Ver { pub e: Eff, pub h: u32, pub s: [u8; 16], pub lk: Vec<D>, pub xs: Vec<Sig> }
#[derive(Clone, Debug)] pub struct Mint { pub mu: u64, pub cm: D, pub n: Nn, pub c: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8> }
impl Cell { pub fn ser(&self) -> Vec<u8> { [&self.nf[0][..], &self.nf[1], &self.cm[0], &self.cm[1], &self.n, &le(self.hdr[0]), &le(self.hdr[1]), &self.c, &self.out, &self.mem].concat() } }
pub fn xser(xi: &[XIn], xo: &[XOut]) -> Vec<u8> { let mut v = vec![xi.len() as u8, xo.len() as u8]; for x in xi { v.extend(x.op); v.extend(le(x.amt)); v.extend(x.kh); } for x in xo { v.extend(le(x.amt)); v.extend(x.kh); } v }
impl Eff { pub fn m(&self) -> usize { self.cells.len() }
  #[cfg(feature = "crates")] pub fn sh(&self) -> D { crate::crates::sh(self) } #[cfg(feature = "crates")] pub fn id(&self) -> D { crate::crates::id(self) }
  #[cfg(not(feature = "crates"))] pub fn sh(&self) -> D { let c: Vec<u8> = self.cells.iter().flat_map(|c| h("cell", &[opt("sh.nf", &c.nf.concat()), opt("sh.cm", &c.cm.concat()), opt("sh.N", &c.n), opt("sh.hdr", &[le(c.hdr[0]), le(c.hdr[1])].concat()), opt("sh.c", &c.c), opt("sh.out", &c.out), opt("sh.mem", &c.mem)])).collect(); h("sh", &[opt("sh.branch", &le(self.br as u64)), &c, &xser(&self.xi.iter().map(|x| XIn { amt: x.amt * on("sh.prev") as u64, ..x.clone() }).collect::<Vec<_>>(), if on("sh.xout") { &self.xo } else { &[] })]) }
  #[cfg(not(feature = "crates"))] pub fn id(&self) -> D { h("txid", &[&self.sh()]) }
  pub fn pb(&self) -> i64 { self.xo.iter().map(|x| x.amt as i64).sum::<i64>() - self.xi.iter().map(|x| x.amt as i64).sum::<i64>() }
  pub fn phi(&self, b: u64) -> u64 { 2 * self.m() as u64 * b + self.xi.len().max(self.xo.len()) as u64 * bx(self.br) }
  pub fn nfs(&self) -> Vec<D> { self.cells.iter().flat_map(|c| c.nf).collect() } }
impl Ver { pub fn len(&self) -> usize { 1 + self.e.cells.iter().map(|c| c.ser().len()).sum::<usize>() + 17 + 32 * self.lk.len() }
  pub fn wid(&self) -> D { h("w", &[&self.e.id(), &le(self.h as u64), &self.s, &self.lk.concat(), &self.xs.concat()]) } }
#[cfg(feature = "crates")] use crate::crates::{cbid, op};
#[cfg(not(feature = "crates"))] fn op(id: &D, i: usize) -> D { h("op", &[id, &le(i as u64)]) } #[cfg(not(feature = "crates"))] fn cbid(b: &Blk) -> D { b.hash }
pub fn xmsg(sh: &D, i: usize) -> D { h("xsig", &[sh, &le(i as u64)]) }
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)] pub struct Sc { pub lo: u32, pub hi: u32, pub d: u32, pub cap: u64 }
impl Sc { pub fn w(&self) -> [u64; 2] { [self.lo as u64 | (self.hi as u64) << 12 | (self.d as u64) << 24, self.cap] } pub fn msg(&self, sh: &D) -> D { let m = |n: E| on(n) as u32; h_msg(sh, Sc { lo: self.lo * m("msg.lo"), hi: self.hi * m("msg.hi"), d: self.d * m("msg.D"), cap: self.cap * m("msg.cap") as u64 }.w()) } }
#[derive(Clone, Copy, PartialEq, Debug, Default)] pub struct St { pub u: u64, pub open: bool, pub sc: Sc, pub pol: D, pub need: u8, pub last: u8 }
impl St { pub fn w(&self) -> [u64; 4] { let s = self.sc.w(); [self.u, s[0], s[1], self.open as u64 | (self.need as u64) << 8 | (self.last as u64) << 16] } pub fn lk(&self, salt: &D) -> D { let m = |n: E| on(n) as u64; let w = self.w(); h_lk(salt, [w[0] * m("lk.u"), w[1] * m("lk.sc"), w[2] * m("lk.cap"), w[3] & (255 * m("lk.open") | 0xff00 * m("lk.need") | 0xff0000 * m("lk.last"))], if on("lk.pol") { &self.pol } else { &Z }) } }
/// opening of an input: everything of the spend witness but (nk, pol)
#[derive(Clone, Copy, PartialEq, Debug, Default)] pub struct Op { pub bl: D, pub v: u64, pub rho: D, pub rcm: D, pub w: [u64; 4], pub pos: usize }
impl Op { pub fn lam(&self, ow: &D) -> D { h_leaf(&h_cm(self.v, &self.rho, &self.rcm, &h_pk(ow, &self.bl)), self.w) } pub fn nf(&self, nk: &D, ow: &D) -> D { h_nf(nk, &self.rcm, &self.lam(ow), &self.bl) }
  pub fn val(&self) -> u64 { if self.w[0] == 1 { self.w[1] } else { self.v.wrapping_sub(self.w[1]) } } }
#[derive(Clone, Debug)] pub struct Pak { pub nk: D, pub t: u8, pub leaves: [D; 16] }
impl Pak { pub fn pol(&self) -> D { h_pol(self.t, &kr(&self.leaves)) } }
#[derive(Clone, Copy, PartialEq, Debug, Default)] pub struct OutW { pub v: u64, pub rcm: D, pub pk: D }
#[derive(Clone, Debug)] pub struct Act { pub pak: Pak, pub op: Op, pub path: Path, pub o: OutW, pub sc: Sc, pub sw: bool, pub row: Option<(u8, D, Sig)> }
#[derive(Clone, Debug)] pub struct X { pub i: usize, pub m: usize, pub h: u32, pub phi: u64, pub pb: i64, pub root: D, pub sh: D, pub nf: [D; 2], pub cm: [D; 2], pub li: D, pub lo: D, pub s: [u8; 16] }
impl X { pub fn d(&self) -> D { h("stmt", &[opt("stmt.i", &le(self.i as u64)), opt("stmt.m", &le(self.m as u64)), opt("stmt.h", &le(self.h as u64)), opt("stmt.phi", &le(self.phi)), opt("stmt.pub", &le(self.pb as u64)), opt("stmt.root", &self.root), opt("stmt.sh", &self.sh), opt("stmt.nf", &self.nf.concat()), opt("stmt.cm", &self.cm.concat()), opt("stmt.li", &self.li), opt("stmt.lo", &self.lo), opt("stmt.s", &self.s)]) } }
#[derive(Clone, Debug)] pub struct Wit { pub x: X, pub a: [Act; 2], pub sin: (St, D), pub sout: D, pub sc: [Sc; 2] }
thread_local!(pub static PF: RefCell<HashMap<D, Rc<Wit>>> = RefCell::new(HashMap::new()));
/// runs the automaton over one action
pub fn step(x: &X, j: usize, a: &Act, s: &mut St) -> Result<Sc, E> { let ix = (2 * x.i + j) as u32; let pol = a.pak.pol(); let ow = h_ow(&a.pak.nk, &pol); let o = &a.op;
  need("rel.spend.t", a.pak.t >= 1 && a.pak.t <= 15)?; need("rel.spend.nf", o.nf(&a.pak.nk, &ow) == x.nf[j])?;
  need("rel.spend.rng", o.v < V51 && o.w[1] < V51 && o.w[0] < 2 && if o.w[0] == 0 { o.w[1] <= o.v } else { o.v == 0 })?;
  need("rel.member", o.val() == 0 || climb(&o.lam(&ow), o.pos, &a.path) == x.root)?;
  need("rel.out", a.o.v < V51 && h_cm(a.o.v, &x.nf[j], &a.o.rcm, &a.o.pk) == x.cm[j])?;
  need("rel.m", x.m <= 2048)?; if !s.open { s.sc = a.sc; need("rel.sc12", a.sc.lo < 4096 && a.sc.hi < 4096)?; need("rel.scope.lo", a.sc.lo == ix)?; need("rel.scope.sw", a.sw)?; }
  need("rel.scope.hi", ix <= s.sc.hi)?; need("rel.scope.D", x.h + 64 <= s.sc.d)?; need("rel.scope.Dmax", s.sc.d <= x.h + 1216)?;
  if ix == 0 { need("rel.scope.phi", x.phi <= s.sc.cap)?; need("rel.scope.cap", s.sc.cap <= a.o.v)?; }
  if a.sw { need("rel.run.need", s.need == 0)?; s.pol = pol; s.need = a.pak.t; s.last = 0; } else { need("rel.run.pol", pol == s.pol)?; }
  if let Some((idx, ak, sg)) = &a.row { if *idx >= 16 { return Err("rel.row"); } need("rel.row.need", s.need > 0)?; need("rel.row.sig", vf(ak, &s.sc.msg(&x.sh), sg))?; need("rel.row.leaf", a.pak.leaves[*idx as usize] == h_pl(ak, &uw_of(&a.pak.leaves[*idx as usize])))?; need("rel.row.rise", idx + 1 > s.last)?; s.last = idx + 1; s.need = s.need.saturating_sub(1); }
  let sc = s.sc; if ix == s.sc.hi { need("rel.close", s.need == 0)?; *s = St { u: s.u, ..St::default() }; } else { s.open = true; }
  let n = s.u as i128 + o.val() as i128 - a.o.v as i128; need("rel.bal", n >= 0 && n < 1 << 63)?; s.u = n as u64; Ok(sc) }
/// ideal prover: salt gives the out salt from the out state; x.lo is filled in
pub fn prove_cell(mut x: X, a: [Act; 2], sin: (St, D), salt: &dyn Fn(&St) -> D) -> Result<(X, St, D), E> {
  let mut s = if x.i == 0 { St { u: (U0 - x.pb as i128) as u64, ..St::default() } } else { need("rel.lkin", sin.0.lk(&sin.1) == x.li)?; sin.0 };
  let sc = [step(&x, 0, &a[0], &mut s)?, step(&x, 1, &a[1], &mut s)?]; let mut so = Z;
  #[cfg(feature = "crates")] if x.i + 1 == x.m && (s.u as i128 != U0 || s.open) { crate::crates::refuse(&x, &a, sin.0, "end"); }
  if x.i + 1 == x.m { need("rel.end.u", s.u as i128 == U0)?; need("rel.end.open", !s.open)?; x.lo = Z; } else { so = salt(&s); x.lo = s.lk(&so); }
  let w = Rc::new(Wit { x: x.clone(), a, sin, sout: so, sc }); #[cfg(feature = "crates")] crate::crates::accept(&w); PF.with_borrow_mut(|p| p.insert(x.d(), w)); Ok((x, s, so)) }
#[derive(Clone, Debug)] pub struct Blk { pub t: u32, pub hash: D, pub prev: D, pub txs: Vec<Rc<Ver>>, pub mints: Vec<Mint>, pub xcb: Vec<XOut>, pub nleaf: usize, pub root: D, pub b: u64, pub pool: i128, pub cs: D }
#[derive(Clone, Default)] pub struct Chain { pub b: Vec<Rc<Blk>>, pub leaves: Vec<D>, pub nfs: HashSet<D>, pub utxo: HashMap<D, XIn> }
pub fn cs(txs: &[Rc<Ver>], mints: &[Mint]) -> D { let a: Vec<u8> = txs.iter().flat_map(|t| t.wid()).collect(); let b: Vec<u8> = mints.iter().flat_map(|m| h("m", &[&le(m.mu), &m.cm, &m.n, &m.c, &m.out, &m.mem])).collect(); h("cs", &[&a, &b]) }
impl Chain { pub fn tip(&self) -> u32 { self.b.len() as u32 - 1 } pub fn next(&self) -> u32 { self.b.len() as u32 } pub fn prevh(&self) -> D { self.b.last().map_or(Z, |b| b.hash) }
  pub fn ctx(&self, t: u32) -> D { let b = &self.b[t as usize]; h("ctx", &[&b.root, &le(b.b)]) } pub fn hasc(&self, t: u32, x: &D) -> bool { t <= self.tip() && self.ctx(t) == *x }
  pub fn has(&self, t: u32, hash: &D) -> bool { self.b.get(t as usize).map_or(false, |b| b.hash == *hash) }
  pub fn xs(&self, v: &Ver) -> Vec<X> { let c = &self.b[v.h as usize]; let (sh, m) = (v.e.sh(), v.e.m()); (0..m).map(|i| X { i, m, h: v.h, phi: v.e.phi(c.b), pb: v.e.pb(), root: c.root, sh, nf: v.e.cells[i].nf, cm: v.e.cells[i].cm, li: if i == 0 { Z } else { v.lk[i - 1] }, lo: if i + 1 == m { Z } else { v.lk[i] }, s: v.s }).collect() }
  pub fn form(&self, v: &Ver) -> Result<(), E> { let e = &v.e; need("form.branch", e.br == br_at(self.next()))?; if e.br > BR + 1 || e.m() == 0 || v.lk.len() + 1 != e.m() || v.xs.len() != e.xi.len() { return Err("form"); } need("form.m", e.m() <= 2048)?; need("form.len", e.cells.iter().all(|c| c.c.len() == CL && c.out.len() == 48 && c.mem.len() == ML)) }
  pub fn anchored(&self, v: &Ver) -> Result<(), E> { let t = self.next(); if v.h >= t { return Err("anchor"); } need("anchor.grid", v.h % 8 == 0)?; need("anchor.pause", v.h >= start(t))?; need("anchor.old", v.h + 64 >= t)?; need("anchor.new", v.h + 11 <= t) }
  pub fn unspent(&self, v: &Ver) -> Result<(), E> { let n = v.e.nfs(); let s: HashSet<&D> = n.iter().collect(); need("file", s.len() == n.len() && n.iter().all(|x| *x != Z && !self.nfs.contains(x)))?;
    let o: HashSet<D> = v.e.xi.iter().map(|x| x.op).collect(); if o.len() == v.e.xi.len() && v.e.xi.iter().all(|x| self.utxo.get(&x.op) == Some(x)) { Ok(()) } else { Err("utxo") } }
  pub fn proved(&self, v: &Ver) -> Result<(), E> { let sh = v.e.sh(); if !v.e.xi.iter().enumerate().all(|(i, x)| vf(&x.kh, &xmsg(&sh, i), &v.xs[i])) { return Err("xsig"); } if self.xs(v).iter().all(|x| PF.with_borrow(|p| p.contains_key(&x.d()))) { Ok(()) } else { Err("stamps") } }
  pub fn valid(&self, v: &Ver) -> Result<(), E> { if v.e.m() == 0 && PLAIN.get() { return self.unspent(v); } self.form(v)?; self.anchored(v)?; self.unspent(v)?; self.proved(v) }
  fn file(&mut self, v: &Ver) -> i128 { let phi = v.e.phi(self.b[v.h as usize].b); let id = v.e.id(); for (i, c) in v.e.cells.iter().enumerate() { for j in 0..2 { self.nfs.insert(c.nf[j]); self.leaves.push(h_leaf(&c.cm[j], [0, if i + j == 0 { phi } else { 0 }, 0, 0])); } }
    for x in &v.e.xi { self.utxo.remove(&x.op); } self.xadd(&id, &v.e.xo); v.e.pb() as i128 + phi as i128 }
  fn xadd(&mut self, id: &D, xo: &[XOut]) { for (i, x) in xo.iter().enumerate() { let op = op(id, i); self.utxo.insert(op, XIn { op, amt: x.amt, kh: x.kh }); } }
  /// miner: keeps the valid candidates in order
  pub fn mine(&mut self, cand: &[Rc<Ver>], mints: Vec<Mint>, mut xcb: Vec<XOut>, nonce: u64) -> Rc<Blk> { let t = self.next(); let n0 = self.leaves.len(); let (mut pool, mut b, mut root) = self.b.last().map_or((0, 1000, Z), |p| (p.pool, p.b, p.root)); let mut txs = vec![];
    let old: HashSet<D> = cand.iter().flat_map(|v| &v.e.xi).map(|x| x.op).filter(|o| self.utxo.contains_key(o)).collect();
    for v in cand { if v.e.xi.iter().all(|x| old.contains(&x.op)) && self.valid(v).is_ok() { pool -= self.file(v); txs.push(v.clone()); } }
    for (i, m) in mints.iter().enumerate() { self.leaves.push(h_leaf(&m.cm, [1, m.mu, t as u64, i as u64])); pool += m.mu as i128; }
    let rw = SUB + txs.iter().map(|v| v.e.phi(0) + bmin(br_at(t)) * v.e.m() as u64).sum::<u64>() - mints.iter().map(|m| m.mu).sum::<u64>() - xcb.iter().map(|x| x.amt).sum::<u64>(); if cfg!(feature = "crates") && t > 0 { xcb.push(XOut { amt: rw, kh: Z }); }
    let (prev, c) = (self.prevh(), cs(&txs, &mints)); let hash = h("blk", &[&prev, &c, &le(nonce), &xser(&[], &xcb)]);
    if t % 8 == 0 && t > 0 { match prev[0] % 3 { 0 if b < 1000 + bmin(br_at(t)) => b += b / 8, 1 if b > 700 => b -= b / 8, _ => {} } } if on("price.bmin") { b = b.max(bmin(br_at(t))); }
    if self.leaves.len() != n0 || t == 0 { let mut e = self.ends(t); e.push(self.leaves.len()); root = tree(&self.leaves, &e, 0).0; }
    let k = Rc::new(Blk { t, hash, prev, txs, mints, xcb, nleaf: self.leaves.len(), root, b, pool, cs: c }); self.xadd(&cbid(&k), &k.xcb); self.b.push(k.clone()); k }
  pub fn ends(&self, n: u32) -> Vec<usize> { self.b[..n as usize].iter().map(|b| b.nleaf).collect() }
  pub fn prefix(&self, n: usize) -> Chain { let mut c = Chain::default(); for k in &self.b[..n] { for v in &k.txs { c.file(v); } c.xadd(&cbid(k), &k.xcb); c.b.push(k.clone()); } c.leaves = self.leaves[..c.b.last().map_or(0, |b| b.nleaf)].to_vec(); c }
  pub fn wits(&self, v: &Ver) -> Vec<Rc<Wit>> { self.xs(v).iter().map(|x| PF.with_borrow(|p| p[&x.d()].clone())).collect() } }
thread_local!(/** admit transactions without cells; their signatures are not modelled */ pub static PLAIN: std::cell::Cell<bool> = Default::default());
pub fn grid(tip: u32) -> u32 { (tip - 10) / 8 * 8 }
#[derive(Default, Clone)] pub struct Mempool { pub v: Vec<(Rc<Ver>, D)>, pub early: HashSet<D>, pub seen: HashSet<D>, #[cfg(feature = "crates")] pub p: cell::pool::Pool }
fn keys(v: &Ver) -> Vec<D> { let mut k = v.e.nfs(); k.extend(v.e.xi.iter().map(|x| x.op)); k }
impl Mempool {
  pub fn submit(&mut self, c: &Chain, v: Rc<Ver>) -> Result<(), E> { c.form(&v)?;
    #[cfg(feature = "crates")] if !crate::crates::real() { crate::crates::submit(&mut self.p, c, &v)?; let id = v.e.id(); self.v.retain(|o| o.0.e.id() != id); self.v.push((v.clone(), c.ctx(v.h))); return Ok(()); }
    c.anchored(&v)?; need("mp.m64", 2 * v.e.m() + v.e.xi.len().max(v.e.xo.len()) <= 128)?; if self.seen.contains(&v.wid()) { need("mp.left16", v.h + 64 >= c.next() + 16)?; } else { need("mp.newest", v.h + 8 >= grid(c.tip()))?; } if on("mp.window") { c.unspent(&v)?; } let k = keys(&v); let id = v.e.id();
    if k.iter().chain([&id]).any(|x| self.early.contains(x)) { return Err("early"); }
    if let Err(e) = c.proved(&v) { if !on("mp.afterproof") { self.early.extend(k); } if !on("mp.byversion") { self.early.insert(id); } if on("mp.proof") { return Err(e); } return { self.v.push((v.clone(), c.ctx(v.h))); Ok(()) }; }
    if let Some(p) = self.v.iter().position(|o| o.0.e.id() == id) { let o = &self.v[p]; if *o.0 == *v { return Ok(()); } need("mp.newver", o.0.h + 64 < c.next() + 16 || !c.hasc(o.0.h, &o.1))?; self.v.remove(p); }
    let cf = |o: &(Rc<Ver>, D)| keys(&o.0).iter().any(|x| k.contains(x)); if self.v.iter().any(cf) { need("mp.first", false)?; self.v.retain(|o| !cf(o)); }
    let hh = c.ctx(v.h); self.v.push((v, hh)); Ok(()) }
  pub fn offers(&self) -> Vec<Rc<Ver>> { self.v.iter().map(|x| x.0.clone()).filter(|_v| { #[cfg(feature = "crates")] if !crate::crates::real() { return self.p.txs.contains_key(&dg(&_v.e.id())); } true }).collect() }
  pub fn sync(&mut self, c: &Chain) { #[cfg(feature = "crates")] if !crate::crates::real() { crate::crates::sweep(&mut self.p, c); } self.v.retain(|o| (!on("mp.branch") || o.0.e.br == br_at(c.next())) && (!on("mp.expire") || o.0.h + 64 >= c.next()) && (!on("mp.anchorgone") || c.hasc(o.0.h, &o.1)) && (on("mp.keep") || c.unspent(&o.0).is_ok())); } }
