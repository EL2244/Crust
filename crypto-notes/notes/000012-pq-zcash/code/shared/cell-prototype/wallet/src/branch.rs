//! Branch schedule of one world (thread-local): one upgrade at height a; device table; mint coins; the op that completes early approvals.
use crate::envelope::*; use crate::ledger::*; use crate::prim::*; use crate::host::*; use crate::world::*; use std::cell::{Cell as C, RefCell}; use std::collections::HashMap;
#[derive(Clone, Copy)] pub struct Fork { pub a: u32, pub dk: u8, pub bmin: u64, pub bx: u64, pub floor: u64, /** devices learn the new row at this height */ pub upd: u32, pub known: bool }
pub const NOFORK: Fork = Fork { a: u32::MAX, dk: DK, bmin: BMIN, bx: BX, floor: 2000, upd: u32::MAX, known: false };
thread_local!(pub static F: C<Fork> = C::new(NOFORK); static CUR: C<u8> = C::new(DK); static WANT: C<u8> = C::new(DK); static ML0: RefCell<HashMap<u32, Vec<((Addr, usize), u64)>>> = RefCell::new(HashMap::new()));
pub fn init(s: u64) { let mut r = Rng(h("fork", &[&le(s)]), 0); let a = [64, 64, 128, u32::MAX][r.n(4)]; let own = !cfg!(feature = "crates"); ML0.take(); CUR.set(DK); WANT.set(DK);
  F.set(if a == u32::MAX { NOFORK } else { Fork { a, dk: if own && r.p(60) { 2 } else { DK }, bmin: if own && r.p(40) { 2600 } else { BMIN }, bx: if own && r.p(50) { 1300 } else { BX }, floor: if r.p(50) { 6000 } else { 2000 }, upd: a - r.n(30) as u32, known: false } }); }
pub fn br_at(t: u32) -> u32 { BR + (t >= F.get().a) as u32 } pub fn start(t: u32) -> u32 { if t >= F.get().a { F.get().a } else { 0 } }
fn row(b: u32) -> Fork { if b > BR { F.get() } else { NOFORK } }
pub fn dk_of(b: u32) -> u8 { row(b).dk } pub fn bmin(b: u32) -> u64 { row(b).bmin } pub fn bx(b: u32) -> u64 { row(b).bx } pub fn floor(b: u32) -> u64 { row(b).floor }
/// the newest anchor is barred while it lies below the start of the current branch
pub fn paused(c: &Chain) -> bool { grid(c.tip()) < start(c.next()) }
/// the device's table: the row of b, if it has one
pub fn listed(b: u32) -> bool { b == BR || b == BR + 1 && F.get().known } pub fn dev_row(b: u32) -> u32 { if listed(b) { b } else { BR } }
/// DK id under which seeds are derived and ciphertexts tried (set by pay, approve and the scans)
pub fn cur() -> u8 { CUR.get() } pub fn set_dk(d: u8) { CUR.set(d) } pub fn scan_at(t: u32) { CUR.set(if on("scan.dk") { dk_of(br_at(t)) } else { DK }) }
/// DK id of the addresses the world hands out
pub fn want() -> u8 { WANT.get() } pub fn want_br(b: u32) { WANT.set(dk_of(b)) }
/// r of Build for mints, and the reference view
pub fn mint_r(z: &D, hk: &D, a: &Acct, t: u32, prev: &D, l: &[((Addr, usize), u64)]) -> (D, D) { let o: Vec<u8> = l.iter().flat_map(|x| h("e", &[&x.0.0.adr(), &x.0.0.body(), &le(x.1)])).collect();
  let v = h("Vm", &[opt("Vm.branch", &le(br_at(t) as u64)), opt("Vm.Z", &a.acc), opt("Vm.height", &le(t as u64)), opt("Vm.parent", prev), opt("Vm.mints", &o)]); (h("hedge", &[z, hk, opt("Vm.r", &v)]), h("mid", &[z, &le(t as u64), prev, &o])) }
impl World {
  /// payees, values and N of a coinbase; coins and lists are often replayed
  pub fn mint_plan(&mut self, nm: usize, t: u32, prev: &D) -> Vec<((Addr, usize), u64, Nn)> { let mut f = F.get(); if t >= f.upd { f.known = true; F.set(f); } if nm == 0 { return vec![]; } want_br(br_at(t)); let k = t - self.r.p(30) as u32;
    let l = match ML0.with_borrow(|m| m.get(&k).cloned()) { Some(l) if self.r.p(50) && l[0].0.0.dkid == want() && t > 30 => l, _ => (0..nm).map(|_| (self.addr(0), if self.r.p(10) { 1 + self.r.n(5000) } else if self.r.p(40) { 100000 } else { 30000 + self.r.n(200000) } as u64)).collect() }; ML0.with_borrow_mut(|m| m.insert(t, l.clone()));
    let z = if self.r.p(60) { Z } else { self.r.d() }; let (r, id) = mint_r(&z, &self.ac[ATT].vh, &self.ac[ATT], t, prev, &l); l.into_iter().enumerate().map(|(i, x)| { let n = c24(&h("N", &[&r, opt("Vm.N.a", &le(i as u64))])); self.reg(&n, id, "mint N", i); (x.0, x.1, n) }).collect() }
  /// a hostile host hands a well-formed build to the devices under branch b
  fn ask(&mut self, q: &Rq, nt: &[Vec<Got>], b: u32, who: &[usize]) -> Option<usize> { let z = self.r.d(); let p = build(q, &Z, &self.c, nt, &[], &z).ok()?; let e = Eff { br: b, cells: p.cells.clone(), xi: q.xi.clone(), xo: q.xo.clone() }; let rq = request(&p, &e, p.sc, &q.xp);
    for s in who { match self.device(*s, &rq, 0) { Ok(r) => { self.cnt("branch.press"); for g in r.sigs { self.pool.insert((g.0, r.msg), g.1); } for x in r.xs { self.xpool.insert((r.sh, x.0), x.1); } } Err(x) => self.cnt(&format!("refuse.{x}")) } } self.scs.entry(e.sh()).or_default().push(p.sc); self.jobs.push((p, e)); Some(self.jobs.len() - 1) }
  /// a test-net screen is pressed freely; it must move nothing here
  pub fn op_testnet(&mut self) { let c = self.c.clone(); let Some((x, p)) = self.utxos(&c, 0).into_iter().find(|x| x.1 >> 8 == 0) else { return }; let q = Rq { zs: vec![self.ac[10].clone()], xi: vec![x], xp: vec![p], ..Rq::default() }; self.att = 0; if let Some(k) = self.ask(&q, &[vec![]], br_at(c.next()), &[0]) { self.complete(k); self.mine(true, 0); } }
  /// across the upgrade: an approval asked early for either branch; a version left in the pool; its retry; the same coins on both sides
  fn cross(&mut self, a: u32) { self.att = 0; let (hi, c) = (1 + self.r.n(3), self.c.clone()); let mut q = self.rq(hi, &c); q.dext = 200; q.capmin = false; let (nt, who) = (self.sync(hi, &c), self.mem[self.hosts[hi].ac[0]].clone()); let b = BR + self.r.p(70) as u32; let k = self.ask(&q, &nt, b, &who);
    while self.c.next() + 1 < a { self.mine(false, 0); } let (hj, c, z) = ((hi + 1) % 4, self.c.clone(), self.r.d()); let q = self.rq(hj, &c); let ok = self.send(hj, q.clone(), z, c, true, true).is_some(); let m = std::mem::take(&mut self.mp); self.expect.clear(); self.mine(false, 0); self.mp = m;
    let n = a + 9 + self.r.n(8) as u32; while self.c.next() < n { self.mine(false, 0); } self.cnt("branch.cross"); if ok { if self.r.p(60) { self.op_retry(); } else { let (c, sv) = (self.c.clone(), std::mem::take(&mut self.hosts[hj].disk)); self.send(hj, q, z, c, false, true); self.hosts[hj].disk = sv; } }
    if let Some(k) = k { let mut j = self.jobs[k].clone(); j.1.br = BR + 1; self.scs.entry(j.1.sh()).or_default().push(j.0.sc); self.jobs.push(j); self.complete(self.jobs.len() - 1); self.complete(k); let id = self.jobs[k].1.id(); for _ in 0..3 { self.mine(true, 0); if self.c.b.last().unwrap().txs.iter().any(|v| v.e.id() == id) { self.cnt("branch.early mined"); } } } }
  /// after the upgrade the prover completes what was approved before it, for either branch
  pub fn op_branch(&mut self) { let a = F.get().a; if self.c.next() < a { if self.c.next() + 45 > a && self.r.p(60) { self.cross(a); } else if self.c.next() + 12 > a && self.r.p(50) { while self.c.next() < a + self.r.n(14) as u32 { self.mine(false, 0); } } return; } let l: Vec<usize> = (0..self.jobs.len()).filter(|k| self.jobs[*k].0.h < a && (self.jobs[*k].1.br > BR || k % 3 == 0)).collect(); if l.is_empty() { return; }
    self.att = 0; for _ in 0..3 { let mut k = l[self.r.n(l.len())]; if self.jobs[k].1.br == BR && self.jobs[k].0.ins.iter().any(|x| x.0.acc != self.ac[7].acc && x.0.acc != self.ac[ATT].acc) && self.r.p(50) { let mut j = self.jobs[k].clone(); let s = self.scs.get(&j.1.sh()).cloned().unwrap_or_default(); j.1.br += 1; self.scs.entry(j.1.sh()).or_default().extend(s); self.jobs.push(j); k = self.jobs.len() - 1; } self.complete(k); } self.cnt("branch.late"); self.mine(true, 0); }
}
