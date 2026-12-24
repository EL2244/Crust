//! Keys, addresses, envelope and per-cell scan over an IDEAL DK (table ek -> sd).
use crate::branch::*; use crate::ledger::*; use crate::prim::*; use std::cell::RefCell; use std::collections::HashMap; use std::rc::Rc;
pub const DK: u8 = 1; pub const NET: u8 = 0;
thread_local!(pub static KEM: RefCell<HashMap<D, D>> = RefCell::new(HashMap::new()));
pub fn dk_addr(sd: &D, d: &[u8; 16], sg: &D) -> Vec<u8> { let ek = h("ek", &[sd, d, sg]); KEM.with_borrow_mut(|k| k.insert(ek, *sd)); ek.to_vec() }
/// c = (u, v, x, tail); u from the coins, v = mu under the secret behind ek, x = d under (mu, u)
pub fn dk_enc(d: &[u8; 16], sg: &D, ek: &[u8], mu: &D, ad: &D) -> Vec<u8> { let sd = KEM.with_borrow(|k| k.get(ek).cloned().unwrap_or(h("junk", &[ek]))); let uu = h("dk.u", &[mu, d, sg, ad]);
  [&uu[..], &xor(mu, &h("dk.v", &[&sd, &uu])), &xor(d, &h("dk.x", &[mu, &uu, ad])), &xof("dk.t", &[mu, ek, &uu], CL - 80)].concat() }
pub fn dk_lab(mu: &D, c: &[u8], ad: &D) -> [u8; 16] { c16(&xor(&c[64..80], &h("dk.x", &[mu, &c[..32], ad]))) }
pub fn dk_dec(dt: &D, c: &[u8], ad: &D) -> Option<([u8; 16], D)> { let sd = h("kem", &[dt, &[cur()]]); let mu: D = xor(&c[32..64], &h("dk.v", &[&sd, &c[..32]])).try_into().unwrap(); let d = dk_lab(&mu, c, ad); let sg = h("sg", &[dt, &[cur()], &d]);
  if on("scan.reenc") { let uu = h("dk.u", &[&mu, &d, &sg, ad]); if uu[..] != c[..32] || xof("dk.t", &[&mu, &h("ek", &[&sd, &d, &sg]), &uu], CL - 80)[..] != c[80..] { return None; } } Some((d, mu)) }
#[derive(Clone, PartialEq, Debug)] pub struct Mem { pub ak: D, pub uw: D, pub c: D }
#[derive(Clone, PartialEq, Debug)] pub struct Zd { pub net: u8, pub shared: bool, pub idx: u32, pub t: u8, pub mem: Vec<Mem> }
impl Zd { pub fn ser(&self) -> Vec<u8> { let mut v = vec![self.net, self.shared as u8, self.t * on("z.t") as u8]; v.extend(le(self.idx as u64)); for m in &self.mem { v.extend(opt("z.ak", &m.ak)); v.extend(m.uw); v.extend(opt("z.c", &m.c)); } v }
  pub fn path(&self) -> Vec<u8> { [opt("key.path.net", &[self.net]), opt("key.path.kind", &[self.shared as u8]), opt("key.path.idx", &le(self.idx as u64))].concat() } }
#[derive(Debug)] pub struct Acct { pub z: Zd, pub acc: D, pub pak: Pak, pub pol: D, pub ow: D, pub chg: D, pub ovk: D, pub dk: D, pub dt: D, pub vh: D, /** vs, iv, F(vs; nk) */ #[cfg(not(feature = "crates"))] pub kc: [D; 3], #[cfg(feature = "crates")] pub k: Sk }
pub type A = Rc<Acct>;
#[cfg(not(feature = "crates"))] pub fn derive(z: &Zd) -> A { let s = z.ser(); let vs = if on("kc.vs") { h("view", &[&s]) } else { h("view", &[&h("acc", &[&s])]) };
  let leaves: [D; 16] = std::array::from_fn(|i| if i < z.mem.len() { leaf(&z.mem[i].ak, &z.mem[i].uw) } else if i == 15 { h_plf(&h("l15", &[&vs])) } else { h_plf(&h("fill", &[&vs, &[i as u8]])) });
  let pol = h_pol(z.t, &kr(&leaves)); let nk = if on("kc.nk") { h("nk.pol", &[&h("nk", &[&vs]), &pol]) } else { h("nk", &[&h("iv", &[&vs])]) }; let iv = h("iv", &[if on("kc.iv") { &vs } else { &nk }]);
  Rc::new(Acct { z: z.clone(), acc: h("acc", &[&s]), pak: Pak { nk, t: z.t, leaves }, pol, ow: h_ow(&nk, &pol), kc: [vs, iv, h("nk", &[&vs])], chg: h("chg", &[if !on("kc.chg.nk") { &nk } else if !on("kc.chg.iv") { &iv } else { &vs }]), ovk: h("ovk", &[if !on("kc.ovk.ak") { &z.mem[0].ak } else if !on("kc.ovk.iv") { &iv } else { &vs }]), dk: if on("kc.dk") { h("dk", &[&iv, &h_ow(&nk, &pol)]) } else { h("dk", &[&h("dt", &[&iv, &h_ow(&nk, &pol)])]) }, dt: h("dt", &[&iv, &h_ow(&nk, &pol)]), vh: h("hedge", &[&vs]) }) }
#[derive(Clone, PartialEq, Debug)] pub struct Addr { pub pk: D, pub net: u8, pub dkid: u8, pub d: [u8; 16], pub sg: D, pub ek: Vec<u8>, pub fp: D }
impl Addr { pub fn body(&self) -> Vec<u8> { [&[self.net, self.dkid][..], &self.d, &self.sg, &self.ek].concat() } #[cfg(not(feature = "crates"))] pub fn fp(&self) -> D { h("au", &[opt("fp.pk", &self.pk), opt("fp.body", &self.body())]) } pub fn au_ok(&self) -> bool { self.fp[..16] == self.fp()[..16] && need("adr.ek", self.ek_ok()).is_ok() } #[cfg(not(feature = "crates"))] fn ek_ok(&self) -> bool { self.ek.len() == 32 }
  /// the field fp is as claimed by whoever hands the address over (au = its first half)
  pub fn adr(&self) -> Vec<u8> { [&self.pk[..], &self.fp[..16]].concat() } }
#[cfg(not(feature = "crates"))] pub fn address(a: &Acct, d: [u8; 16], dkid: u8) -> Addr { let sg = h("sg", &[&a.dt, &[dkid], &d]); let mut x = Addr { pk: h_pk(&a.ow, &h("bl", &[&h("bk", &[&a.dk, &[dkid], &d]), &a.ow])), net: a.z.net, dkid, d, sg, ek: dk_addr(&h("kem", &[&a.dt, &[dkid]]), &d, &sg), fp: Z }; x.fp = x.fp(); x }
#[cfg(not(feature = "crates"))] pub fn label(nf: &D, n: &Nn, j: usize) -> D { h("ad0", &[&[NET], opt("ad.nf", nf), opt("ad.N", n), opt("ad.j", &[j as u8])]) }
#[cfg(not(feature = "crates"))] pub fn mlabel(t: u32, prev: &D, i: usize, mu: u64, n: &Nn) -> D { h("ad1", &[&[NET], opt("adm.height", &le(t as u64)), opt("adm.prev", prev), opt("adm.index", &le(i as u64)), opt("adm.mu", &le(mu)), n]) }
pub fn pad(k: &D, cm: &D) -> u64 { u(&h("pad", &[opt("note.pad.k", k), opt("note.pad.cm", cm)])) }
#[cfg(not(feature = "crates"))] pub fn note(k: &D, pk: &D, v: u64, rho: &D) -> (OutW, D, u64) { let rcm = h("rcm", &[opt("note.rcm.k", k), opt("note.rcm.pk", pk), opt("note.rcm.v", &le(v)), opt("note.rcm.rho", rho)]); let cm = h_cm(v, rho, &rcm, pk); (OutW { v, rcm, pk: *pk }, cm, v ^ pad(k, &cm)) }
#[cfg(not(feature = "crates"))] pub fn open(k: &D, pk: &D, rho: &D, cm: &D, hdr: Option<u64>, amt: u64) -> Option<OutW> { let mut v = hdr.map_or(0, |x| x ^ pad(k, cm)); need("scan.zero13", v < V51).ok()?; v &= V51 - 1; let (o, c, _) = note(k, pk, v, rho);
  need("scan.cm", c == *cm).ok()?; need("scan.amtle", hdr.is_none() || amt <= v).ok()?; Some(o) }
#[cfg(not(feature = "crates"))] pub fn siv(k: &D, ad: &D, cm: &D, text: &[u8]) -> Vec<u8> { let mut p = text.to_vec(); if on("w.memo.inj") { p.push(128); } if on("w.memo.pad") { p.resize(512, 0); } let tag = c16(&h("siv", &[k, ad, cm, &p])); [&tag[..], &xor(&p, &xof("sive", &[opt("siv.k", k), &tag], 512))].concat() }
pub fn unsiv(k: &D, ad: &D, cm: &D, m: &[u8]) -> Option<Vec<u8>> { let mut p = xor(&m[16..], &xof("sive", &[opt("siv.k", k), &m[..16]], 512)); need("scan.siv", c16(&h("siv", &[k, ad, cm, &p]))[..] == m[..16]).ok()?; while p.last() == Some(&0) { p.pop(); } if on("w.memo.inj") && p.pop() != Some(128) { return None; } Some(p) }
#[cfg(not(feature = "crates"))] pub fn own_k(a: &Acct, ad: &D) -> (D, D, D) { let k = h("note", &[opt("own.chg", &a.chg), opt("own.ad", ad)]); let bl = h("obl", &[opt("own.bl.k", &k), &a.ow]); (k, bl, h_pk(&a.ow, &bl)) }
#[cfg(not(feature = "crates"))] pub fn seed(ovk: &D, ad: &D, adr: &[u8], fs: &D) -> D { h("seed", &[opt("mu.ovk", ovk), &[cur()], opt("mu.ad", ad), opt("mu.adr", adr), opt("mu.fs", fs)]) }
#[cfg(not(feature = "crates"))] pub fn pay_k(mu: &D, ad: &D, d: &[u8; 16], pk: &D) -> D { h("gnote", &[opt("k.mu", mu), opt("k.ad", ad), opt("k.d", d), opt("k.pk", pk)]) }
#[cfg(not(feature = "crates"))] pub fn omask(ovk: &D, ad: &D, cm: &D, fs: &D) -> Vec<u8> { xof("out", &[opt("out.ovk", ovk), opt("out.ad", ad), opt("out.cm", cm), opt("out.fs", fs)], 48) }
#[derive(Clone)] pub struct Env { pub o: OutW, pub cm: D, pub hdr: u64, pub c: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8>, pub k: D, pub mu: D }
#[cfg(not(feature = "crates"))] pub fn pay_mu(ovk: &D, a: &Addr, v: u64, text: &[u8], fs: &D, ad: &D, rho: &D, mu: D) -> Env { let k = pay_k(&mu, ad, &a.d, &a.pk); let (o, cm, hdr) = note(&k, &a.pk, v, rho);
  Env { o, cm, hdr, c: dk_enc(&a.d, &a.sg, &a.ek, &mu, ad), out: xor(&a.adr(), &omask(ovk, ad, &cm, fs)), mem: siv(&k, ad, &cm, text), k, mu } }
pub fn pay(ovk: &D, a: &Addr, v: u64, text: &[u8], fs: &D, ad: &D, rho: &D) -> Env { set_dk(a.dkid); pay_mu(ovk, a, v, text, fs, ad, rho, seed(ovk, ad, &a.adr(), fs)) }
pub fn mint(ovk: &D, a: &Addr, mu: u64, t: u32, prev: &D, i: usize, n: Nn) -> Mint { let ad = mlabel(t, prev, i, mu, &n); let e = pay(ovk, a, 0, b"", &Z, &ad, &ad); Mint { mu, cm: e.cm, n, c: e.c, out: e.out, mem: e.mem } }
#[cfg(not(feature = "crates"))] pub fn dummy(a: &Acct, n: &Nn, j: usize) -> Op { let f = |t: E| h(t, &[opt("dum.chg", &a.chg), &a.ow, opt("dum.N", n), opt("dum.j", &[j as u8])]); Op { bl: f("dum.bl"), rho: f("dum.rho"), rcm: f("dum.rcm"), ..Op::default() } }
#[cfg(not(feature = "crates"))] pub fn fill(x: &D) -> Vec<u8> { xof("fill", &[x], CL) }
/// a sent record is the account's own only beside its own input
pub fn authored(a: &Acct, c: &Cell, held: impl Fn(&D) -> bool) -> bool { !on("scan.out.own") || on("scan.out.held") && held(&c.nf[1]) || on("scan.out.dummy") && dummy(a, &c.n, 1).nf(&a.pak.nk, &a.ow) == c.nf[1] }
#[derive(Clone, PartialEq, Debug)] pub struct Got { pub op: Op, pub nf: D, pub t: u32, pub own: bool, pub text: Option<Vec<u8>> }
fn got(a: &Acct, bl: D, o: OutW, rho: D, w: [u64; 4], pos: usize, t: u32, own: bool, text: Option<Vec<u8>>) -> Got { let op = Op { bl, v: o.v, rho, rcm: o.rcm, w, pos }; Got { nf: op.nf(&a.pak.nk, &a.ow), op, t, own, text } }
#[cfg(not(feature = "crates"))] fn inc(a: &Acct, c: &[u8], ad: &D, rho: &D, cm: &D, hdr: Option<u64>, mem: &[u8]) -> Option<(D, OutW, Option<Vec<u8>>)> { let (d, mu) = dk_dec(&a.dt, c, ad)?; let bl = h("bl", &[&h("bk", &[&a.dk, &[cur()], &d]), &a.ow]); let pk = h_pk(&a.ow, &bl); let k = pay_k(&mu, ad, &d, &pk);
  let o = open(&k, &pk, rho, cm, hdr, 0)?; let m = unsiv(&k, ad, cm, mem); if !on("scan.memo.optional") && m.is_none() { return None; } Some((bl, o, m)) }
/// In and (full = fvk level) Own on one cell; amt0 = phi for cell 0
#[cfg(not(feature = "crates"))] pub fn scan_cell(a: &Acct, full: bool, c: &Cell, amt0: u64, pos: usize, t: u32) -> [Option<Got>; 2] { scan_at(t); std::array::from_fn(|j| { let ad = label(&c.nf[j], &c.n, j); let amt = if j == 0 && on("scan.amt") { amt0 } else { 0 };
  if full && on(if j == 0 { "scan.own0" } else { "scan.own1" }) { let (k, bl, pk) = own_k(a, &ad); if let Some(o) = open(&k, &pk, &c.nf[j], &c.cm[j], Some(c.hdr[j]), amt) { return Some(got(a, bl, o, c.nf[j], [0, amt, 0, 0], pos + j, t, true, None)); } }
  if j == 1 && on("scan.in") { let (bl, o, m) = inc(a, &c.c, &ad, &c.nf[1], &c.cm[1], Some(c.hdr[1]), &c.mem)?; return Some(got(a, bl, o, c.nf[1], [0; 4], pos + 1, t, false, m)); } None }) }
#[cfg(not(feature = "crates"))] pub fn scan_mint(a: &Acct, m: &Mint, t: u32, prev: &D, i: usize, pos: usize) -> Option<Got> { if !on("scan.mint") { return None; } scan_at(t); let ad = mlabel(t, prev, i, m.mu, &m.n); let (bl, o, x) = inc(a, &m.c, &ad, &ad, &m.cm, None, &m.mem)?; Some(got(a, bl, o, ad, [1, m.mu, t as u64, i as u64], pos, t, false, x)) }
#[cfg(not(feature = "crates"))] pub fn scan_out(ovk: &D, c: &Cell) -> Option<(Vec<u8>, u64, Option<Vec<u8>>)> { let ad = label(&c.nf[1], &c.n, 1); let adr = xor(&c.out, &omask(ovk, &ad, &c.cm[1], &Z)); let mu = seed(ovk, &ad, &adr, &Z); let d = dk_lab(&mu, &c.c, &ad); let pk: D = adr[..32].try_into().unwrap();
  let k = pay_k(&mu, &ad, &d, &pk); let o = open(&k, &pk, &c.nf[1], &c.cm[1], Some(c.hdr[1]), 0)?; Some((adr, o.v, unsiv(&k, &ad, &c.cm[1], &c.mem))) }
#[cfg(feature = "crates")] include!("envelope_crates.rs");
