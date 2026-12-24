//! Wire format and identifiers. Public value (X) is an abstract stub: unspent outputs under an ideal signature.
use crate::objects::*; use base::*;
pub const NL: usize = 24; pub const OUT: usize = 48; pub const MEM: usize = 528; pub const ALL: u8 = 1;
#[derive(Clone, Debug, Default, PartialEq)] pub struct Cell { pub nf: [Dg; 2], pub cm: [Dg; 2], pub n: [u8; NL], pub hdr: [u64; 2], pub c: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8> }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Mint { pub mu: u64, pub cm: Dg, pub n: [u8; NL], pub c: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8> }
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct XOut { pub script: Dg, pub amt: u64 }
/// ins: outpoints. A coinbase carries its height in expiry.
#[derive(Clone, Debug, Default, PartialEq)] pub struct X { pub lock: u32, pub expiry: u32, pub ins: Vec<Dg>, pub outs: Vec<XOut> }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Tx { pub x: X, pub cells: Vec<Cell>, pub mints: Vec<Mint>, /** mutable */ pub h8: u8, pub s: [u64; 2], pub links: Vec<Dg>, /** (hash type, signature) per X input */ pub xauth: Vec<(u8, Dg)> }
pub fn cs(o: &mut Vec<u8>, n: usize) { if n < 253 { o.push(n as u8) } else { o.push(253); o.extend((n as u16).to_le_bytes()) } }
pub fn list(p: &str, v: &[Dg]) -> Dg { b2(p, &[&(v.len() as u32).to_le_bytes()[..], &bytes(&v.concat())].concat()) }
fn keep(n: &'static str, d: Dg) -> Dg { if on(n) { d } else { Z } }
impl Cell { pub fn core(&self) -> Vec<u8> { bytes(&[self.nf, self.cm].concat().concat()) } pub fn compact(&self) -> Vec<u8> { [&self.n[..], &bytes(&self.hdr), &self.c].concat() } pub fn rest(&self) -> Vec<u8> { [&self.out[..], &self.mem].concat() }
    /// what a device needs of a cell outside its range
    pub fn digests(&self) -> [Dg; 3] { let mut c = self.core(); if !on("id.nf") { c[..64].fill(0) } if !on("id.cm") { c[64..].fill(0) } [b2("pq.CellCore", &c), compact_digest(&self.n, &self.hdr, &b2("pq.CellC", &self.c)), b2("pq.CellRest", &self.rest())] } }
pub fn compact_digest(n: &[u8; NL], hdr: &[u64; 2], c: &Dg) -> Dg { b2("pq.CellCompact", &[&n[..], &bytes(hdr), &bytes(c)].concat()) }
impl Mint { pub fn enc(&self) -> Vec<u8> { [&self.mu.to_le_bytes()[..], &bytes(&self.cm), &self.n, &self.c, &self.out, &self.mem].concat() } }
fn outs(o: &mut Vec<u8>, v: &[XOut]) { cs(o, v.len()); for x in v { o.extend(bytes(&x.script)); o.extend(x.amt.to_le_bytes()); } }
impl X { pub fn enc(&self) -> Vec<u8> { let mut o = [self.lock.to_le_bytes(), self.expiry.to_le_bytes()].concat(); cs(&mut o, self.ins.len()); for i in &self.ins { o.extend(bytes(i)); } outs(&mut o, &self.outs); o }
    /// n_X = max(inputs, outputs)
    pub fn count(&self) -> u64 { self.ins.len().max(self.outs.len()) as u64 }
    /// pub = X out - X in; prev = the spent outputs
    pub fn public(&self, prev: &[XOut]) -> i128 { self.outs.iter().map(|o| o.amt as i128).sum::<i128>() - prev.iter().map(|o| o.amt as i128).sum::<i128>() } }
/// The three effecting digests from per-cell digests.
pub fn sections(d: &[[Dg; 3]]) -> [Dg; 3] { std::array::from_fn(|k| list(["pq.Core", "pq.Compact", "pq.Rest"][k], &d.iter().map(|x| x[k]).collect::<Vec<_>>())) }
fn tree(pers: &str, branch: u32, s: &[Dg; 3], x: &X, mints: &[Mint], prev: Dg) -> Dg { list(pers, &[keep("id.branch", [branch as u64, 0, 0, 0]), s[0], keep("id.compact", s[1]), keep("id.rest", s[2]), keep("id.x", b2("pq.X", &x.enc())), list("pq.Mints", &mints.iter().map(|m| b2("pq.Mint", &m.enc())).collect::<Vec<_>>()), prev]) }
pub fn txid_from(branch: u32, s: &[Dg; 3], x: &X, mints: &[Mint]) -> Dg { tree("pq.TxId", branch, s, x, mints, Z) }
/// the mint list is empty wherever something is signed
pub fn sighash_from(branch: u32, s: &[Dg; 3], x: &X, prev: &[XOut]) -> Dg { let mut o = vec![]; outs(&mut o, prev); tree("pq.SigHash", branch, s, x, &[], keep("id.prev", b2("pq.Prev", &o))) }
pub fn phi(m: usize, x: &X, b: u64, bx: u64) -> u64 { (2 * m as u64).saturating_mul(b).saturating_add(if on("fee.nx") { x.count().saturating_mul(bx) } else { 0 }) }
/// message of X input i; sh = the sighash for type ALL (see Tx::xdigest for the others)
pub fn xmsg(sh: &Dg, x: &X, i: usize, ty: u8) -> Dg { list("pq.XMsg", &[*sh, x.ins[i], [i as u64, ty as u64, 0, 0]]) }
pub fn outpoint(txid: &Dg, i: usize) -> Dg { list("pq.XOut", &[*txid, [i as u64, 0, 0, 0]]) }
struct Rd<'a>(&'a [u8]);
impl<'a> Rd<'a> { fn n(&mut self, n: usize) -> Option<&'a [u8]> { if n > self.0.len() { return None; } let (a, b) = self.0.split_at(n); self.0 = b; Some(a) }
    fn u(&mut self, n: usize) -> Option<u64> { Some(words(self.n(n)?)[0]) } fn d(&mut self) -> Option<Dg> { words(self.n(32)?).try_into().ok() } fn v(&mut self, n: usize) -> Option<Vec<u8>> { Some(self.n(n)?.to_vec()) }
    fn cs(&mut self) -> Option<usize> { let n = self.u(1)?; Some(if n >= 253 { self.u(2)? } else { n } as usize) } }
impl Tx { pub fn m(&self) -> usize { self.cells.len() } pub fn sections(&self) -> [Dg; 3] { sections(&self.cells.iter().map(|c| c.digests()).collect::<Vec<_>>()) }
    pub fn txid(&self, branch: u32) -> Dg { txid_from(branch, &self.sections(), &self.x, &self.mints) }
    pub fn sighash(&self, branch: u32, prev: &[XOut]) -> Dg { sighash_from(branch, &self.sections(), &self.x, prev) }
    /// other types than ALL (stub) cover the branch, the input and the three digests only
    pub fn xdigest(&self, branch: u32, sh: &Dg, i: usize, ty: u8) -> Dg { xmsg(&if ty == ALL { *sh } else { list("pq.XOther", &[[branch as u64, 0, 0, 0], keep("id.other", list("pq.XSect", &self.sections()))]) }, &self.x, i, ty) }
    /// what the byte limit counts when m > 0
    pub fn xbytes(&self) -> usize { (self.x.ins.len() + self.x.outs.len() > 0) as usize * (self.x.enc().len() - 8 + 33 * self.xauth.len()) }
    pub fn mutable(&self) -> Vec<u8> { if self.cells.is_empty() { vec![] } else { [&[self.h8][..], &bytes(&self.s), &bytes(&self.links.concat())].concat() } }
    fn auth(&self) -> Vec<u8> { let mut o = self.mutable(); for a in &self.xauth { o.push(a.0); o.extend(bytes(&a.1)); } o }
    pub fn auth_digest(&self) -> Dg { b2("pq.Auth", &self.auth()) }
    pub fn set_anchor(&mut self, h: u64) { assert!(h % 8 == 0); self.h8 = (h / 8) as u8 }
    /// the greatest h <= t with this byte
    pub fn anchor(&self, t: u64) -> Option<u64> { (t / 8).checked_sub(((t / 8) as u8).wrapping_sub(self.h8) as u64).map(|q| 8 * q) }
    pub fn stmt(&self, alg: u64, c: &Ctx, sh: &Dg, public: i64, i: usize) -> Stmt { let l = |k: usize| *self.links.get(k).unwrap_or(&Z); let q = &self.cells[i];
        Stmt { alg, i: i as u64, m: self.m() as u64, h: c.h, phi: phi(self.m(), &self.x, c.b, c.bx), public, root: c.root, sh: *sh, nf: q.nf, cm: q.cm, lk: [l(i.wrapping_sub(1)), l(i)], s: self.s } }
    pub fn encode(&self) -> Vec<u8> { let mut o = self.x.enc(); cs(&mut o, self.m()); for f in [Cell::core, Cell::compact, Cell::rest] { for c in &self.cells { o.extend(f(c)); } }
        if self.cells.is_empty() { cs(&mut o, self.mints.len()); for m in &self.mints { o.extend(m.enc()); } } o.extend(self.auth()); o }
    pub fn decode(p: &Params, b: &[u8]) -> Option<Tx> { let mut r = Rd(b); let mut t = Tx::default(); (t.x.lock, t.x.expiry) = (r.u(4)? as u32, r.u(4)? as u32);
        for _ in 0..r.cs()? { t.x.ins.push(r.d()?); } for _ in 0..r.cs()? { t.x.outs.push(XOut { script: r.d()?, amt: r.u(8)? }); }
        let m = r.cs()?; for _ in 0..m { t.cells.push(Cell { nf: [r.d()?, r.d()?], cm: [r.d()?, r.d()?], ..Default::default() }); }
        for c in &mut t.cells { (c.n, c.hdr, c.c) = (r.n(NL)?.try_into().ok()?, [r.u(8)?, r.u(8)?], r.v(p.clen)?); } for c in &mut t.cells { (c.out, c.mem) = (r.v(OUT)?, r.v(MEM)?); }
        if m == 0 { for _ in 0..r.cs()? { t.mints.push(Mint { mu: r.u(8)?, cm: r.d()?, n: r.n(NL)?.try_into().ok()?, c: r.v(p.clen)?, out: r.v(OUT)?, mem: r.v(MEM)? }); } }
        else { (t.h8, t.s) = (r.u(1)? as u8, [r.u(8)?, r.u(8)?]); for _ in 1..m { t.links.push(r.d()?); } }
        for _ in 0..t.x.ins.len() { t.xauth.push((r.u(1)? as u8, r.d()?)); } need("form.canonical", t.encode() == b).then_some(t) } }
