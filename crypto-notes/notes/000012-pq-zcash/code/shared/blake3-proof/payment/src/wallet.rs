//! Host side: witnesses for slots and parts, and the ideal proof back end.
use crate::{leaf::*, ledger::*, schedule::*, tile::*, tx::*}; use auth::AuthWit; use base::*;
#[derive(Clone, Debug, Default)] pub struct Coin { pub note: Note, pub pos: Pos, pub nk: Dg, pub pol: Dg, pub ck: Option<(u64, u64, Pos)> }
impl Coin { pub fn lam(&self) -> Dg { lam(&self.note.cm(), &self.pos) } pub fn mk(&self) -> Dg { mk(&self.nk, &self.note.rcm, &self.lam()) }
    pub fn val(&self) -> u64 { if self.pos.mode == 1 { self.pos.amt } else { self.note.v.wrapping_sub(self.pos.amt) } } }
/// What the sync server saw and sent.
#[derive(Clone, Default)] pub struct Log { pub queries: Vec<(u64, u64, u32)>, pub bytes: usize }
#[derive(Debug, PartialEq)] pub enum Fail { Spent, BadReply, NotReady }
/// cover and records that reach the goal with fewest lookups, else reach furthest
fn plan(ch: &Chain, n: usize, from: u64, goal: u64) -> (u64, usize, Vec<usize>) { let mut best = (from, 0, vec![]);
    for (j, c) in ch.covers[..n].iter().enumerate() { let (mut z, mut u, mut eras) = (from, vec![], vec![]);
        for (i, r) in c.iter().enumerate() { if r.a <= z && z < r.b.min(goal) && ch.ar.tiles.contains_key(r) { if r.tid != 0 && !eras.contains(&r.tid) { if eras.len() == 2 { break; } eras.push(r.tid); } u.push(i); z = r.b; } }
        if (z.min(goal), best.2.len()) > (best.0.min(goal), u.len()) { best = (z, j, u); } } best }
pub fn lookup(ch: &Chain, r: &Rec, mk: &Dg, log: &mut Log) -> Result<Absent, Fail> { let (t, k) = (&ch.ar.tiles[r], r.key(mk)); let pb = if on("w.prefix") { ch.bits(r) } else { t.bits() }; let pre = if pb == 0 { 0 } else { k[0] >> (64 - pb) }; let a = t.serve(pre, pb);
    log.queries.push((r.t, pre, pb)); log.bytes += a.bytes(); a.open(&ch.p, r, pre, pb, &k).map_err(|_| Fail::BadReply)?.ok_or(Fail::Spent) }
/// A chain of slots ending in a spend, or in a checkpoint with counter ctr.
pub fn slots(ch: &Chain, n: &Coin, spend: bool, ctr: u64, log: &mut Log) -> Result<Vec<InW>, Fail> { slots_at(ch, ch.anchor().h, n, spend, ctr, log) }
pub fn slots_at(ch: &Chain, h: u64, n: &Coin, spend: bool, ctr: u64, log: &mut Log) -> Result<Vec<InW>, Fail> { let (mk, goal, dir) = (n.mk(), ch.ctx[&h].f, &ch.ar.view[&h][2]); if n.ck.map_or(n.pos, |k| k.2).height as u64 > h { return Err(Fail::NotReady); } let mut v = vec![];
    let mut w = InW { real: 1, coord: (n.note.a != 0) as u64, nk: n.nk, pol: n.pol, note: n.note, pos: n.pos, ctr2: ctr, ..Default::default() }; let mut z = n.pos.epoch;
    match n.ck { Some((c, k, q)) => { (w.tree, w.c, w.ctr, w.ckpos, w.inc) = (1, c, k, q, ch.incl(h, q.height, q.index)); z = c & 0xffff_ffff; } None => w.inc = ch.incl(h, n.pos.height, n.pos.index) }
    loop { let (q, j, u) = plan(ch, dir.len(), z, goal);
        if !u.is_empty() { (w.cover, w.recs, w.dir, w.look) = (1, ch.covers[j].clone(), dir.path(j), vec![Look::default(); ch.p.k]); let mut eras = vec![];
            for i in u { let r = w.recs[i]; if r.tid != 0 && !eras.contains(&(r.tid >> 8)) { eras.push(r.tid >> 8); } w.look[i] = Look { used: 1, inner: (r.tid != 0) as u64, era: (r.tid != 0 && eras[0] != r.tid >> 8) as u64, w: lookup(ch, &r, &mk, log)? }; }
            eras.resize(2, 0); w.eras = [eras[0], eras[1]]; }
        w.c2 = q; if q >= goal { w.spend = spend as u64; v.push(w); return Ok(v); } if q == z { return Err(Fail::NotReady); }
        v.push(w.clone()); w = InW { tree: 0, prev: 1, c: q, ctr, inc: vec![], cover: 0, recs: vec![], dir: vec![], look: vec![], ..w }; z = q; } }
impl InW { pub fn coin(&self) -> Coin { Coin { note: self.note, pos: self.pos, nk: self.nk, pol: self.pol, ck: None } } pub fn ck_out(&self) -> Dg { ck(&self.coin().mk(), self.c2, self.ctr2) } }
/// Everything a prover needs for one part except the signature.
#[derive(Clone, Default)] pub struct Plan { pub ins: Vec<InW>, pub outs: Vec<(OutW, Hdr)>, pub memo: Vec<u8>, pub public: i64, pub base: u16, pub k: usize, pub level: usize, pub rho: Option<[u64; 3]>, pub asset: u64,
    pub theta: Dg, pub pol: Dg, pub lo: u16, pub hi: u16, pub export: bool, pub link: [Option<Link>; 2], pub ctx: Ctx }
impl Plan {
    pub fn effect(&self) -> Effect { Effect { outs: self.outs.len(), k: self.k, lo: self.lo, hi: self.hi, rho: self.rho, theta: self.theta, pol: self.pol,
        pins: self.ins.iter().map(|i| (i.spend == 1).then(|| i.coin().lam())).collect() } }
    pub fn net(&self) -> [i64; 2] { let mut n = [-self.public, 0]; for i in &self.ins { n[i.coord as usize & 1] += (i.spend * i.coin().val()) as i64; } for o in &self.outs { n[o.0.coord as usize & 1] -= o.0.note.v as i64; }
        let l = self.link.map(|l| l.unwrap_or_default().u); [0, 1].map(|q| n[q].wrapping_add(l[0][q].wrapping_sub(l[1][q]) as i64)) }
    /// the body; z is filled by seal
    pub fn part(&self, p: &Params) -> Part { let e = self.effect(); let w0 = e.rung(0);
        Part { open: self.rho.is_some(), public: self.public, base: self.base, outs: self.outs.iter().enumerate().map(|(j, (o, h))| (if o.is_ck == 1 { self.ins[j].ck_out() } else { o.note.cm() }, *h)).collect(), memo: self.memo.clone(),
            link: self.link[1].map(|l| l.hash()), port: self.export.then(|| self.ins.last().unwrap().ck_out()), level: self.level as u8, w: e.rung(self.level), anchor: self.ctx.h as u32,
            entries: self.ins.iter().enumerate().map(|(l, i)| publish(p, &if i.spend == 1 { i.coin().mk() } else { dummy(&self.theta, &w0, l) }, self.ctx.h / p.e)).collect(), z: [0; 3] } }
    pub fn seal(&self, p: &Params, tx: &mut Tx, i: usize) { if let Some(r) = self.rho { let n = self.net(); tx.parts[i].z = bus_z(r, gamma(&tx.sighash(p)), n[0], self.asset, n[1]); } }
    pub fn msg(&self, p: &Params, tx: &Tx) -> Dg { msg(&tx.sighash(p), self.lo, self.hi) }
    pub fn wit(&self, p: &Params, tx: &Tx, i: usize, auth: AuthWit) -> Wit { Wit { x: tx.stmt_words(p, &self.ctx, &tx.sighash(p), i), ins: self.ins.clone(), outs: self.outs.iter().map(|o| o.0.clone()).collect(), asset: self.asset, theta: self.theta,
        cap: unary(self.k), lo: self.lo as u64, hi: self.hi as u64, rho: self.rho.unwrap_or_default(), link: self.link.map(|l| l.unwrap_or_default()), auth, ..Default::default() } } }
/// Ideal proofs for fast tests: a token per digest, issued only if every constraint of the circuit code holds.
pub struct Ideal;
impl Ideal { fn tok(d: &Dg) -> Vec<u8> { bytes(&b2("pq-ideal", &bytes(d))) }
    pub fn prove(p: &Params, w: &Wit) -> Result<Vec<u8>, Vec<&'static str>> { check(p, &Class { ins: w.ins.len(), outs: w.outs.len(), bus: w.x[0] == 1 }, w).map(|d| Ideal::tok(&d)) }
    /// to be issued only over roots of verified stamps
    pub fn cover(r: &[Dg]) -> Vec<u8> { bytes(&b2("pq-idealc", &bytes(&r.concat()))) }
    pub fn cert(ch: &mut Chain, id: u64) -> Cert { let root = ch.build(id).rec.root; Cert { id, root, proof: Ideal::tok(&root) } } }
impl Verifier for Ideal { fn stamp(&self, b: &[u8], a: &[Dg]) -> bool { a.iter().flat_map(Ideal::tok).eq(b.iter().copied()) } fn shape(&self, i: usize, o: usize) -> bool { [2, 4, 8].contains(&i) && [2, 4, 8, 32].contains(&o) }
    fn cover(&self, b: &[u8], r: &[Dg]) -> bool { Ideal::cover(r) == b }
    fn cert(&self, _: &Params, _: &Node, r: &Dg, _: &[(Dg, u64)], _: &Dg, b: &[u8]) -> bool { Ideal::tok(r) == b } }
