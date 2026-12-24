//! Mempool rules for transactions with cells and raw proofs (native XB; paths, aggregate relay and relay under a cut seal are not modelled).
use crate::{ledger::*, objects::*, proofs::*, tx::*}; use base::*; use std::collections::{HashMap, HashSet};
#[derive(Clone)] pub struct Entry { pub tx: Tx, pub proofs: Vec<St>, pub h: u64 }
/// held: nf or outpoint -> (txid, h, digest of branch and ctx(h), version, last height); h = !0 for m = 0. The caches hold last heights.
#[derive(Clone, Default)] pub struct Pool { pub txs: HashMap<Dg, Entry>, held: HashMap<Dg, Rc>, bad: HashMap<Dg, u64>, evicted: HashMap<Dg, (u8, u64)>, undone: HashMap<Dg, u64>, plain: HashSet<Dg> }
type Rc = (Dg, u64, Dg, Dg, u64);
fn cx<B: Xb>(c: &Chain<B>, t: u64, h: u64) -> Dg { let x = c.ctx(h).unwrap_or_default(); list("pq.Rec", &[x.root, [x.b, c.p.branch(t) as u64, 0, 0]]) }
macro_rules! must { ($n:expr, $c:expr) => { if !need($n, $c) { return Err($n); } } }
fn keys(x: &Tx) -> impl Iterator<Item = Dg> + '_ { x.cells.iter().flat_map(|c| c.nf).chain(x.x.ins.iter().copied()) }
fn ver(id: &Dg, x: &Tx) -> Dg { list("pq.Version", &[*id, b2("pq.Mutable", &x.mutable())]) }
fn live<B: Xb>(c: &Chain<B>, o: &Rc) -> bool { o.4 > c.tip() && (!on("relay.gone") || cx(c, c.tip() + 1, o.1) == o.2) }
impl Pool { pub fn accept<B: Xb>(&mut self, c: &Chain<B>, v: &dyn Verifier, raw: &[u8], proofs: &[Vec<u8>]) -> Result<Dg, E> { if raw.len() > 100_000 + 64 * (800 + c.p.clen) { return Err("relay.bytes"); } let x = Tx::decode(&c.p, raw).ok_or("form.canonical")?; let (t, id) = (c.tip() + 1, x.txid(c.branch()));
        if x.m() == 0 { c.check_tx(&x, false)?; must!("relay.window", !c.conflicts(&x)); must!("relay.shared", keys(&x).all(|q| self.held.get(&q).map_or(true, |o| o.0 == id || !live(c, o)))); if self.plain.insert(id) || !on("relay.renew") { let e = (t + 63).min((x.x.expiry as u64).wrapping_sub(1).saturating_add(1)); self.held.extend(keys(&x).map(|q| (q, (id, !0, cx(c, t, !0), Z, e)))); } return Ok(id); } // a transaction without cells leaves only the shared records
        must!("relay.size", 2 * x.m() as u64 + x.x.count() <= 128); let k = c.check_tx(&x, false)?; let (h, w) = (k.h, ver(&id, &x)); let left = |h: u64| (h + LIFE + 1).saturating_sub(t);
        must!("relay.dup", self.txs.get(&id).map_or(true, |o| ver(&id, &o.tx) != w)); must!("relay.once", self.evicted.get(&id).map_or(true, |n| n.0 < 2 || n.1 < t)); if self.undone.contains_key(&w) { must!("relay.left", left(h) >= 16); } else { must!("relay.newest", h + 8 >= (t - DEEP) / 8 * 8); must!("relay.expiry", x.x.expiry == 0 || x.x.expiry as u64 >= h + LIFE); }
        if let Some(o) = self.held.get(&x.cells[0].nf[0]).filter(|o| o.0 == id && o.3 != w && live(c, o)) { must!("relay.version", left(o.1) < 16 && o.1 < h); }
        must!("relay.window", !c.conflicts(&x)); must!("relay.first", keys(&x).all(|q| self.held.get(&q).map_or(true, |o| o.0 == id || !live(c, o)))); if !on("relay.order") { self.held.extend(keys(&x).map(|q| (q, (id, h, cx(c, t, h), w, h + LIFE)))); }
        must!("relay.all", proofs.len() == x.m()); for (d, q) in k.ds.iter().zip(proofs) { let f = list("pq.Bad", &[if on("relay.cache") { *d } else { Z }, b2("pq.Blob", q)]); if self.bad.contains_key(&f) { return Err("cached"); } if !need("relay.proof", v.level(q) == 0 && v.verify(q, &[*d])) { self.bad.insert(f, h + LIFE); return Err("relay.proof"); } }
        self.held.extend(keys(&x).map(|q| (q, (id, h, cx(c, t, h), w, h + LIFE)))); self.txs.insert(id, Entry { proofs: k.ds.iter().zip(proofs).map(|(d, q)| St { bytes: q.clone(), active: vec![*d] }).collect(), tx: x, h }); Ok(id) }
    /// call before Chain::rewind(to)
    pub fn disconnect<B: Xb>(&mut self, c: &Chain<B>, to: u64) { for (h, b) in c.blocks.iter().enumerate().skip(to as usize + 1) { for x in b.txs.iter().filter(|x| x.m() > 0) { let (id, a) = (x.txid(c.p.branch(h as u64)), x.anchor(h as u64).unwrap()); let w = ver(&id, x); self.undone.insert(w, a + LIFE); self.evicted.remove(&id); if on("relay.undone") { self.held.extend(keys(x).map(|q| (q, (id, a, cx(c, h as u64, a), w, a + LIFE)))); } } } }
    /// after a new tip: drop mined, conflicting and dead versions; records stay to h + 64
    pub fn sweep<B: Xb>(&mut self, c: &Chain<B>) { self.txs.retain(|_, e| !c.conflicts(&e.tx) && c.check_tx(&e.tx, false).is_ok_and(|k| k.ds.iter().zip(&e.proofs).all(|(d, s)| s.active[0] == *d))); failed(); self.held.retain(|_, o| live(c, o)); let t = c.tip(); self.bad.retain(|_, u| *u > t); self.undone.retain(|_, u| *u > t); self.evicted.retain(|_, u| u.1 > t); }
    fn ids(&self) -> Vec<Dg> { let mut v: Vec<Dg> = self.txs.keys().copied().collect(); v.sort(); v }
    /// random, weighted by 2m + n_X
    pub fn evict(&mut self, r: &mut Rng) -> Option<Dg> { let w = |e: &Entry| 2 * e.tx.m() as u64 + e.tx.x.count(); let mut k = r.below(self.txs.values().map(w).sum::<u64>().max(1)); let id = self.ids().into_iter().find(|i| { let x = w(&self.txs[i]); let hit = k < x; k = k.wrapping_sub(x); hit })?;
        let e = self.txs.remove(&id)?; let n = self.evicted.entry(id).or_default(); *n = (n.0.saturating_add(1), e.h + LIFE); self.undone.insert(ver(&id, &e.tx), e.h + LIFE); Some(id) }
    /// uniform over versions, up to a cell budget and a budget of public bytes
    pub fn choose(&self, r: &mut Rng, mut cells: usize, mut xb: usize) -> Vec<&Entry> { let (mut v, mut o) = (self.ids(), vec![]); while !v.is_empty() { let e = &self.txs[&v.swap_remove(r.below(v.len() as u64) as usize)]; if e.tx.m() <= cells && need("relay.bytes.public", e.tx.xbytes() <= xb) { cells -= e.tx.m(); xb = xb.saturating_sub(e.tx.xbytes()); o.push(e); } } o } }
