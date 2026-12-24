//! QT behind the Xb trait of the chain state, and the miner's side.
use base::*; use cell::{ledger::*, proofs::*, tx::*}; use std::collections::BTreeMap; use exclusion::{gadget::Cleared, Holder, Item, Open, QPath, State};
/// open: (height, openings) of a block that raises c; no cell can be valid in that block.
/// Keeps all undo data; a pruned node calls st.forget(128).
#[derive(Clone)] pub struct Qt { pub st: State, pub open: Option<(u64, BTreeMap<u32, Open>)> }
/// per nf: length (2 B, 0 = none), path; empty if both are absent
pub fn enc_paths(st: &State, nf: &[Dg; 2], p: &[Option<QPath>; 2]) -> Vec<u8> { if p.iter().all(|p| p.is_none()) { return vec![]; } (0..2).flat_map(|j| { let b = p[j].as_ref().map_or(vec![], |p| p.encode(&st.tw, st.p.c, &nf[j])); [(b.len() as u16).to_le_bytes().to_vec(), b].concat() }).collect() }
fn dec_paths(st: &State, nf: &[Dg; 2], mut b: &[u8]) -> Option<[Option<QPath>; 2]> { let mut o = [None, None]; if b.is_empty() { return Some(o); }
    for j in 0..2 { let n = u16::from_le_bytes(b.get(..2)?.try_into().ok()?) as usize; if n > 0 { o[j] = Some(QPath::decode(b.get(2..2 + n)?, &st.tw, st.p.c, &nf[j])?); } b = &b[2 + n..]; } (b.is_empty() && o.iter().any(|p| p.is_some())).then_some(o) }
/// 36 B an item: shard with the size bit on top, new root
pub fn enc_items(st: &State, v: &[Item]) -> Vec<u8> { v.iter().flat_map(|x| [(x.s | ((x.n != st.p.ns[0]) as u32) << 31).to_le_bytes().to_vec(), bytes(&x.rt2)].concat()).collect() }
fn why() -> E { failed().pop().unwrap_or("excl.form") }
impl Xb for Qt { fn fresh(&self, nf: &Dg) -> bool { self.st.fresh(nf) } fn file(&mut self, _: u64, nf: &Dg) { self.st.file(nf) }
    fn cell(&self, t: u64, h: u64, d: &Dg, nf: &[Dg; 2], map: &[u8], paths: &[u8]) -> Result<Dg, E> { if !need("item.off", t >= self.st.p.prune_from || map.len() + paths.len() == 0) { return Err("item.off"); } let e = match map { [] => None, [e @ 0..=3] => Some([e & 1 == 1, e & 2 == 2]), _ => return Err("excl.form") }; failed();
        self.st.clear(&exclusion::Cell { d: *d, h, nf: *nf, e, raw: dec_paths(&self.st, nf, paths).ok_or("excl.form")? }).ok_or_else(why) }
    fn items(&mut self, t: u64, b: &[u8]) -> Result<Vec<Dg>, E> { failed(); if let Some(o) = self.open.as_ref().filter(|o| o.0 == t) { self.st.deepen(&o.1).ok_or_else(why)?; } if b.len() % 36 > 0 { return Err("excl.form"); }
        let v: Vec<Item> = b.chunks(36).map(|x| { let s = u32::from_le_bytes(x[..4].try_into().unwrap()); Item { s: s & !(1 << 31), n: self.st.p.ns[(s >> 31) as usize], rt2: words(&x[4..]).try_into().unwrap() } }).collect(); self.st.items(&v).ok_or_else(why) }
    fn end(&mut self) { self.st.end() } fn rewind(&mut self, t: u64) { self.st.abort(); while self.st.t > t + 1 { assert!(self.st.rewind()); } } }
/// Entry node: paths under the roots at h; e chooses which are checked in the node (None if such a path is deeper than 17).
pub fn evidence(st: &State, ho: &Holder, h: u64, nf: &[Dg; 2], e: u8) -> Option<(Cleared, Vec<u8>)> { let (mut f, mut raw) = (Cleared { nf: *nf, ..Default::default() }, [None, None]);
    for j in 0..2 { let (rt, p) = ho.path(st, &nf[j], h)?; if e >> j & 1 == 1 { if p.sib.len() > 17 { return None; } (f.rt[j], f.p[j]) = (rt, p); } else if rt != st.tw.z { raw[j] = Some(p); } } Some((f, enc_paths(st, nf, &raw))) }
/// Miner: block with map kinds, raw paths and items; stamps are cut to the digests the rules ask for.
pub fn assemble(c: &Chain<Qt>, ps: &dyn Ps, txs: &[Tx], xmap: Vec<Vec<u8>>, xpaths: Vec<Vec<u8>>, items: &[Item], stamps: &[St]) -> Result<Block, E> { let (mut q, t, mut ds) = (c.xb.clone(), c.tip() + 1, vec![]); let g = |v: Vec<Vec<u8>>| if v.iter().all(|x| x.is_empty()) { vec![] } else { v };
    for x in txs { let k = c.check_tx(x, false)?; for (y, d) in x.cells.iter().zip(&k.ds) { ds.push(q.cell(t, k.h, d, &y.nf, &xmap[ds.len()], &xpaths[ds.len()])?); for n in &y.nf { q.file(t, n); } } } let items = enc_items(&q.st, items); ds.extend(q.items(t, &items)?);
    let mut b = c.assemble(ps, vec![], [5; 4], txs, &[], t)?; (b.stamps, b.xmap, b.xpaths, b.items) = (index(ps, &ds, stamps), g(xmap), g(xpaths), items); c.finish(ps.v(), &mut b); Ok(b) }
