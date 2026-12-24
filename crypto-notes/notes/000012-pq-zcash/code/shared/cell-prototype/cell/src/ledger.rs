//! The chain keeps an archive (bodies, leaves, block trees) for tests and servers; rules read only roots, prices, recent cell counts, XB, pool and UTXOs.
use crate::{objects::*, proofs::*, signature::ideal_verify, tree::*, tx::*}; use base::*; use std::collections::{HashMap, HashSet}; use std::sync::{Arc, Mutex};
pub type E = &'static str;
/// Exclusion backend. Calls for block t: per cell, cell(); per nf in order, fresh() then file(); then items(), end(). On any error: rewind(t - 1).
pub trait Xb: Clone { /** is nf absent from the set */ fn fresh(&self, nf: &Dg) -> bool; fn file(&mut self, t: u64, nf: &Dg);
    /// h: the anchor; map: the kind of the cell's map leaf (empty = cell, else the bits e); paths: its raw paths (evidence). Returns the digest that must be active (d or d').
    fn cell(&self, _t: u64, _h: u64, d: &Dg, _nf: &[Dg; 2], map: &[u8], paths: &[u8]) -> Result<Dg, E> { if need("excl.off", map.is_empty() && paths.is_empty()) { Ok(*d) } else { Err("excl.off") } }
    /// Apply the update items; returns further digests that must be active (indexed after the cells).
    fn items(&mut self, _t: u64, items: &[u8]) -> Result<Vec<Dg>, E> { if need("excl.off", items.is_empty()) { Ok(vec![]) } else { Err("excl.off") } }
    fn end(&mut self); /** back to the state after block t */ fn rewind(&mut self, t: u64); }
/// Native instance: the whole set, kept in order.
#[derive(Clone, Default)] pub struct NfSet { pub set: HashSet<Dg>, log: Vec<(u64, Dg)> }
impl Xb for NfSet { fn fresh(&self, nf: &Dg) -> bool { !self.set.contains(nf) } fn file(&mut self, t: u64, nf: &Dg) { self.set.insert(*nf); self.log.push((t, *nf)); }
    fn end(&mut self) {}
    fn rewind(&mut self, t: u64) { while self.log.last().is_some_and(|e| e.0 > t) { self.set.remove(&self.log.pop().unwrap().1); } } }
/// ctx after block t - 1.
#[derive(Clone, Copy, Debug, Default, PartialEq)] pub struct Header { pub prev: Dg, pub ntx: u32, pub txids: Dg, pub wtxids: Dg, pub evidence: Dg, pub durable: Dg, pub ctx: Dg, pub cs: Dg, pub nonce: u64 }
impl Header { pub fn hash(&self) -> Dg { list("pq.Header", &[self.prev, [self.ntx as u64, self.nonce, 0, 0], self.txids, self.wtxids, self.evidence, self.durable, self.ctx, self.cs]) } }
/// txs[0] is the coinbase. stamps: (indices of the active leaves among the block's digests, bytes). xmap, xpaths: empty, or one entry per cell.
#[derive(Clone, Debug, Default)] pub struct Block { pub hdr: Header, pub txs: Vec<Vec<u8>>, pub stamps: Vec<(Vec<u32>, Vec<u8>)>, pub xmap: Vec<Vec<u8>>, pub xpaths: Vec<Vec<u8>>, pub items: Vec<u8> }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Leaf { pub cm: Dg, pub meta: Meta }
pub struct Rec { pub hdr: Header, pub hash: Dg, pub txs: Vec<Tx>, pub leaves: Vec<Leaf>, pub tree: Tree, pub root: Dg, pub b: u64, pub pool: i128, spent: Vec<(Dg, XOut)>, made: Vec<Dg> }
pub struct Checked { pub fee: i128, pub burn: u64, pub phi: u64, pub public: i128, pub h: u64, pub ds: Vec<Dg> }
pub struct Chain<B: Xb = NfSet> { pub p: Params, pub blocks: Vec<Arc<Rec>>, pub xb: B, pub utxo: HashMap<Dg, XOut>, epo: Tree, glo: Tree, view: Mutex<HashMap<(u64, bool), Arc<Tree>>> }
impl<B: Xb> Clone for Chain<B> { fn clone(&self) -> Self { Chain { p: self.p.clone(), blocks: self.blocks.clone(), xb: self.xb.clone(), utxo: self.utxo.clone(), epo: self.epo.clone(), glo: self.glo.clone(), view: Mutex::new(self.view.lock().unwrap().clone()) } } }
/// One entry of cs per transaction; a client without c takes Cell digests through compact_digest.
pub fn cs_tx(m: usize, nx: u64, h: u64, core: &Dg, compact: &Dg) -> Dg { list("pq.CsTx", &[[m as u64, nx, h, 0], *core, *compact]) }
pub fn cs_of(t: u64, txs: &[Tx]) -> Dg { list("pq.Cs", &[list("pq.CsTxs", &txs.iter().map(|x| { let s = x.sections(); cs_tx(x.m(), (x.m() > 0) as u64 * x.x.count(), if x.m() > 0 { x.anchor(t).unwrap_or(!0) } else { 0 }, &s[0], &s[1]) }).collect::<Vec<_>>()), list("pq.CsMints", &txs.iter().flat_map(|x| &x.mints).map(|m| b2("pq.Mint", &m.enc())).collect::<Vec<_>>())]) }
/// Leaves of block t in order, mints last. The mint index counts mints.
pub fn leaves(b: impl Fn(u64) -> u64, bx: u64, t: u64, txs: &[Tx]) -> Vec<Leaf> { let mut o = vec![]; for x in txs { for (a, cm) in x.cells.iter().flat_map(|c| c.cm).enumerate() { o.push(Leaf { cm, meta: Meta { amt: if a == 0 && on("file.fee.leaf") { phi(x.m(), &x.x, b(x.anchor(t).unwrap_or(0)), bx) } else { 0 }, ..Default::default() } }); } }
    for (i, m) in txs.iter().flat_map(|x| &x.mints).enumerate() { let q = on("file.mint.pos") as u64; o.push(Leaf { cm: m.cm, meta: if on("file.mint.mode") { Meta { mode: 1, amt: m.mu, w2: q * t, w3: q * i as u64 } } else { Meta::default() } }); } o }
fn blobs(p: &str, v: impl Iterator<Item = Vec<u8>>) -> Dg { list(p, &v.map(|b| b2("pq.Blob", &b)).collect::<Vec<_>>()) }
macro_rules! must { ($n:expr, $c:expr) => { if !need($n, $c) { return Err($n); } } }
pub const MAX_SUPPLY: i128 = 2_100_000_000_000_000;
impl<B: Xb> Chain<B> {
    /// Block 0 is empty.
    pub fn new(p: &Params, mut xb: B) -> Self { assert!(8 <= p.bmin && p.bx < 1 << 36 && p.price.iter().all(|x| p.bmin <= x.1 && x.1 < 1 << 36)); xb.end(); let mut c = Chain { p: p.clone(), blocks: vec![], xb, utxo: HashMap::new(), epo: Tree::new(p.dblk, p.depo, vec![]), glo: Tree::new(p.dblk + p.depo, p.dglo, vec![]), view: Default::default() }; c.close(Header::default(), vec![], 0, vec![]); c }
    pub fn tip(&self) -> u64 { self.blocks.len() as u64 - 1 } pub fn pool(&self) -> i128 { self.blocks.last().unwrap().pool } pub fn hash(&self, h: u64) -> Dg { self.blocks[h as usize].hash }
    pub fn ctx(&self, h: u64) -> Option<Ctx> { self.blocks.get(h as usize).map(|r| Ctx { h, root: r.root, b: r.b, bx: self.p.bx }) }
    /// Build anchor: the greatest multiple of 8 at most tip - 10
    pub fn anchor(&self) -> Option<Ctx> { self.ctx(self.tip().checked_sub(10)? / 8 * 8) }
    pub fn branch(&self) -> u32 { self.p.branch(self.tip() + 1) } pub fn prevs(&self, x: &X) -> Option<Vec<XOut>> { x.ins.iter().map(|i| self.utxo.get(i).copied()).collect() }
    /// Transaction checks for the next block; returns the cells' digests d.
    pub fn check_tx(&self, x: &Tx, coinbase: bool) -> Result<Checked, E> { let (p, t, m) = (&self.p, self.tip() + 1, x.m()); let prev = self.prevs(&x.x).ok_or("pub.input")?; let (sh, pb) = (x.sighash(p.branch(t), &prev), x.x.public(&prev));
        must!("form.lengths", x.links.len() == m.max(1) - 1 && x.xauth.len() == prev.len() && x.cells.iter().map(|c| (&c.c, &c.out, &c.mem)).chain(x.mints.iter().map(|c| (&c.c, &c.out, &c.mem))).all(|c| (c.0.len(), c.1.len(), c.2.len()) == (p.clen, OUT, MEM)));
        must!("form.m", m <= MMAX); must!("form.mint.coinbase", coinbase || x.mints.is_empty()); must!("form.mint.count", x.mints.len() <= 16); must!("form.mint.min", x.mints.iter().all(|m| m.mu > 0)); must!("form.mint.max", x.mints.iter().all(|m| m.mu < VMAX));
        must!("form.coinbase.empty", !coinbase || m + prev.len() == 0); must!("form.coinbase.height", !coinbase || x.x.expiry as u64 == t); must!("pub.nonempty", (coinbase || m + prev.len() > 0) && m + x.x.outs.len() + x.mints.len() > 0);
        must!("pub.range", x.x.public(&[]) <= MAX_SUPPLY);
        for (i, (o, a)) in prev.iter().zip(&x.xauth).enumerate() { must!("pub.auth", ideal_verify(&o.script, &x.xdigest(p.branch(t), &sh, i, a.0), &a.1)); must!("form.sighash.all", m == 0 || a.0 == ALL); }
        must!("pub.expiry", x.x.expiry == 0 || t <= x.x.expiry as u64); must!("pub.lock", (x.x.lock as u64) < t);
        if m == 0 { let fee = -pb - x.mints.iter().map(|m| m.mu as i64 as i128).sum::<i128>(); must!("pub.value", coinbase || fee >= 0); return Ok(Checked { fee, burn: 0, phi: 0, public: 0, h: 0, ds: vec![] }); }
        must!("form.lock", x.x.lock == 0 && x.x.expiry == 0 || !prev.is_empty()); must!("form.pub", pb.abs() < VMAX as i128);
        let h = x.anchor(t).ok_or("anchor.neg")?; must!("anchor.old", h + LIFE >= t); must!("anchor.young", h + DEEP <= t); must!("anchor.branch", h >= p.fork(t).0); let c = self.ctx(h).ok_or("anchor.future")?; let f = phi(m, &x.x, c.b, c.bx); must!("form.phi", f < VMAX);
        Ok(Checked { fee: f as i128, burn: if on("form.burn") { m as u64 * (2 * c.b - p.bmin) } else { 0 }, phi: f, public: pb, h, ds: (0..m).map(|i| x.stmt(p.alg, &c, &sh, pb as i64, i).digest()).collect() }) }
    /// relay check against XB and inside the transaction
    pub fn conflicts(&self, x: &Tx) -> bool { let mut s = HashSet::new(); x.cells.iter().flat_map(|c| &c.nf).any(|n| !self.xb.fresh(n) || !s.insert(*n)) || x.x.ins.iter().any(|i| !s.insert(*i)) }
    pub fn header(&self, v: &dyn Verifier, b: &Block, txs: &[Tx]) -> Header { let t = self.tip() + 1; let (br, c) = (self.p.branch(t), self.ctx(t - 1).unwrap()); let ids: Vec<Dg> = txs.iter().map(|x| x.txid(br)).collect(); let n: Vec<usize> = b.stamps.iter().map(|s| v.map(&s.1, &vec![Z; s.0.len()]).unwrap_or(0)).collect();
        Header { prev: self.hash(t - 1), ntx: txs.len() as u32, txids: list("pq.TxIds", &ids), wtxids: list("pq.WtxIds", &txs.iter().zip(&ids).flat_map(|(x, i)| [*i, x.auth_digest()]).collect::<Vec<_>>()),
            evidence: list("pq.Evid", &[blobs("pq.Stamps", b.stamps.iter().zip(&n).map(|(s, n)| s.1[*n..].to_vec())), blobs("pq.Paths", b.xpaths.iter().cloned())]),
            durable: list("pq.Durable", &[blobs("pq.Maps", b.stamps.iter().zip(&n).flat_map(|(s, n)| [s.0.iter().flat_map(|i| i.to_le_bytes()).collect(), s.1[..*n].to_vec()])), blobs("pq.XMaps", b.xmap.iter().cloned()), b2("pq.Items", &b.items)]),
            ctx: list("pq.Ctx", &[c.root, [c.b, 0, 0, 0]]), cs: cs_of(t, txs), nonce: b.hdr.nonce } }
    pub fn apply(&mut self, v: &dyn Verifier, b: &Block) -> Result<(), E> { let r = self.run(v, b); if r.is_err() { self.xb.rewind(self.tip()); } r }
    fn run(&mut self, v: &dyn Verifier, b: &Block) -> Result<(), E> { let (p, t) = (self.p.clone(), self.tip() + 1);
        let txs: Vec<Tx> = b.txs.iter().map(|x| Tx::decode(&p, x)).collect::<Option<_>>().ok_or("form.canonical")?; let (h, g) = (self.header(v, b, &txs), &b.hdr); if txs.is_empty() { return Err("form.coinbase"); }
        for (n, ok) in [("head.prev", h.prev == g.prev), ("head.count", h.ntx == g.ntx), ("head.txids", h.txids == g.txids), ("head.wtxids", h.wtxids == g.wtxids), ("head.evidence", h.evidence == g.evidence), ("head.durable", h.durable == g.durable), ("head.ctx", h.ctx == g.ctx), ("head.cs", h.cs == g.cs)] { must!(n, ok); }
        let n: usize = txs.iter().map(|x| x.m()).sum(); must!("form.cells", n <= p.max_cells()); must!("form.bytes", b.txs.iter().zip(&txs).map(|(y, x)| if x.m() > 0 { x.xbytes() } else { y.len() - x.mints.len() * (40 + NL + p.clen + OUT + MEM) }).sum::<usize>() + 236 <= p.max_bytes); must!("stamps.paths", b.xpaths.iter().map(|x| x.len()).sum::<usize>() <= 1 << 16); must!("excl.shape", [&b.xmap, &b.xpaths].iter().all(|e| e.len() == n && e.iter().any(|x| !x.is_empty()) || e.is_empty()));
        let (mut ds, mut sum, mut pool, mut xs) = (vec![], p.subsidy as i128, self.pool(), HashSet::new());
        for (k, x) in txs.iter().enumerate() { let c = self.check_tx(x, k == 0)?; sum += c.fee - c.burn as i128; for i in &x.x.ins { must!("pub.once", xs.insert(*i)); }
            for (q, d) in x.cells.iter().zip(&c.ds) { fn g(e: &[Vec<u8>], i: usize) -> &[u8] { e.get(i).map_or(&[], |x| &x[..]) } ds.push(self.xb.cell(t, c.h, d, &q.nf, g(&b.xmap, ds.len()), g(&b.xpaths, ds.len()))?);
                for n in &q.nf { must!("file.nonzero", *n != Z); must!("file.new", self.xb.fresh(n)); self.xb.file(t, n); } }
            pool -= c.public + c.phi as i128; must!("counter", pool >= 0); } pool += txs.iter().flat_map(|x| &x.mints).map(|m| m.mu as i128).sum::<i128>();
        ds.extend(self.xb.items(t, &b.items)?); must!("form.coinbase.sum", sum == 0);
        must!("stamps.count", b.stamps.len() <= 2); let mut ev = 0; let (mut seen, mut maps) = (vec![false; ds.len()], b.xmap.iter().map(|x| x.len()).sum::<usize>());
        for (ix, s) in &b.stamps { let a: Vec<Dg> = ix.iter().map(|i| ds.get(*i as usize).copied()).collect::<Option<_>>().ok_or("stamps.index")?; must!("stamps.useful", ix.iter().any(|i| !seen[*i as usize]));
            let k = v.map(s, &a).ok_or("stamps.map")?; ev += v.size(s, k); must!("stamps.bytes", ev <= p.max_stamps); maps += k + 4 * ix.len(); must!("stamps.maps", maps <= 2048 + 40 * ds.len()); must!("stamps.verify", v.verify(s, &a)); for i in ix { seen[*i as usize] = true; } }
        must!("stamps.covered", seen.iter().all(|x| *x)); self.xb.end(); let spent = xs.into_iter().map(|o| (o, self.utxo.remove(&o).unwrap())).collect(); self.close(*g, txs, pool, spent); Ok(()) }
    fn close(&mut self, hdr: Header, txs: Vec<Tx>, pool: i128, spent: Vec<(Dg, XOut)>) { let (p, t) = (&self.p, self.blocks.len() as u64); let leaves = leaves(|h| self.blocks[h as usize].b, p.bx, t, &txs);
        let b = p.next_b(t, self.blocks.last().map_or(p.bmin, |r| r.b), &self.blocks.iter().rev().take(7).map(|r| &r.txs).chain([&txs]).map(|v| v.iter().map(|x| x.m() as u64).sum()).collect::<Vec<_>>()); let tree = Tree::new(0, p.dblk, leaves.iter().map(|l| lam(&l.cm, &l.meta)).collect()); let mut made = vec![];
        for x in txs.iter().filter(|x| !x.x.outs.is_empty()) { let id = x.txid(p.branch(t)); for (i, o) in x.x.outs.iter().enumerate() { made.push(outpoint(&id, i)); self.utxo.insert(outpoint(&id, i), *o); } }
        if t % p.epoch == 0 { self.epo = Tree::new(p.dblk, p.depo, vec![]); } self.epo.set((t % p.epoch) as usize, tree.root()); self.glo.set((t / p.epoch) as usize, self.epo.root());
        self.blocks.push(Arc::new(Rec { hdr, hash: hdr.hash(), txs, leaves, tree, root: self.glo.root(), b, pool, spent, made })); }
    /// A validator's reorganisation; deeper than fin it must replay from an archive.
    pub fn reorg(&mut self, h: u64) -> Result<(), E> { must!("fin", h + 128 >= self.tip()); self.rewind(h); Ok(()) }
    /// Back to the state after block h, at any depth the backend keeps.
    pub fn rewind(&mut self, h: u64) { while self.tip() > h { let r = self.blocks.pop().unwrap(); for o in &r.made { self.utxo.remove(o); } self.utxo.extend(r.spent.iter().copied()); } if on("reorg.xb") { self.xb.rewind(h); }
        self.view.lock().unwrap().retain(|k, _| k.0 <= h); let (e, g) = (self.tier(h, false), self.tier(h, true)); (self.epo, self.glo) = ((*e).clone(), (*g).clone()); }
    /// epoch or chain tier after block h
    fn tier(&self, h: u64, top: bool) -> Arc<Tree> { if let Some(t) = self.view.lock().unwrap().get(&(h, top)) { return t.clone(); } let (p, e) = (&self.p, (h / self.p.epoch) as usize);
        let t = Arc::new(if top { Tree::new(p.dblk + p.depo, p.dglo, [&self.glo.lv[0][..e], &[self.tier(h, false).root()]].concat()) } else { Tree::new(p.dblk, p.depo, self.blocks[e * p.epoch as usize..=h as usize].iter().map(|b| b.tree.root()).collect()) });
        let mut v = self.view.lock().unwrap(); if v.len() > 64 { v.clear(); } v.insert((h, top), t.clone()); t }
    /// path of leaf (height, index) under root(at)
    pub fn path(&self, at: u64, height: u64, index: usize) -> Option<Path> { if height > at || at > self.tip() || index >= self.blocks[height as usize].leaves.len() { return None; } let e = self.p.epoch;
        Some([self.blocks[height as usize].tree.path(index), self.tier(at.min(height / e * e + e - 1), false).path((height % e) as usize), self.tier(at, true).path((height / e) as usize)].concat()) }
    pub fn find(&self, cm: &Dg) -> Vec<(u64, usize, Meta)> { self.blocks.iter().enumerate().flat_map(|(h, b)| b.leaves.iter().enumerate().filter(|l| l.1.cm == *cm).map(move |(i, l)| (h as u64, i, l.meta))).collect() }
    /// Miner: what the coinbase must pay out for these transactions.
    pub fn reward(&self, txs: &[Tx]) -> Result<u64, E> { let mut s = self.p.subsidy as i128; for x in txs { let c = self.check_tx(x, false)?; s += c.fee - c.burn as i128; } Ok(s as u64) }
    /// Miner: coinbase with these mints and the rest to script; stamps are cut to the block's cells (native XB: d' = d).
    pub fn assemble(&self, ps: &dyn Ps, mints: Vec<Mint>, script: Dg, txs: &[Tx], stamps: &[St], nonce: u64) -> Result<Block, E> { let rest = self.reward(txs)?.checked_sub(mints.iter().map(|m| m.mu).sum()).ok_or("mints")?;
        let cb = Tx { x: X { expiry: self.tip() as u32 + 1, outs: if rest > 0 { vec![XOut { script, amt: rest }] } else { vec![] }, ..Default::default() }, mints, ..Default::default() }; let mut ds = vec![]; for x in txs { ds.extend(self.check_tx(x, false)?.ds); }
        let mut b = Block { stamps: index(ps, &ds, stamps), txs: [cb].iter().chain(txs).map(|x| x.encode()).collect(), ..Default::default() }; b.hdr.nonce = nonce; self.finish(ps.v(), &mut b); Ok(b) }
    /// recompute the header after editing a block
    pub fn finish(&self, v: &dyn Verifier, b: &mut Block) { let txs: Vec<Tx> = b.txs.iter().filter_map(|x| Tx::decode(&self.p, x)).collect(); b.hdr = self.header(v, b, &txs); } }
/// Cut each stamp to the wanted digests not yet active, and index them.
pub fn index(ps: &dyn Ps, ds: &[Dg], stamps: &[St]) -> Vec<(Vec<u32>, Vec<u8>)> { let mut at: HashMap<Dg, u32> = ds.iter().enumerate().map(|(i, d)| (*d, i as u32)).collect(); let all = at.clone();
    stamps.iter().filter_map(|s| ps.cut(s, &mut |d| at.remove(d).is_some())).map(|s| (s.active.iter().map(|d| all[d]).collect(), s.bytes)).collect() }
