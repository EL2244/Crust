//! Validator state and block rules; the archive is written by consensus but read only by servers.
use crate::{schedule::*, tile::*, tree::*, tx::*}; use base::*; use prover::field::F; use std::collections::{BTreeMap, HashMap, HashSet}; use std::sync::Arc;
pub trait Verifier { fn stamp(&self, bytes: &[u8], active: &[Dg]) -> bool; fn shape(&self, ins: usize, outs: usize) -> bool;
    fn level(&self, _bytes: &[u8]) -> u32 { 0 }
    fn cuts(&self, _bytes: &[u8]) -> usize { 0 }
    /// the non-terminal stamps can still be merged into one terminal
    fn mergeable(&self, _stamps: &[&[u8]]) -> bool { true }
    /// root of the stamp's pruned tree and the length of its durable map
    fn map(&self, _bytes: &[u8], active: &[Dg]) -> Option<(Dg, usize)> { Some((b2("pq-map", &bytes(&active.concat())), 0)) }
    fn cover(&self, _bytes: &[u8], _roots: &[Dg]) -> bool { false }
    /// digest of the prunable bytes after the map
    fn digest(&self, bytes: &[u8]) -> Dg { b2("pq-evid", bytes) }
    /// streams: the node's key chain (state, groups) at the start and at the end of its interval
    fn cert(&self, _p: &Params, _n: &Node, _root: &Dg, _streams: &[(Dg, u64)], _closing: &Dg, _proof: &[u8]) -> bool { false } }
#[derive(Clone, Default)] pub struct Cert { pub id: u64, pub root: Dg, pub proof: Vec<u8> }
/// evidence: (indices of the active parts in block order, stamp with pruned tree). The first transaction is the coinbase.
#[derive(Clone, Default)] pub struct Block { pub txs: Vec<Vec<u8>>, pub evidence: Vec<(Vec<u32>, Vec<u8>)>, pub certs: Vec<Cert>, pub nonce: u64,
    /** (range, indices into the range's stamp roots, level-14 stamp) */ pub cover: Option<(u64, Vec<u32>, Vec<u8>)>, /** proofs replaced by their digests (local, not hashed) */ pub pruned: bool }
#[derive(Clone, Debug)] pub struct Out { pub x: Dg, pub pos: Pos, pub w0: Dg, pub slot: usize, pub memo: Arc<Vec<u8>> }
#[derive(Clone, Default)] pub struct Archive { pub outs: Vec<Arc<Vec<Out>>>, pub blk: Vec<Arc<Tree>>, pub epo: Vec<Arc<Tree>>, pub tiles: HashMap<Rec, Arc<Tile>>, /** epoch, chain and cover trees at recent anchors */ pub view: BTreeMap<u64, Arc<[Tree; 3]>>, pub filed: BTreeMap<u64, Arc<Vec<Entry>>> }
#[derive(Clone)] pub struct Chain { pub p: Params, pub hash: Vec<Dg>, pub front: Vec<u64>, pub ctx: BTreeMap<u64, Ctx>, pub window: HashMap<(u64, Dg), u64>, cold: BTreeMap<u64, Vec<Entry>>, pub streams: Vec<Streams>,
    pub lane_u: Vec<Rec>, pub lane_c: Vec<Rec>, pend: Vec<Rec>, done: HashSet<u64>, pub covers: Vec<Vec<Rec>>, pub directory: Vec<(Rec, u64)>, dirh: Dg, cum: Vec<u64>, /** stamp roots of uncovered ranges */ pub roots: BTreeMap<u64, Vec<Dg>>, covered: HashMap<u64, u64>, skipped: HashSet<u64>, pub dir: Tree, pub epo: Tree, pub glo: Tree, pub pool: i64, pub xutxo: HashMap<Dg, (Dg, u64)>, pub ar: Archive }
/// Authorization of a transparent input: an ideal signature.
pub fn xsign(addr: &Dg, sig: &Dg, i: usize) -> Dg { b2("pq-xauth", &bytes(&[&addr[..], sig, &[i as u64]].concat())) }
pub fn outpoint(txid: &Dg, i: usize) -> Dg { b2("pq-xout", &bytes(&[&txid[..], &[i as u64]].concat())) }
/// One running hash chain of table keys per label slot (last: era keys), with the number of 8-key groups absorbed; each epoch is padded to a whole group.
pub type Streams = ([Dg; SLOTS + 1], u64);
/// The chains start from the empty leaf.
pub fn no_keys() -> Streams { ([hk("empty", &[]); SLOTS + 1], 0) }
pub fn absorb(s: Dg, k: &[Key]) -> Dg { k.chunks(8).fold(s, |s, g| { let mut w = g.concat(); w.resize(8 * KMAX.len(), !0); w.chunks(8).fold(s, |s, c| hw(app(D_STREAM, 0), &[&s[..], c].concat())) }) }
pub fn stream(prev: &Streams, v: &[Entry]) -> Streams { (std::array::from_fn(|w| absorb(prev.0[w], &v.iter().map(|x| mkkey(&x.id, x.lab.get(w).copied())).collect::<Vec<_>>())), prev.1 + (v.len() as u64 + 7) / 8) }
macro_rules! must { ($n:expr, $c:expr) => { if !need($n, $c) { return Err($n); } } }
impl Chain {
    /// fixture: notes that a test or benchmark places as proved leaves; a chain proper starts with none
    pub fn new(p: &Params, fixture: &[(Note, Hdr)]) -> Chain { let mut c = Chain { p: p.clone(), hash: vec![], front: vec![], ctx: BTreeMap::new(), window: HashMap::new(), cold: BTreeMap::new(), streams: vec![], lane_u: vec![], lane_c: vec![], pend: vec![], done: HashSet::new(), covers: vec![], directory: vec![], dirh: Z, cum: vec![0], roots: BTreeMap::new(), covered: HashMap::new(), skipped: HashSet::new(),
            dir: Tree::new(D_DIR, 0, p.ddir, vec![]), epo: Tree::new(D_FOREST, p.dblk, p.depo, vec![]), glo: Tree::new(D_FOREST, p.dblk + p.depo, p.dglo, vec![]), pool: fixture.iter().filter(|n| n.0.a == 0).map(|n| n.0.v as i64).sum(), xutxo: HashMap::new(), ar: Archive::default() };
        c.close(Z, fixture.iter().map(|(n, h)| Out { x: n.cm(), pos: Pos { hdr: *h, ..Default::default() }, w0: Z, slot: 1, memo: Default::default() }).collect(), vec![]); c }
    pub fn tip(&self) -> u64 { self.hash.len() as u64 - 1 }
    pub fn f0(&self, h: u64) -> u64 { if h >= self.p.ds { self.front[(h - self.p.ds) as usize] } else { 0 } }
    pub fn anchor(&self) -> Ctx { self.ctx[&(self.tip().saturating_sub(1) / self.p.grid * self.p.grid)] }
    fn offers(&self, e: u64, x: &Entry) -> Vec<(u64, Dg)> { let j = self.p.era(e); let mut v = vec![(j, x.id)]; if self.p.bridged(e) { v.push((j + 1, x.bridge)); } v }
    /// Transaction checks for the next block; returns the fee (negative of the claim for a coinbase) and the statement digests.
    pub fn check_tx(&self, v: &dyn Verifier, x: &Tx, coinbase: bool) -> Result<(i128, Vec<Dg>), &'static str> { let (p, t) = (&self.p, self.tip() + 1); let sig = x.sighash(p);
        must!("tx.expiry", t <= x.expiry as u64); must!("tx.expiry.lead", x.expiry as u64 / p.e <= t / p.e + 1); must!("tx.expiry.grid", x.parts.is_empty() || (x.expiry as u64 + 1) % p.e == 0);
        must!("tx.mint.coinbase", coinbase || x.mints.is_empty()); must!("tx.coinbase.empty", !coinbase || x.parts.is_empty() && x.xin.is_empty());
        must!("tx.coinbase.height", !coinbase || x.expiry as u64 == t); must!("tx.nonempty", coinbase || x.parts.len() + x.xin.len() > 0); must!("tx.outputs", coinbase || x.parts.len() + x.xout.len() > 0); must!("tx.limits", x.parts.len() <= 1 << 10); must!("tx.bus.limit", x.parts.iter().filter(|q| q.open).map(|q| q.entries.len() + q.outs.len() + 1).sum::<usize>() <= 1 << 13 && (x.parts.iter().all(|q| !q.open) || x.parts.iter().all(|q| q.link.is_none())));
        must!("tx.coinbase.outs", !coinbase || x.xout.len() <= 16); must!("tx.mint.count", x.mints.len() <= 16 && x.mints.iter().all(|m| m.2 > 0)); must!("tx.amounts", x.mints.iter().all(|m| m.2 < VMAX) && x.xout.iter().all(|m| m.1 < VMAX)); let (mut fee, mut z, mut ds) = (0i128, F::ONE, vec![]);
        for (i, (o, a, _)) in x.xin.iter().enumerate() { let u = self.xutxo.get(o); must!("x.input", u.is_some_and(|u| u.1 == *a)); must!("x.script", u.map_or(true, |u| x.xprev.get(i) == Some(&u.0))); must!("x.auth", x.xauth.get(i) == Some(&xsign(&u.map_or(Z, |u| u.0), &sig, i))); fee += *a as i128; }
        for a in x.xout.iter().map(|o| o.1).chain(x.mints.iter().map(|m| m.2)) { fee -= a as i64 as i128; }
        for (i, q) in x.parts.iter().enumerate() { let h = q.anchor as u64; must!("part.shape", v.shape(q.entries.len(), q.outs.len())); must!("part.class", p.bus || !q.open); must!("part.level", q.level as usize <= LADDER); must!("part.pub", q.public.unsigned_abs() < VMAX);
            must!("part.anchor.age", h + p.g >= t); must!("part.anchor.past", h + 1 < t); must!("part.anchor.grid", h % p.grid == 0); let Some(c) = self.ctx.get(&h) else { return Err("part.anchor.known") };
            let nx = x.parts.get(i + 1); must!("part.link.last", q.link.is_none() || nx.is_some()); must!("part.port.last", q.port.is_none() || nx.is_some()); must!("part.port.anchor", q.port.is_none() || nx.map_or(true, |r| r.anchor == q.anchor));
            if q.open { z = z * F(q.z); } fee += q.public as i128 + q.fee() as i128; ds.push(stmt_hash(&x.stmt_words(p, c, &sig, i))); }
        must!("tx.fee.max", fee <= 2_100_000_000_000_000); must!("tx.bus", z == F::ONE); must!("tx.fee", coinbase || fee >= x.floor(p) as i128); must!("tx.fee.ladder", coinbase || fee >= x.parts.iter().map(|q| q.fee() as i128).sum()); Ok((fee, ds)) }
    /// relay check: against the window and inside the transaction
    pub fn conflicts(&self, x: &Tx) -> bool { let mut own = HashSet::new(); x.xin.iter().any(|i| !own.insert((!0, i.0))) || x.parts.iter().any(|q| q.entries.iter().any(|s| self.offers(q.anchor as u64 / self.p.e, s).iter().any(|k| self.window.contains_key(k) || !own.insert(*k)))) }
    pub fn apply(&mut self, v: &dyn Verifier, b: &Block) -> Result<(), &'static str> { let (p, t) = (self.p.clone(), self.tip() + 1);
        must!("block.bodies", b.txs.iter().map(|x| x.len()).sum::<usize>() <= p.caps[1]); must!("block.stamps", b.evidence.len() <= p.caps[2]);
        let txs: Vec<Tx> = b.txs.iter().map(|x| Tx::decode(&p, x)).collect::<Option<_>>().ok_or("tx.decode")?; let (mut ds, mut fees, mut pool) = (vec![], p.subsidy as i128, self.pool as i128);
        let (mut slots, mut mints, mut wraps, mut load) = (0, vec![], 0, 0u64); let (mut add, mut outs, mut xsp, mut new) = (HashMap::new(), vec![], HashSet::new(), vec![]);
        for (n, x) in txs.iter().enumerate() { let (f, d) = self.check_tx(v, x, n == 0)?; fees += if n == 0 { f } else { f - x.burn(&p) as i128 }; slots += x.parts.iter().map(|q| q.entries.len()).sum::<usize>(); ds.extend(d); let pos = Pos { epoch: t / p.e, height: t as u32, eexp: x.expiry as u64 / p.e, ..Default::default() };
            for i in &x.xin { must!("x.once", xsp.insert(i.0)); }
            for q in &x.parts { let e = q.anchor as u64 / p.e; let (w0, memo) = (q.w0(), Arc::new(q.memo.clone()));
                for s in &q.entries { for k in self.offers(e, s) { must!("window.chain", !self.window.contains_key(&k)); must!("window.block", add.insert(k, e).is_none()); } }
                for (slot, (c, hdr)) in q.outs.iter().enumerate() { outs.push(Out { x: *c, pos: Pos { amt: if slot == 0 { q.fee() } else { 0 }, hdr: *hdr, ..pos }, w0, slot, memo: memo.clone() }); }
                pool -= q.public as i128 + q.fee() as i128; }
            for (c, hdr, a) in &x.mints { mints.push(Out { x: *c, pos: Pos { mode: 1, amt: *a, hdr: *hdr, eexp: pos.epoch, ..pos }, w0: Z, slot: usize::MAX, memo: Default::default() }); pool += *a as i128; } must!("block.pool", pool >= 0); }
        outs.extend(mints); must!("block.slots", slots <= p.caps[0] && slots as u128 * (p.q * p.e + p.g) as u128 <= p.tile_cap()); must!("block.claim", fees >= 0); must!("block.claim.exact", !p.exact || fees <= 0); must!("block.leaves", outs.len() as u64 <= 3u64.pow(p.dblk as u32));
        must!("block.evidence.bytes", b.evidence.iter().map(|e| e.1.len()).sum::<usize>() <= 4_000_000 + 40 * ds.len()); let mut seen = vec![false; ds.len()];
        let (mut roots, mut dur, mut evid, mut size) = (vec![], vec![], vec![], 0); let idx = |ix: &[u32]| bytes(&[ix.len() as u64].into_iter().chain(ix.iter().map(|i| *i as u64)).collect::<Vec<_>>());
        for (ix, s) in &b.evidence { must!("stamp.width", ix.len() <= ds.len()); let a: Vec<Dg> = ix.iter().map(|i| ds.get(*i as usize).copied()).collect::<Option<_>>().ok_or("stamp.index")?; must!("stamp.empty", ix.iter().any(|i| !seen[*i as usize])); match v.level(s) { l @ 0..=6 => load += 8u64.pow(l), 10 => wraps += 1, _ => return Err("stamp.level") } must!("stamp.load", wraps <= 1 && load <= 8u64.pow(6)); must!("block.stamp", b.pruned || v.stamp(s, &a));
            let (r, n) = v.map(s, &a).ok_or("stamp.map")?; roots.push(r); dur.push(b2("pq-stamp", &[idx(ix), s[..n].to_vec()].concat())); evid.push(if b.pruned { if s.len() != n + 32 { return Err("stamp.pruned"); } words(&s[n..]).try_into().unwrap() } else { v.digest(&s[n..]) }); size += n + 4 * ix.len(); for i in ix { seen[*i as usize] = true; } }
        must!("stamp.mergeable", v.mergeable(&b.evidence.iter().map(|e| &e.1[..]).filter(|s| v.level(s) != 10).collect::<Vec<_>>()));
        must!("block.covered", seen.iter().all(|x| *x));
        must!("block.map.bytes", size <= 2048 + 40 * ds.len()); must!("cover.bytes", b.cover.as_ref().map_or(0, |c| 4 * c.1.len() + c.2.len()) <= 81920); must!("cert.count", b.certs.len() <= 8); must!("cert.bytes", b.certs.iter().all(|c| c.proof.len() <= 81920));
        if let Some((g, ix, s)) = &b.cover { let end = g.saturating_add(1).saturating_mul(p.range); must!("cover.ended", end <= t); must!("cover.late", t < end.saturating_add(p.cover_life)); must!("cover.once", !self.covered.contains_key(g));
            let r = self.roots.get(g).ok_or("cover.range")?; let a: Vec<Dg> = ix.iter().map(|i| r.get(*i as usize).copied()).collect::<Option<_>>().ok_or("cover.index")?; let set: HashSet<_> = ix.iter().collect();
            must!("cover.all", set.len() == r.len()); must!("cover.proof", v.cover(s, &a)); must!("cover.cuts", v.cuts(s) <= 64); dur.extend([[*g, 1, 0, 0], b2("pq-cover", &[idx(ix), s.clone()].concat())]); }
        for c in &b.certs { if c.id == 0 || c.id >= U || c.id as usize > self.streams.len() { return Err("cert.node"); } let n = p.node(c.id); must!("cert.closed", t >= p.closed(n.b - 1) + p.fin); must!("cert.first", n.b - n.a > p.snat && !self.done.contains(&c.id) && b.certs.iter().filter(|d| d.id == c.id).count() == 1);
            must!("cert.useful", !self.under(&n)); must!("cert.nested", !b.certs.iter().any(|d| d.id > c.id && d.id < U && p.node(d.id).a <= n.a)); must!("cert.proof", v.cert(&p, &n, &c.root, &self.ends(&n), &self.hash[p.closed(n.b - 1) as usize - 1], &c.proof)); new.push(Rec::of(&p, &n, n.a, n.b, c.root)); }
        self.done.extend(b.certs.iter().map(|c| c.id)); self.window.extend(add); self.pool = pool as i64; let mut ids = vec![];
        for x in &txs { let id = x.wtxid(&p); for i in &x.xin { self.xutxo.remove(&i.0); } for (i, o) in x.xout.iter().enumerate() { self.xutxo.insert(outpoint(&id[0], i), (o.0, o.1)); } ids.extend(id);
            for q in &x.parts { self.cold.entry(q.anchor as u64 / p.e).or_default().extend(&q.entries); } }
        for c in &b.certs { dur.extend([[c.id, 0, 0, 0], c.root, b2("pq-cert", &c.proof)]); } dur.push([b.evidence.len() as u64, b.certs.len() as u64, 0, 0]);
        if !roots.is_empty() { self.roots.entry(t / p.range).or_default().extend(roots); if b.pruned { self.skipped.insert(t / p.range); } } self.covered.extend(b.cover.iter().map(|c| (c.0, t))); self.roots.retain(|g, _| t < (g + 1) * p.range + p.cover_life);
        let h = |n, v: &[Dg]| b2(n, &bytes(&v.concat())); self.close(h("pq-body", &[h("pq-txs", &ids), h("pq-evids", &evid), h("pq-durable", &dur), [b.nonce, 0, 0, 0]]), outs, new); Ok(()) }
    /// The block with its proofs replaced by digests.
    pub fn prune(v: &dyn Verifier, b: &Block) -> Option<Block> { let mut b = b.clone(); for (ix, s) in &mut b.evidence { let n = v.map(s, &vec![Z; ix.len()])?.1; let d = v.digest(&s[n..]); s.truncate(n); s.extend(bytes(&d)); } b.pruned = true; Some(b) }
    /// A node that skipped evidence accepts the chain only if every skipped range has a cover an epoch deep.
    pub fn settled(&self) -> bool { self.skipped.iter().all(|g| need("skip.covered", self.covered.contains_key(g)) && need("skip.deep", self.covered.get(g).map_or(true, |h| h + self.p.e <= self.tip()))) }
    fn under(&self, n: &Node) -> bool { self.lane_c.iter().any(|q| q.a <= n.a && n.b <= q.b) }
    /// prefix length of a tile, from the committed directory
    pub fn bits(&self, r: &Rec) -> u32 { (self.directory.iter().find(|d| d.0 == *r).map_or(0, |d| d.1) / 64).max(1).ilog2().min(r.max_bits()) }
    pub fn ends(&self, n: &Node) -> [(Dg, u64); 2] { let w = if self.p.is_era(n) { SLOTS } else { n.slot }; [n.a, n.b].map(|e| if e == 0 { (no_keys().0[w], 0) } else { let s = &self.streams[e as usize - 1]; (s.0[w], s.1) }) }
    fn native(&mut self, n: &Node, a: u64) -> Rec { assert!(self.p.is_era(n) || (a..n.b).all(|x| self.p.label_tweaks(x)[n.slot] == nid(n)), "slot rule"); let k = self.cold.range(a..n.b).flat_map(|e| e.1.iter().map(|x| ext(&self.p, x, n))).collect(); let t = Tile::build(&self.p, n, a, n.b, k); let r = t.rec; self.ar.tiles.insert(r, Arc::new(t)); r }
    fn cover(&mut self, w: &[Rec]) { let mut c = w.to_vec(); c.resize(self.p.k, NULL); self.dir.set(self.covers.len(), cover_leaf(&c)); self.covers.push(c); }
    fn list(&mut self, r: Rec) { if !self.directory.iter().any(|d| d.0 == r) { let n = self.cum.get(r.b as usize).map_or(0, |x| x - self.cum[r.a as usize]); self.dirh = b2("pq-dir", &bytes(&[&self.dirh[..], &r.words(), &[n]].concat())); self.directory.push((r, n)); } }
    fn close(&mut self, body: Dg, mut outs: Vec<Out>, new: Vec<Rec>) { let p = self.p.clone(); let t = self.hash.len() as u64;
        let c = self.ctx.get(&t.wrapping_sub(1)).copied().unwrap_or(Ctx { forest: self.glo.root(), dir: self.dir.root(), f: 0, h: 0 }); let bh = b2("pq-block", &bytes(&[*self.hash.last().unwrap_or(&Z), body, c.forest, c.dir, self.dirh, [c.f, t, 0, 0]].concat())); self.hash.push(bh);
        for (i, o) in outs.iter_mut().enumerate() { o.pos.index = i as u32; o.pos.bh = bh; }
        let bt = Tree::new(D_FOREST, 0, p.dblk, outs.iter().map(|o| lam(&o.x, &o.pos)).collect());
        if t > 0 && t % p.e == 0 { let old = std::mem::replace(&mut self.epo, Tree::new(D_FOREST, p.dblk, p.depo, vec![])); self.ar.epo.push(Arc::new(old)); }
        self.epo.set((t % p.e) as usize, bt.root()); self.glo.set((t / p.e) as usize, self.epo.root()); self.ar.blk.push(Arc::new(bt)); self.ar.outs.push(Arc::new(outs));
        let y = self.streams.len() as u64; if t + 1 == p.closed(y) { let v = self.cold.get(&y).cloned().unwrap_or_default(); self.streams.push(stream(self.streams.last().unwrap_or(&no_keys()), &v)); self.cum.push(self.cum[y as usize] + v.len() as u64); self.ar.filed.insert(y, Arc::new(v)); }
        let y = self.lane_u.len() as u64; let mut changed = !new.is_empty(); self.pend.extend(new);
        if t == p.closed(y) + p.lag { let r = self.native(&p.unit(y), y); self.lane_u.push(r); let n = p.node(y + 1); if n.b - n.a <= p.snat { let r = self.native(&n, n.a); self.pend.push(r); } changed = true; }
        let u = self.lane_u.len() as u64; let end = |c: &Chain| c.lane_c.last().map_or(0, |r| r.b);
        if changed { let old = self.lane_c.clone(); self.pend.sort_by_key(|r| r.b); loop { let (f, l) = (end(self), &self.lane_c); self.pend.retain(|r| !l.iter().any(|q| q.a <= r.a && r.b <= q.b));
                let edge = |x: u64| x == 0 || l.iter().any(|q| q.b == x); let canon = l.iter().all(|q| p.node(q.b).a == q.a);
                if let Some(r) = self.pend.iter().find(|r| r.b <= u && edge(r.a) && (edge(r.b) || r.b > f && (r.b - r.a > 1 || canon))).copied() { self.lane_c.retain(|q| q.b <= r.a || q.a >= r.b); let i = self.lane_c.partition_point(|q| q.b <= r.a); self.lane_c.insert(i, r); continue; }
                if u <= f + p.x { break; } let n = p.active(f).into_iter().filter(|n| n.b <= u).max_by_key(|n| (n.b, n.a)).unwrap(); let r = self.native(&n, f); self.lane_c.push(r); }
            let l = self.lane_c.clone(); for w in l.windows(p.k.min(l.len()).max(1)) { if w.iter().any(|r| !old.contains(r)) { self.cover(w); } } for r in l { if !old.contains(&r) { self.list(r); } }
            if u > y { let w = self.lane_u[self.lane_u.len().saturating_sub(p.k)..].to_vec(); self.cover(&w); self.list(w[w.len() - 1]); } }
        self.front.push(end(self)); let f = self.f0(t).max((p.era(t / p.e) * p.q).saturating_sub(p.b));
        let c = Ctx { forest: self.glo.root(), dir: self.dir.root(), f, h: t }; self.ctx.insert(t, c); self.ctx = self.ctx.split_off(&(t + 1).saturating_sub(p.g.max(p.grid + 1)));
        if t % p.grid == 0 { self.ar.view.insert(t, Arc::new([self.epo.clone(), self.glo.clone(), self.dir.clone()])); let k = *self.ctx.keys().next().unwrap(); self.ar.view = self.ar.view.split_off(&k); }
        let low = self.f0((t + 1).saturating_sub(p.g).min(t)); self.window.retain(|_, e| *e >= low);
        let keep = p.active(u).iter().filter(|n| n.b - n.a <= p.snat).map(|n| n.a).min().unwrap().min(end(self)); self.cold = self.cold.split_off(&keep); }
    /// entries a validator holds outside the window index
    pub fn cold_len(&self) -> usize { self.cold.values().map(|v| v.len()).sum() }
    // ---- untrusted services, answering for the tip ----
    pub fn incl(&self, at: u64, height: u32, index: u32) -> Path { let (h, e, v) = (height as usize, self.p.e as usize, &self.ar.view[&at]); let et = if h / e == at as usize / e { &v[0] } else { &self.ar.epo[h / e] }; [self.ar.blk[h].path(index as usize), et.path(h % e), v[1].path(h / e)].concat() }
    pub fn find(&self, x: &Dg) -> Vec<Pos> { self.ar.outs.iter().flat_map(|b| b.iter().filter(|o| o.x == *x).map(|o| o.pos)).collect() }
    /// a builder's tile for a large node, from the archive
    pub fn build(&mut self, id: u64) -> Arc<Tile> { let n = self.p.node(id); let k = self.ar.filed.range(n.a..n.b).flat_map(|e| e.1.iter().map(|x| ext(&self.p, x, &n))).collect(); let t = Arc::new(Tile::build(&self.p, &n, n.a, n.b, k)); self.ar.tiles.insert(t.rec, t.clone()); t }
    pub fn due(&self) -> Vec<u64> { let v: Vec<u64> = (1..=self.streams.len() as u64).filter(|b| { let n = self.p.node(*b); n.b - n.a > self.p.snat && !self.done.contains(b) && !self.under(&n) && self.tip() + 1 >= self.p.closed(b - 1) + self.p.fin }).collect();
        v.iter().copied().filter(|b| !v.iter().any(|d| d > b && self.p.node(*d).a <= self.p.node(*b).a)).take(8).collect() }
}
