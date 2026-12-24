//! Circuit builder. The same gadget code runs natively (checking), as witness generation, or as setup (recording matrices).
use crate::block::*; use crate::field::*; use crate::hash::*; use crate::region::Region; use std::sync::Arc;
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level { pub k: usize, pub d: usize, pub t: usize, pub g: u32 }
#[derive(Clone, Debug, PartialEq)]
pub struct Shape { pub nb: usize, pub rows: usize, pub lanes: usize, pub zk: bool, pub ns: usize, pub bin: usize, pub nfin: usize, pub dom: u64, pub lv: Vec<Level> }
impl Shape {
    /// nb,rows,lanes,zk,ns,bin,nfin,(k,d,t,grind)* and an optional @dom; ns counts the coset words of a hiding leaf (8 or 7), ns = 0 (salts) hides in the ROM only
    pub fn parse(s: &str) -> Shape { let (s, dom) = s.split_once('@').map_or((s, 0), |x| (x.0, x.1.parse().unwrap())); let a: Vec<usize> = s.split(',').map(|x| x.parse().unwrap()).collect();
        Shape { nb: a[0], rows: a[1], lanes: a[2], zk: a[3] == 1, ns: a[4], bin: a[5], nfin: a[6], dom, lv: a[7..].chunks(4).map(|c| Level { k: c[0], d: c[1], t: c[2], g: c[3] as u32 }).collect() } }
    pub fn k0(&self) -> usize { self.lv[0].k }
    pub fn lo(&self) -> usize { 8 - self.k0() }
    pub fn words(&self) -> usize { self.rows << self.lo() }
    pub fn stride(&self) -> usize { (self.words() + 7) & !7 }
    pub fn zb(&self) -> usize { if self.zk { 256 >> self.lo() } else { 0 } }
    /// log length of the message of the level-l code
    pub fn m(&self, l: usize) -> usize { self.nb + 8 - self.lv[..=l].iter().map(|x| x.k).sum::<usize>() }
    /// dimension of the level-l code, and the number of usable blocks
    pub fn dim(&self, l: usize) -> usize { self.nfin << (self.m(l) - self.m(self.lv.len() - 1)) }
    pub fn cap(&self) -> usize { self.dim(0) >> self.lo() }
    /// Least round-by-round security level over the folding, ring-switch, out-of-domain and query rounds (Johnson radius).
    pub fn bits(&self) -> f64 { self.lv.iter().enumerate().map(|(l, v)| { let (n, d) = ((v.t << v.d) as f64, self.dim(l) as f64 - 1.); let rho = d / n;
        (2..=10).map(|e| { let m = (1 << e) as f64; let a = (rho.sqrt() * (1. + 0.5 / m) * n).ceil();
            (v.g as f64 - v.t as f64 * ((a - 1.) / n).log2()).min(192. - (8. / 3. * n * (m + 0.5).powi(3) / rho + n * (a - d) / (a * a - n * d) * if l == 0 { 2f64.powi(31) } else { n * (a - d) / (a * a - n * d) * (1u64 << self.m(l - 1)) as f64 }).log2()) }).fold(0., f64::max) }).fold(1e9, f64::min) }
    /// shape id carried in every tweak of the proof (dom if set, e.g. one per recursion level, else a hash); distinct shapes must have distinct ids
    pub fn sid(&self) -> u64 { if self.dom > 0 { return shape_tweak(self.dom); } let mut s = [0; 4]; for c in self.encode().chunks(8) { s = h(tweak(T_SETUP, 13, 0, 0), &s, &std::array::from_fn(|i| *c.get(i).unwrap_or(&0))); } shape_tweak(s[0] & if TOWER { 15 } else { 255 }) }
    /// Side conditions of the theorems (security level aside: see bits).
    pub fn check(&self) { let k0 = self.k0(); if k0 == 8 { return assert!(!self.zk && self.lv[0].t == 0 && self.rows <= 256); } // layout only: such shapes are not proved by this prover
        let last = self.lv.len() - 1;
        assert!((3..=6).contains(&k0) && self.nb >= 6.max(k0 + 1) && self.nb <= 16 && (1..=2).contains(&self.lanes) && self.bin <= 2 && last < if TOWER { 8 } else { 13 } && self.dom < if TOWER { 1 << 13 } else { 256 });
        assert!(self.lv.iter().map(|v| v.k).sum::<usize>() <= self.nb + 8 && (!self.zk || 114 + 2 * (self.nb + self.lanes + k0) <= 159));
        assert!(self.rows <= 1 << k0 && self.words() >= J_AUX && self.nfin >= 1 && self.nfin <= 1 << self.m(last) && self.cap() > self.zb() && self.dim(0) % (1 << self.lo()) == 0);
        for (l, v) in self.lv.iter().enumerate() { assert!((4..=24).contains(&v.d) && (2..=1024).contains(&v.t) && (1..=6).contains(&v.k) && v.g <= 28 && v.t << v.d <= 1 << 30 && v.t << v.d >= self.dim(l) + 2); }
        if self.zk { assert!(self.lv.iter().all(|v| v.g <= 24) && self.rows >= 16 && self.lv[0].t <= 64 && [0, 7, 8].contains(&self.ns) && (self.ns > 0 || self.bin < 2)); } else { assert!(self.ns == 0); } }
    pub fn ng(&self) -> usize { self.nb + 2 }
    pub fn one(&self) -> u32 { (self.zb() * 256 + J_M) as u32 }
    pub fn encode(&self) -> Vec<u64> { let mut v = vec![self.nb as u64, self.rows as u64, self.lanes as u64, self.zk as u64, self.ns as u64, self.bin as u64, self.nfin as u64 | self.dom << 32, self.lv.len() as u64];
        for l in &self.lv { v.extend([l.k as u64, l.d as u64, l.t as u64, l.g as u64]); } v }
}
#[derive(Clone, Copy, PartialEq)] pub enum Mode { Native, Witness, Setup }
type Lc = Vec<(u32, F)>;
/// F-valued linear combination of committed words.
#[derive(Clone, Default)] pub struct Fv { pub v: F, lc: Lc }
/// K-valued linear combination (all coefficients in K).
#[derive(Clone, Default)] pub struct Kv(Fv);
pub type Dv = [Kv; 4];
impl Fv {
    pub fn lc(&self) -> &[(u32, F)] { &self.lc }
    pub fn add(&self, o: &Fv) -> Fv { let mut r = self.clone(); r.acc(o); r }
    pub fn acc(&mut self, o: &Fv) { self.v += o.v; self.lc.extend_from_slice(&o.lc); }
    pub fn scale(&self, c: F) -> Fv { Fv { v: self.v * c, lc: self.lc.iter().map(|&(i, a)| (i, a * c)).collect() } }
    pub fn scalek(&self, c: u64) -> Fv { Fv { v: self.v.mulk(c), lc: self.lc.iter().map(|&(i, a)| (i, a.mulk(c))).collect() } }
    pub fn pack(w: &[Kv]) -> Fv { let mut r = w[0].0.clone(); r.v = F([w[0].v(), w[1].v(), w[2].v()]);
        r.lc.extend(w[1].0.lc.iter().map(|&(i, a)| (i, F([0, a.0[0], 0])))); r.lc.extend(w[2].0.lc.iter().map(|&(i, a)| (i, F([0, 0, a.0[0]])))); r }
}
impl Kv {
    pub fn v(&self) -> u64 { self.0.v.0[0] }
    pub fn f(&self) -> &Fv { &self.0 }
    pub fn xor(&self, o: &Kv) -> Kv { Kv(self.0.add(&o.0)) }
    pub fn raw_acc(&mut self, o: &Kv) { self.0.acc(&o.0); }
    pub fn scale(&self, c: u64) -> Kv { Kv(self.0.scalek(c)) }
    /// self += c * bit, for a value known to be 0 or 1
    pub fn acc_bit(&mut self, b: &Kv, c: u64) { self.0.v.0[0] ^= c & 0u64.wrapping_sub(b.v() & 1); self.0.lc.extend(b.0.lc.iter().map(|&(i, a)| (i, a.mulk(c)))); }
}
pub enum In<'a> { New(u64), Wire(&'a Kv), Zero }
#[derive(Default, Clone, PartialEq)] pub struct Csr { pub ptr: Vec<u32>, pub ent: Vec<(u32, F)> }
impl Csr { fn push(&mut self, lc: &Lc) { assert!(lc.iter().all(|e| e.0 != !0), "region word is not io"); let mut v = lc.clone(); v.sort_by_key(|e| e.0); let s = self.ent.len();
        for e in v { if self.ent.len() > s && self.ent.last().unwrap().0 == e.0 { self.ent.last_mut().unwrap().1 += e.1; } else { self.ent.push(e); } }
        let mut k = s; for i in s..self.ent.len() { if !self.ent[i].1.is_zero() { self.ent[k] = self.ent[i]; k += 1; } } self.ent.truncate(k);
        self.ptr.push(k as u32); }
    pub fn row(&self, n: usize) -> &[(u32, F)] { &self.ent[if n == 0 { 0 } else { self.ptr[n - 1] as usize }..self.ptr[n] as usize] } }
/// Glue matrices by slot: 4l + (a, b, c, L) for plain lane l; S_DC, S_DA + i, S_DB + i for the dot lane (sum_i a_i b_i = c).
/// Row r of rep stands for the 2^kb rows r*2^kb + copy; its columns in blocks >= tb are shifted by copy. Rows of top follow from base.
pub const NS: usize = 32; pub const S_PORT: usize = 9; pub const S_DC: usize = 8; pub const S_DA: usize = 16; pub const S_DB: usize = 24;
#[derive(Clone)] pub struct Circuit { pub sh: Shape, pub kb: usize, pub tb: usize, pub rep: Vec<Csr>, pub top: Vec<Csr>, pub vk: Dg, /** digest of shape and program; registries overwrite vk only */ pub own: Dg, pub id: u64, pub reg: Option<Arc<Region>>, /** members, if the circuit is a family */ pub alt: Vec<Circuit>,
    /** pieces of the members; bit c of mask[i] says that member c contains piece i */ pub part: Vec<Circuit>, pub mask: Vec<u8>, pub gate: Option<Arc<Gate>> }
/// A public polynomial, affine in each coordinate.
pub trait Multilinear: Send + Sync { fn vars(&self) -> usize; fn digest(&self) -> Dg; fn eval(&self, x: &[F]) -> F;
    /// For j = 0, 1, ..: hands next the slope in coordinate j at (the challenges so far, r[j + 1..]), and takes challenge j from it.
    fn slopes(&self, r: &[F], next: &mut dyn FnMut(F) -> F); }
/// The gate y = poly(r): positions of the three words of each coordinate r_j, each pad p_j, the value y and the sum u of the r_j p_j.
pub struct Gate { pub r: Vec<[u32; 3]>, pub p: Vec<[u32; 3]>, pub y: [u32; 3], pub u: [u32; 3], pub poly: Arc<dyn Multilinear> }
/// How far allocation has come: hash blocks, free words, adders, and rows of products, dot gates and linear constraints.
#[derive(Clone, Copy, Default, Debug, PartialEq)] pub struct Mark { pub next: usize, pub aux: (usize, usize), pub aux2: (usize, usize), pub alu: usize, pub mul: usize, pub dot: usize, pub lin: usize }
/// Family slots (no region, no port): S_SEL + 2j pad j, S_SEL + 2j + 1 selector bit j, S_Q the sum of their products.
pub const S_SEL: usize = 9; pub const S_Q: usize = 15;
thread_local!(/** test switch: deletes the booleanity rows of selectors */ pub static NOBOOL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
impl Circuit { pub fn empty(sh: &Shape) -> Circuit { Circuit { sh: sh.clone(), kb: 0, tb: 0, rep: vec![Csr::default(); NS], top: vec![Csr::default(); NS], vk: [0; 4], own: [0; 4], id: 0, reg: None, alt: vec![], part: vec![], mask: vec![], gate: None } }
    pub fn kappa(&self) -> usize { self.alt.len().max(1).trailing_zeros() as usize }
    /// One public circuit standing for 2^k circuits of one shape; checks that selectors are bits, that no member reads a pad and that the common rows agree.
    pub fn family(alt: Vec<Circuit>) -> Circuit { let k = alt.len().trailing_zeros() as usize; assert!(alt.len() == 1 << k && (1..=3).contains(&k)); let a = &alt[0]; let ln = a.sh.lanes;
        let pq: Vec<u32> = (0..k).map(|j| S_SEL + 2 * j).chain([S_Q]).flat_map(|s| a.top[s].ent.iter().map(|e| e.0)).collect(); assert_eq!(pq.len(), 3 * k + 3); assert!(pq.iter().all(|p| *p as usize & 255 >= J_AUX)); let mut vk = [k as u64, 0, 0, 0];
        for (i, c) in alt.iter().enumerate() { assert!(c.sh == a.sh && c.kb == 0 && c.reg.is_none() && c.id == a.id && c.alt.is_empty() && (S_SEL..=S_Q).all(|s| c.top[s] == a.top[s]));
            for j in 0..k { for m in 0..3 { assert!(NOBOOL.get() || c.top[4 * (j % ln) + m].row(j / ln) == a.top[S_SEL + 2 * j + 1].row(0)); } }
            for s in 0..NS { if s < S_SEL || s > S_Q { assert!(c.top[s].ent.iter().all(|e| !pq.contains(&e.0))); } } vk = h3(tweak(T_SETUP, 12, 0, i as u64), &vk, &c.vk, &[0; 4]); }
        let e = Circuit { vk, own: vk, id: a.id, ..Circuit::empty(&a.sh) }; Circuit { alt, ..e } }
    /// The circuits that the verifier reads for a family, and the members that contain piece i.
    pub fn pieces(&self) -> &[Circuit] { if self.part.is_empty() { &self.alt } else { &self.part } }
    pub fn members_of(&self, i: usize) -> u8 { if self.part.is_empty() { 1 << i } else { self.mask[i] } }
    /// Describes the members by pieces. Checks that piece 0 is in all members and alone holds the family slots, and that each member is the sum of its pieces.
    pub fn with_pieces(mut self, part: Vec<Circuit>, mask: Vec<u8>) -> Circuit { let n = self.alt.len(); assert!(n > 1 && part.len() == mask.len() && mask[0] as usize == (1 << n) - 1);
        assert!(part.iter().all(|p| p.sh == self.sh && p.kb == 0 && p.reg.is_none()) && part[1..].iter().all(|p| (S_SEL..=S_Q).all(|s| p.top[s].ent.is_empty())));
        for (c, m) in self.alt.iter().enumerate() { for s in 0..NS { let own: Vec<&Csr> = (0..part.len()).filter(|i| mask[*i] >> c & 1 == 1).map(|i| &part[i].top[s]).collect();
            let rows = own.iter().map(|p| p.ptr.len()).max().unwrap().max(m.top[s].ptr.len()); let row = |p: &Csr, r: usize| if r < p.ptr.len() { p.row(r).to_vec() } else { vec![] };
            for r in 0..rows { let mut sum = Csr::default(); sum.push(&own.iter().flat_map(|p| row(p, r)).collect()); assert!(sum.ent == row(&m.top[s], r), "member is not the sum of its pieces"); } } }
        (self.part, self.mask) = (part, mask); self }
    /// Adds a gate to a family. Checks that its words are distinct free words and that no member reads a pad or the sum; the key covers the polynomial and the positions.
    pub fn with_gate(mut self, g: Gate) -> Circuit { let k = g.poly.vars(); assert!(self.alt.len() > 1 && g.r.len() == k && g.p.len() == k);
        let all: Vec<u32> = g.r.iter().chain(&g.p).chain([&g.y, &g.u]).flatten().cloned().collect(); let mut s = all.clone(); s.extend((S_SEL..=S_Q).flat_map(|s| self.alt[0].top[s].ent.iter().map(|e| e.0))); let n = s.len(); s.sort(); s.dedup();
        assert!(s.len() == n && all.iter().all(|p| *p as usize & 255 >= J_AUX && (*p as usize & 255) < self.sh.words() && (self.sh.zb()..self.sh.cap()).contains(&(*p as usize >> 8))));
        let pads: std::collections::HashSet<u32> = g.p.iter().chain([&g.u]).flatten().cloned().collect(); assert!(self.alt.iter().all(|c| c.top.iter().all(|m| m.ent.iter().all(|e| !pads.contains(&e.0)))), "a member reads a pad of the gate");
        let mut vk = h3(tweak(T_SETUP, 11, 0, 0), &self.vk, &g.poly.digest(), &[k as u64, 0, 0, 0]);
        for (i, c) in all.chunks(8).enumerate() { vk = h(tweak(T_SETUP, 11, 1, i as u64), &vk, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0) as u64)); }
        (self.vk, self.own, self.gate) = (vk, vk, Some(Arc::new(g))); self }
    pub fn base(&self, s: usize) -> usize { self.rep[s].ptr.len() << self.kb } pub fn nnz(&self) -> usize { self.rep.iter().chain(&self.top).map(|m| m.ent.len()).sum() } }
/// ab[l] = rows of plain lane l; the last entry holds 8 pairs per dot row
pub struct Witness { pub w: Vec<u64>, pub ab: Vec<Vec<(F, F)>>, pub used: usize, pub x: [u64; 8], pub ok: bool, pub rab: Vec<(u64, u64)> }
#[derive(Default, Clone, Debug)] pub struct Count { pub hash: usize, pub mul: usize, pub dot: usize, pub lin: usize, pub aux: usize, pub alu: usize }
/// Allocation state of one region: slots lo..hi, block = slot * step + off.
#[derive(Default)] struct St { step: usize, off: usize, hi: usize, next: usize, aux: (usize, usize), aux2: (usize, usize), alu: usize, free: Vec<u32>, pend: Vec<Kv>, ab: Vec<Vec<(F, F)>>, m: Vec<Csr>, mul: usize, lin: usize }
impl St { fn new(lo: usize, hi: usize, step: usize, off: usize, ln: usize) -> St { St { step, off, hi, next: lo, aux: (lo, J_AUX), aux2: (hi, 2), alu: lo, ab: vec![vec![]; ln + 1], m: vec![Csr::default(); NS], ..Default::default() } } }
pub struct Cx { pub mode: Mode, sh: Shape, w: Vec<u64>, st: usize, s: St, par: Vec<St>, tb: usize, top: usize, set: u8, reg: Option<Arc<Region>>, rab: Vec<(u64, u64)>, pub id: u64, pub ok: bool, pub n: Count }
impl Cx {
    pub fn native() -> Cx { Cx::new(Mode::Native, &Shape { nb: 0, rows: 0, lanes: 1, zk: false, ns: 0, bin: 0, nfin: 0, dom: 0, lv: vec![Level { k: 5, d: 0, t: 0, g: 0 }] }) }
    pub fn new(mode: Mode, sh: &Shape) -> Cx { let st = sh.stride(); let zb = sh.zb();
        let mut c = Cx { mode, sh: sh.clone(), w: vec![], st, s: St::new(zb, sh.cap(), 1, 0, sh.lanes), par: vec![], tb: 0, top: zb + 1, set: 1, reg: None, rab: vec![], id: 0, ok: true, n: Count::default() }; c.s.next += 1;
        if mode != Mode::Native { sh.check(); c.w = vec![0; st << sh.nb]; c.w[zb * st + J_M] = 1; } c }
    /// Keep blocks below tb for ordinary use and split the rest among k (a power of two) copies that must run identical gadget code.
    pub fn parallel(&mut self, tb: usize, k: usize) { assert!(k.is_power_of_two() && self.par.is_empty() && self.reg.is_none()); self.tb = (tb + k - 1) / k * k; assert!(self.top <= self.tb && self.tb > self.sh.zb()); self.s.hi = self.tb; self.s.aux2.0 = self.tb;
        self.par = (0..k).map(|c| St::new(self.tb / k, self.sh.cap() / k, k, c, self.sh.lanes)).collect(); }
    /// Call first. w holds the region's input words; returns its wired words by index. Ordinary blocks start after the region.
    pub fn region(&mut self, r: &Arc<Region>, w: &[u64]) -> Vec<Kv> { assert!(r.rpos.len() == r.rows.len() && r.pos.len() == r.io.len() && w.len() == r.io.len() && r.x.as_ref().map_or(true, |x| x.placed == x.rows.len()) && (self.mode != Mode::Setup || r.digest() == r.dg), "region changed after place"); let (mut w, sh, end) = (w.to_vec(), &self.sh, r.base + r.nblk); let (ab, ok) = r.run(&mut w); self.ok &= ok && (self.mode != Mode::Native || r.x.as_ref().map_or(true, |x| x.ok(&w))); // in witness mode the prover checks the product rows
        if self.mode != Mode::Native { assert!(r.base == sh.zb() + 1 && end < sh.cap() && r.pos.iter().chain(&r.unused).all(|p| (*p as usize & 255) < sh.words()) && self.par.is_empty() && self.reg.is_none() && self.n.hash + self.n.aux + self.n.alu == 0);
            assert!(!sh.zk || 114 + 2 * (2 * sh.nb + sh.lanes + sh.k0()) + sh.lv[0].t <= 223); (self.s.next, self.s.aux, self.s.alu, self.s.free, self.top) = (end, (end, J_AUX), end, r.unused.clone(), end);
            self.rab = vec![(0, 0); RW * r.nblk]; for (x, q) in ab.iter().zip(&r.rpos) { self.rab[*q as usize] = *x; } for (x, q) in w.iter().zip(&r.pos) { self.w[(*q as usize >> 8) * self.st + (*q as usize & 255)] = *x; } self.reg = Some(r.clone()); }
        let o: Vec<Kv> = (0..w.len()).map(|i| if r.io[i] { self.var(r.pos[i] as usize >> 8, r.pos[i] as usize & 255, w[i]) } else { Kv(Fv { v: F::ZERO, lc: if self.mode == Mode::Setup { vec![(!0, F::ONE)] } else { vec![] } }) }).collect(); let f = self.ck(!0); self.eqk(&o[0], &f); o }
    pub fn copy<T>(&mut self, i: usize, f: impl FnOnce(&mut Cx) -> T) -> T { if self.par.is_empty() { return f(self); }
        std::mem::swap(&mut self.s, &mut self.par[i]); let r = f(self); std::mem::swap(&mut self.s, &mut self.par[i]); r }
    fn var(&mut self, slot: usize, j: usize, v: u64) -> Kv { let blk = slot * self.s.step + self.s.off; if self.mode != Mode::Native { self.w[blk * self.st + j] = v; self.top = self.top.max(blk + 1); if self.mode == Mode::Setup { ORDER.with_borrow_mut(|o| if let Some(o) = o { o.push((blk * 256 + j) as u32) }); } }
        Kv(Fv { v: F::k(v), lc: if self.mode == Mode::Setup { vec![((blk * 256 + j) as u32, F::ONE)] } else { vec![] } }) }
    /// The values of the two matrix claims, for a builder that computes them in its own way.
    pub fn block_value(&mut self, _alpha: [F; 2], _z: F, _xw: &[Fv], _rl: &[Fv]) -> Option<F> { None }
    pub fn glue_value(&mut self, _ci: &Circuit, _coef: &[Fv], _xg: &[Fv], _rw: &[Fv]) -> Option<F> { None }
    pub fn cf(&self, c: F) -> Fv { Fv { v: c, lc: if self.mode == Mode::Setup && !c.is_zero() { vec![(self.sh.one(), c)] } else { vec![] } } }
    pub fn ck(&self, c: u64) -> Kv { Kv(self.cf(F::k(c))) }
    pub fn cd(&self, d: &Dg) -> Dv { std::array::from_fn(|i| self.ck(d[i])) }
    pub fn not(&self, a: &Fv) -> Fv { a.add(&self.cf(F::ONE)) }
    /// Public word i in 1..8.
    pub fn public(&mut self, i: usize, v: &Kv) { assert!(i < 8 && self.set >> i & 1 == 0); self.set |= 1 << i; let p = self.var(self.sh.zb(), J_M + i, v.v()); self.eqk(&p, v); }
    /// A fresh unconstrained word.
    pub fn word(&mut self, v: u64) -> Kv { let k = self.alloc(v); self.fresh(k) }
    #[inline(always)] fn fresh(&self, k: Kv) -> Kv { if self.mode == Mode::Setup { FRESH.with_borrow_mut(|o| if let Some(o) = o { o.push(k.0.lc()[0].0) }); } k }
    #[inline(always)] fn alloc(&mut self, v: u64) -> Kv { self.n.aux += 1;
        if self.mode == Mode::Native { return self.ck(v); }
        let s = &mut self.s; if let Some(i) = s.free.pop() { return self.var(i as usize >> 8, i as usize & 255, v); }
        if s.aux.1 >= self.sh.words() { s.aux = (s.aux.0 + 1, J_AUX); }
        if s.aux.0 < s.hi && s.aux.1 < self.sh.words() { s.aux.1 += 1; let a = s.aux; return self.var(a.0, a.1 - 1, v); }
        if s.aux2.1 == 2 { assert!(s.aux2.0 > s.alu, "out of auxiliary words"); s.aux2 = (s.aux2.0 - 1, 0); }
        s.aux2.1 += 1; let a = s.aux2; self.var(a.0, J_X + a.1 - 1, v) }
    pub fn elem(&mut self, v: F) -> Fv { let w = [self.word(v.0[0]), self.word(v.0[1]), self.word(v.0[2])]; Fv::pack(&w) }
    pub fn digest(&mut self, d: &Dg) -> Dv { std::array::from_fn(|i| self.word(d[i])) }
    /// First call of every member of a family: k selector bits, k pads and their product sum (the prover fills pads and sum).
    pub fn selector(&mut self, b: &[u64]) -> Vec<Kv> { assert!(self.n.aux + self.n.mul + self.n.hash == 0); let mut o = vec![];
        for (j, v) in b.iter().enumerate() { let w = self.word(*v); let z = Fv::default(); if NOBOOL.get() { self.rec(&z, &z, &z) } else { self.enforce(&w.0, &w.0, &w.0) } let p = self.elem(F::ZERO);
            if self.mode == Mode::Setup { self.s.m[S_SEL + 2 * j].push(&p.lc); self.s.m[S_SEL + 2 * j + 1].push(&w.0.lc); } o.push(w); }
        let q = self.elem(F::ZERO); if self.mode == Mode::Setup { self.s.m[S_Q].push(&q.lc); } o }
    /// Closes the pending equalities and reports the allocation state (read it in setup mode, which alone counts linear rows).
    pub fn mark(&mut self) -> Mark { if self.mode == Mode::Native { return Mark::default(); } while !self.s.pend.is_empty() { self.eqk(&Kv::default(), &Kv::default()); }
        let s = &self.s; Mark { next: s.next, aux: s.aux, aux2: s.aux2, alu: s.alu, mul: s.mul, dot: s.ab[self.sh.lanes].len() / 8, lin: s.lin } }
    /// Moves allocation forward to m, with empty rows, so that what follows sits at the same place in every member of a family.
    pub fn skip_to(&mut self, m: &Mark) { if self.mode == Mode::Native { return; } let (a, z, n) = (self.mark(), Fv::default(), self.n.clone());
        assert!(a.next <= m.next && a.aux <= m.aux && a.alu <= m.alu && (m.aux2.0, a.aux2.1) <= (a.aux2.0, m.aux2.1) && a.mul <= m.mul && a.dot <= m.dot && a.lin <= m.lin);
        for _ in a.mul..m.mul { self.rec(&z, &z, &z); } for _ in a.dot..m.dot { self.dot_eq(&[], &z); } if self.mode == Mode::Setup { for _ in a.lin..m.lin { self.zero(&z); } }
        (self.s.next, self.s.aux, self.s.aux2, self.s.alu, self.n) = (m.next, m.aux, m.aux2, m.alu, n); self.s.free.clear(); }
    /// a * b = c
    pub fn enforce(&mut self, a: &Fv, b: &Fv, c: &Fv) { self.ok &= a.v * b.v == c.v; self.rec(a, b, c); }
    fn rec(&mut self, a: &Fv, b: &Fv, c: &Fv) { self.n.mul += 1; if self.mode == Mode::Native { return; } let l = self.s.mul % self.sh.lanes; self.s.mul += 1; self.s.ab[l].push((a.v, b.v));
        if self.mode == Mode::Setup { for (k, x) in [a, b, c].iter().enumerate() { self.s.m[4 * l + k].push(&x.lc); } } }
    /// c + sum of products, one gate and one fresh element per 8 products
    pub fn dot<'a>(&mut self, p: impl IntoIterator<Item = (&'a Fv, &'a Fv)>, c: &Fv) -> Fv { let p: Vec<_> = p.into_iter().collect(); let mut c = c.clone();
        for g in p.chunks(8) { if g.len() == 1 { return self.mul_add(g[0].0, g[0].1, &c); } let mut s = Wide::zero(); for (a, b) in g { s.acc(a.v.wide(&b.v)); } let o = self.elem(s.red() + c.v); self.n.dot += 1;
            if self.mode != Mode::Native { let l = self.sh.lanes; self.s.ab[l].extend((0..8).map(|i| g.get(i).map_or((F::ZERO, F::ZERO), |x| (x.0.v, x.1.v)))); }
            if self.mode == Mode::Setup { self.s.m[S_DC].push(&o.add(&c).lc); for i in 0..8 { let z = vec![]; self.s.m[S_DA + i].push(g.get(i).map_or(&z, |x| &x.0.lc)); self.s.m[S_DB + i].push(g.get(i).map_or(&z, |x| &x.1.lc)); } }
            c = o; } c }
    /// sum of up to 8 products = c
    pub fn dot_eq(&mut self, g: &[(&Fv, &Fv)], c: &Fv) { assert!(g.len() <= 8); let mut s = Wide::zero(); for (a, b) in g { s.acc(a.v.wide(&b.v)); } self.ok &= s.red() == c.v; self.n.dot += 1;
        if self.mode != Mode::Native { let l = self.sh.lanes; self.s.ab[l].extend((0..8).map(|i| g.get(i).map_or((F::ZERO, F::ZERO), |x| (x.0.v, x.1.v)))); }
        if self.mode == Mode::Setup { self.s.m[S_DC].push(&c.lc); for i in 0..8 { let z = vec![]; self.s.m[S_DA + i].push(g.get(i).map_or(&z, |x| &x.0.lc)); self.s.m[S_DB + i].push(g.get(i).map_or(&z, |x| &x.1.lc)); } } }
    pub fn mul(&mut self, a: &Fv, b: &Fv) -> Fv { let c = self.elem(a.v * b.v); self.rec(a, b, &c); c }
    /// a * b + c as a fresh element
    pub fn mul_add(&mut self, a: &Fv, b: &Fv, c: &Fv) -> Fv { let o = self.elem(a.v * b.v + c.v); let t = o.add(c); self.rec(a, b, &t); o }
    pub fn mulk(&mut self, a: &Kv, b: &Kv) -> Kv { let c = self.word(kmul(a.v(), b.v())); self.rec(&a.0, &b.0, &c.0); c }
    /// a / b; unsatisfiable when b = 0 and a != 0
    pub fn div(&mut self, a: &Fv, b: &Fv) -> Fv { let q = self.elem(a.v * b.v.inv()); self.enforce(&q, b, a); q }
    pub fn zero(&mut self, a: &Fv) { self.ok &= a.v.is_zero(); self.n.lin += 1; if self.mode == Mode::Setup { self.s.m[4 * (self.s.lin % self.sh.lanes) + 3].push(&a.lc); self.s.lin += 1; } }
    /// port n of half A plus port n of half B is zero
    pub fn port(&mut self, a: &Fv) { if self.mode == Mode::Setup { self.s.m[S_PORT].push(&a.lc); } }
    pub fn eq(&mut self, a: &Fv, b: &Fv) { self.zero(&a.add(b)); }
    pub fn eqk(&mut self, a: &Kv, b: &Kv) { self.ok &= a.v() == b.v(); if self.mode == Mode::Native { return; }
        self.s.pend.push(a.xor(b)); if self.s.pend.len() == 3 { let p = Fv::pack(&self.s.pend); self.s.pend.clear(); self.zero(&p); } }
    pub fn eqd(&mut self, a: &Dv, b: &Dv) { for i in 0..4 { self.eqk(&a[i], &b[i]); } }
    pub fn bit(&mut self, v: bool) -> Kv { let b = self.word(v as u64); self.rec(&b.0, &b.0, &b.0); b }
    /// Bits lo..hi of a word whose other bits are forced to zero.
    pub fn bits(&mut self, w: &Kv, lo: u32, hi: u32) -> Vec<Kv> { let mut s = Kv::default();
        let b: Vec<Kv> = (lo..hi).map(|i| { let b = self.bit(w.v() >> i & 1 == 1); s.acc_bit(&b, 1 << i); b }).collect(); self.eqk(&s, w); b }
    /// if b { y } else { x }, b a bit
    pub fn selk(&mut self, b: &Kv, x: &Kv, y: &Kv) -> Kv { self.mulk(b, &x.xor(y)).xor(x) }
    fn inp(&mut self, blk: usize, j: usize, i: &In) -> Kv { match i { In::New(v) => { let k = self.var(blk, j, *v); self.fresh(k) }
        In::Wire(k) => { let p = self.var(blk, j, k.v()); self.eqk(&p, k); p } In::Zero => { let p = self.var(blk, j, 0); self.eqk(&p, &Kv::default()); p } } }
    /// One compression with inputs (key 4 words, message 8 words). With sel = (cur, e), input words 2h, 2h+1 equal cur[2h % 4..] for each set bit h < 6 of e.
    pub fn compress(&mut self, t: &Kv, lf: &Kv, inp: &[In; 12], sel: Option<(&Dv, Kv)>) -> ([Kv; 12], Dv) {
        self.n.hash += 1; let blk = self.s.next; if self.mode != Mode::Native { self.s.next += 1; assert!(blk < self.s.hi, "out of blocks"); }
        let iv: [Kv; 12] = std::array::from_fn(|i| self.inp(blk, if i < 4 { J_K + i } else { J_M + i - 4 }, &inp[i]));
        self.inp(blk, J_T, &In::Wire(t));
        let mut ctl = lf.xor(&self.ck(1 << CTL)); // the caller keeps lf inside 0xff_0000_00ff
        if let Some((cur, e)) = sel { ctl = ctl.xor(&e.scale(2 << CTL)); for w in 0..4 { self.inp(blk, J_CUR + w, &In::Wire(&cur[w])); }
            for i in 0..12 { self.ok &= e.v() >> (i / 2) & 1 == 0 || iv[i].v() == cur[i % 4].v(); } }
        else if self.mode != Mode::Native { for w in 0..4 { self.s.free.push((blk * 256 + J_CUR + w) as u32); } }
        self.inp(blk, J_LF, &In::Wire(&ctl));
        self.ok &= lf.v() & !0xff_0000_00ff == 0;
        let o = compress(&std::array::from_fn(|i| iv[i].v()), &std::array::from_fn(|i| iv[4 + i].v()), t.v(), lf.v());
        let out = std::array::from_fn(|w| self.var(blk, J_OUT + w, o[w])); (iv, out) }
    pub fn h(&mut self, t: &Kv, inp: &[In; 12]) -> ([Kv; 12], Dv) { let lf = self.ck(LF); self.compress(t, &lf, inp, None) }
    /// h_t of up to 12 wired words, zero padded
    pub fn hw(&mut self, t: u64, w: &[Kv]) -> Dv { let t = self.ck(t); self.h(&t, &std::array::from_fn(|i| if i < w.len() { In::Wire(&w[i]) } else { In::Zero })).1 }
    /// Ternary node: cur sits at position e1 + 2 e2 (e1, e2 bits, not both 1), the siblings fill the other two in order.
    pub fn node(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> Dv { self.node_iv(t, cur, e1, e2, s).1 }
    pub fn node_iv(&mut self, t: &Kv, cur: &Dv, e1: &Kv, e2: &Kv, s: [&Dg; 2]) -> ([Kv; 12], Dv) { let p = (e1.v() + 2 * e2.v()) as usize; let lf = self.ck(LF);
        let inp = std::array::from_fn(|i| In::New(if i / 4 == p { cur[i % 4].v() } else { s[i / 4 - (i / 4 > p) as usize][i % 4] }));
        let mut e = self.ck(3); e.acc_bit(e1, 15); e.acc_bit(e2, 51); self.compress(t, &lf, &inp, Some((cur, e))) }
    /// 128-bit children collide at 2^64: only for trees with their own target-collision argument.
    /// 4-ary node over 128-bit children in the message, position b0 + 2 b1 (bits); m holds all four children, key is wired or fresh.
    pub fn node4(&mut self, t: &Kv, key: [In; 4], cur: &[Kv; 2], b0: &Kv, b1: &Kv, m: &[u64; 8]) -> ([Kv; 12], Dv) { let (lf, p) = (self.ck(LF), self.mulk(b0, b1)); let mut k = key.into_iter();
        let mut e = self.ck(4); e.acc_bit(b0, 12); e.acc_bit(b1, 20); e.acc_bit(&p, 60);
        self.compress(t, &lf, &std::array::from_fn(|i| k.next().unwrap_or_else(|| In::New(m[i - 4]))), Some((&std::array::from_fn(|i| cur[i % 2].clone()), e))) }
    /// Binary node with the key slot fixed to zero; b is the position bit.
    pub fn node2(&mut self, t: &Kv, cur: &Dv, b: &Kv, s: &Dg) -> Dv { let (lf, mut e) = (self.ck(LF), self.ck(12)); e.acc_bit(b, 60);
        let inp = std::array::from_fn(|i| if i < 4 { In::Zero } else { In::New(if i as u64 / 4 == 1 + b.v() { cur[i % 4].v() } else { s[i % 4] }) }); self.compress(t, &lf, &inp, Some((cur, e))).1 }
    /// (x + y + cin mod 2^64, carry out, x & y); cin must be a bit.
    pub fn alu(&mut self, x: &Kv, y: &Kv, cin: &Kv) -> (Kv, Kv, Kv) { self.n.alu += 1; let blk = self.s.alu;
        if self.mode != Mode::Native { self.s.alu += 1; assert!(blk < self.s.aux2.0, "out of adders"); }
        let xx = self.inp(blk, J_X, &In::Wire(x)); let yy = self.inp(blk, J_Y, &In::Wire(y));
        let cb = kmul(cin.v(), 2) >> 1 & 1; let s = x.v() as u128 + y.v() as u128 + cb as u128;
        let c = self.var(blk, J_C, s as u64 ^ x.v() ^ y.v()); let co = self.var(blk, J_CO, (s >> 64) as u64 | cb << 1).xor(&cin.scale(2)); self.rec(&co.0, &co.0, &co.0); let an = self.var(blk, J_AND, x.v() & y.v());
        (xx.xor(&yy).xor(&c), co, an) }
    /// bit [x < y] for little-endian multi-word integers
    pub fn less(&mut self, x: &[Kv], y: &[Kv]) -> Kv { let mut c = self.ck(1); let f = self.ck(!0);
        for i in 0..x.len() { c = self.alu(&x[i], &y[i].xor(&f), &c).1; } c.xor(&self.ck(1)) }
    /// The form for use: tau = 0, honest branch.
    pub fn publish(&mut self, inner: &Dv) { self.publish_or_preimage(&std::array::from_fn(|i| inner[i].v()), inner, [0; 12], &[0; 4]); }
    /// Publish x in words 1..4, equal to inner unless h(s) = tau, and zero in words 5..7 (simulation branch; honest provers pass any s; use tau = 0).
    /// This is the simulation trapdoor of Feige, Lapidot and Shamir. With tau = 0 nobody generates a secret, but whoever found a preimage could forge proofs.
    pub fn publish_or_preimage(&mut self, x: &Dg, inner: &Dv, s: [u64; 12], tau: &Dg) { let t = self.ck(tweak(T_APP + 7, 15, 0, 0)); let hs = self.h(&t, &s.map(In::New)).1; let (x, tau) = (self.digest(x), self.cd(tau));
        let sim = self.bit((0..4).any(|i| x[i].v() != inner[i].v())); let real = self.not(sim.f()); let z = Fv::default();
        for (p, q, g) in [(&x, inner, &real), (&hs, &tau, sim.f())] { let d: Vec<Kv> = (0..4).map(|i| p[i].xor(&q[i])).collect(); self.enforce(g, &Fv::pack(&d), &z); self.enforce(g, d[3].f(), &z); }
        for i in 0..7 { self.public(1 + i, x.get(i).unwrap_or(&Kv::default())); } }
    pub fn finish(mut self) -> (Witness, Option<Circuit>) { let fl = |c: &mut Cx| while !c.s.pend.is_empty() { c.eqk(&Kv::default(), &Kv::default()); };
        for i in 1..8 { if self.set >> i & 1 == 0 { let v = self.ck(if i == 5 { self.id } else { 0 }); self.public(i, &v); } } // unset public words: the id in word 5, else zero
        fl(&mut self); let k = self.par.len(); for i in 0..k { self.copy(i, fl); } let ln = self.sh.lanes;
        let ab: Vec<Vec<(F, F)>> = (0..=ln).map(|l| { let u = if l == ln { 8 } else { 1 }; let mut v = vec![]; if k > 0 { for r in 0..self.par[0].ab[l].len() / u { for p in &self.par { v.extend(&p.ab[l][r * u..(r + 1) * u]); } } }
            v.extend(&self.s.ab[l]); assert!(v.len() <= u << self.sh.ng(), "out of glue rows {:?}", self.n); v }).collect();
        let o = self.sh.zb() * self.st + J_M; let x = std::array::from_fn(|i| self.w[o + i]);
        let c = (self.mode == Mode::Setup).then(|| { let mut c = Circuit::empty(&self.sh); c.id = self.id; c.top = std::mem::take(&mut self.s.m);
            if k > 0 { (c.kb, c.tb, c.rep) = (k.trailing_zeros() as usize, self.tb, self.par[0].m.clone());
                for (i, p) in self.par.iter_mut().enumerate() { for m in &mut p.m { for e in &mut m.ent { if e.0 as usize >> 8 >= c.tb { assert_eq!(e.0 as usize >> 8 & (k - 1), i); e.0 -= 256 * i as u32; } } } assert!(p.m == c.rep, "copies differ"); } }
            let mut v = self.sh.encode(); v.extend([c.kb as u64, c.tb as u64]); for s in 0..NS { assert!(c.base(s) + c.top[s].ptr.len() <= 1 << self.sh.ng(), "out of glue rows {:?}", self.n); }
            for m in c.rep.iter().chain(&c.top) { v.push(m.ptr.len() as u64); v.extend(m.ptr.iter().map(|&p| p as u64)); for e in &m.ent { v.push(e.0 as u64); v.extend(e.1 .0); } }
            let bm = mats(); for k in 0..3 { v.extend(bm.ptr[k].iter().map(|&p| p as u64)); v.extend(bm.col[k].iter().map(|&p| p as u64)); }
            c.reg = self.reg.clone(); if let Some(r) = &c.reg { v.extend(r.dg); } let mut vk = [v.len() as u64, 0, 0, 0];
            for (i, ch) in v.chunks(8).enumerate() { vk = h(tweak(T_SETUP, 15, 0, i as u64), &vk, &std::array::from_fn(|j| *ch.get(j).unwrap_or(&0))); }
            (c.vk, c.own) = (vk, vk); c });
        (Witness { w: self.w, ab, used: self.top, x, ok: self.ok, rab: self.rab }, c) }
}
thread_local!(/** when set, setup records the columns in the order of allocation */ pub static ORDER: std::cell::RefCell<Option<Vec<u32>>> = const { std::cell::RefCell::new(None) });
thread_local!(/** likewise the columns that no wire fixes at allocation */ pub static FRESH: std::cell::RefCell<Option<Vec<u32>>> = const { std::cell::RefCell::new(None) });
