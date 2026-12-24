//! Seed-only hypertree signature: layers of one-time walks over a few-time walk. One verifier per geometry; the key names one of its listed sets (one or three).
use crate::*; use prover::circuit::*; use std::cell::Cell; use walk::hash::xof;
/// s: index bits per layer (an odd count starts with a one-bit digit); lo, g: one-time digits and zero bits; lb, g0: the same at the bottom; tb: index bits in the tweak; sets: (heights, window)
#[derive(Debug, PartialEq)] pub struct Geo { /** coded ladder profile; empty: plain walks */ pub cl: &'static [usize], pub id: u64, pub s: &'static [usize], pub lo: usize, pub g: usize, pub lb: usize, pub g0: usize, pub tb: usize, pub sets: &'static [(&'static [usize], usize)] }
/// the default: coded ladders, 2^64 signatures
pub static MAIN: Geo = Geo { cl: &[1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], id: 4, s: &[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], lo: 47, g: 2, lb: 75, g0: 8, tb: 0, sets: &[(&[], 4)] };
/// insecure, tests only
pub static CTINY: Geo = Geo { cl: &[1, 2, 4, 4, 4], id: 5, s: &[3, 1], lo: 15, g: 2, lb: 40, g0: 2, tb: 0, sets: &[(&[], 2)] };
/// plain ladders, 2^64 signatures
pub static WIDE: Geo = Geo { cl: &[], id: 3, s: &[9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], lo: 59, g: 10, lb: 89, g0: 8, tb: 33, sets: &[(&[9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 3)] };
/// for comparison only: one verifier for three sets of heights, which allow 2^32, 2^40 and (with a slow signer) 2^64 signatures; the proof hides which set a key uses
pub static FULL: Geo = Geo { cl: &[], id: 1, s: &[14, 10, 10, 10, 10, 10], lo: 59, g: 10, lb: 79, g0: 10, tb: 33, sets: &[(&[9, 5, 4, 4, 4, 4], 4), (&[9, 6, 6, 6, 6, 5], 4), (&[14, 10, 10, 10, 10, 10], 5)] };
/// insecure, tests only
pub static TINY: Geo = Geo { cl: &[], id: 2, s: &[4, 3], lo: 20, g: 2, lb: 40, g0: 2, tb: 3, sets: &[(&[2, 1], 2), (&[3, 2], 2), (&[4, 3], 3)] };
pub type Lb = [u64; 2];
/// fixed message block (digits of pi)
const CB: [u64; 8] = [0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89, 0x452821e638d01377, 0xbe5466cf34e90c6c, 0xc0ac29b7c97c50dd, 0x3f84d5b5b5470917];
fn mask(n: usize) -> u64 { if n >= 64 { !0 } else { (1 << n) - 1 } }
fn base_tw(k: usize, j: usize) -> u64 { walk::hash::T_NODE << 54 | (k as u64) << 50 | (j as u64) << 43 }
fn dig(d: &[u64], i: usize) -> u64 { d[i / 32] >> (2 * (i % 32)) & 3 }
/// last digits before position i, newest lowest
fn window(src: &[u64], i: usize, w: usize) -> u64 { (0..i.min(w)).map(|t| dig(src, i - t - 1) << (2 * t)).sum() }
/// Attack tests only: replace index or digit bits, the set bits, one layer's digits; write computed labels into rows from 'fill' on.
#[derive(Clone, Default)] pub struct Hint { pub bits: Option<Vec<u64>>, pub set: Option<[u64; 2]>, pub inner: Option<(usize, Lb)>, pub fill: Option<usize>, pub y: Option<(usize, Dg)>, pub cheat: Option<(usize, u8)> }
fn split(c: &mut Cx, n: [&'static str; 2], w: &Kv, k: usize, v: impl Fn(usize) -> u64) -> Vec<Kv> { let mut s = Kv::default(); let b = (0..k).map(|i| { let b = bit(c, n[0], v(i)); s = s.xor(&b.scale(1 << i)); b }).collect(); chk(c, n[1], |c| c.eqk(&s, w)); b }
impl Geo { pub fn word(&self, ty: u64, set: usize) -> u64 { if self.coded() { self.reference(ty).word() } else { ty << 44 | self.id << 8 | set as u64 } } pub fn coded(&self) -> bool { !self.cl.is_empty() } pub fn ty(&self, ak: &Desc) -> u64 { if self.coded() { ak[3] >> 24 & 255 } else { ak[3] >> 44 } } fn d(&self) -> usize { self.s.len() }
    fn sel(&self, k: usize) -> usize { self.s.get(k).map_or(0, |h| (h + 1) / 2) } fn len(&self, k: usize) -> usize { if k < self.d() { self.lo } else { self.lb } }
    /// index bits fixed at row j of layer k
    fn pre(&self, k: usize, j: usize) -> usize { self.s[..k].iter().sum::<usize>() + self.s.get(k).map_or(0, |h| (2 * j).saturating_sub(h % 2).min(*h)) }
    pub fn start(&self, k: usize) -> usize { (0..k).map(|q| self.sel(q) + 1 + self.len(q)).sum() } pub fn rows(&self) -> usize { self.start(self.d() + 1) }
    /// the last h positions of each layer are live
    pub fn imask(&self, set: usize) -> u64 { (0..self.d()).map(|k| mask(self.sets[set].0[k]) << (self.pre(k + 1, 0) - self.sets[set].0[k])).sum() }
    fn zeros(&self) -> Lb { let m = (if on("ht.grind.inner") { mask(self.g) } else { 0 } as u128) << (2 * self.lo); [m as u64, (m >> 64) as u64] } fn top0(&self) -> u64 { if on("ht.grind") { !mask(64 - self.g0) } else { 0 } }
    fn put(&self, k: usize, j: usize, idx: u64, mut x: [u64; 3]) -> [u64; 3] { let n = self.pre(k, j); if n > self.tb { x[2] = x[2] & 0xffff | (idx & mask(n)) >> self.tb << 16; } x }
    fn label(&self, pid: u64, k: usize, j: usize, idx: u64, win: u64, r: &Row) -> Lb { let o = xof(base_tw(k, j) | win << 33 | idx & mask(self.pre(k, j).min(self.tb)), &[r.x[0], r.x[1], r.x[2], pid], &r.b); [o[0], o[1]] }
    pub fn params_id(&self) -> Dg { if on("ht.params") { h2("ht", format!("{self:?}").as_bytes()) } else { Z } }
    pub fn listed(&self, ak: &Desc, ty: u64) -> bool { (0..self.sets.len()).any(|s| self.word(ty, s) == ak[3] & !0 << (24 * self.coded() as u32)) }
    /// first-row labels of the layers, top first, if the signature is valid
    pub fn open(&self, ty: u64, ak: &Desc, m: &Dg, s: &Sig) -> Option<Vec<Lb>> { if s.rows.len() != self.rows() || !need("ht.n.type", self.listed(ak, ty)) { return None; } let (set, dg, zs) = ((ak[3] & 3) as usize % self.sets.len(), digest(&s.r, ak, m), self.zeros()); let idx = dg[0] & self.imask(set);
        let (mut ok, mut src, mut out) = (dg[3] & self.top0() == 0, dg[1..].to_vec(), vec![]);
        for k in (0..=self.d()).rev() { let (sl, mut y) = (self.sel(k), [0; 2]);
            for j in (0..=sl + self.len(k)).rev() { let r = &s.rows[self.start(k) + j]; ok &= self.put(k, j, idx, r.x) == r.x;
                if j < sl + self.len(k) { let c = if j < sl { idx >> self.pre(k, j) & mask(self.pre(k, j + 1) - self.pre(k, j)) } else { dig(&src, j - sl) } as usize; ok &= r.b[2 * c..2 * c + 2] == y; }
                y = self.label(ak[2], k, j, idx, window(&src, j.saturating_sub(sl), if k < self.d() { 1 } else { self.sets[set].1 }), r); }
            ok &= if k > 0 { y[0] & zs[0] | y[1] & zs[1] == 0 } else { y == ak[..2] }; src = y.to_vec(); out.insert(0, y); } ok.then_some(out) }
    pub fn verify(&self, ty: u64, ak: &Desc, m: &Dg, s: &Sig) -> bool { if self.coded() { return s.rows.len() == self.rows() && need("ht.n.type", self.listed(ak, ty)) && self.cl_verify(ak, m, s); } self.open(ty, ak, m, s).is_some() }
    pub fn verify_in(&self, c: &mut Cx, ty: &Kv, ak: &[Kv], m: &Dv, s: &Sig, h: &Hint) { if self.coded() { return self.cl_in(c, ty, ak, m, s, h); } let (z, t, lf) = (Kv::default(), c.ck(walk::hash::T_MSG << 54), c.ck(prover::hash::LF)); let pw = ak[3].xor(&ty.scale(1 << 44)).xor(&c.ck(self.id << 8));
        let sb = split(c, ["ht.set.bit", "ht.type"], &pw, self.sets.len() - 1, |i| h.set.map_or(pw.v() >> i & 1, |x| x[i])); let (many, wmax) = (sb.len() == 2, self.sets.iter().map(|s| s.1).max().unwrap()); if many { chk(c, "ht.set.one", |c| c.enforce(sb[0].f(), sb[1].f(), z.f())); }
        let pick = |c: &Cx, f: &dyn Fn(usize) -> u64| sb.iter().enumerate().fold(c.ck(f(0)), |a, (i, b)| a.xor(&b.scale(f(0) ^ f(i + 1)))); let (im, wm) = (pick(c, &|q| self.imask(q)), pick(c, &|q| mask(2 * self.sets[q].1) << 33));
        let dg = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(s.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1; let e = andc(c, &dg[3], !mask(64 - self.g0)); chk(c, "ht.grind", |c| c.eqk(&e, &z));
        let hb = |w: &Kv, o: usize| { let (v, b) = (w.v(), h.bits.clone()); move |i: usize| b.as_ref().map_or(v >> i & 1, |b| b[o + i]) }; let iw = and(c, &dg[0], &im); let ib = split(c, ["ht.bit", "ht.index.bits"], &iw, self.pre(self.d(), 0), hb(&iw, 0)); let mut src = vec![];
        for w in 0..(2 * self.lb + 63) / 64 { let q = (2 * self.lb - 64 * w).min(64); let x = if q == 64 { dg[1 + w].clone() } else { andc(c, &dg[1 + w], mask(q)) }; src.extend(split(c, ["ht.bit", "ht.digits"], &x, q, hb(&x, 64 + 64 * w))); }
        let mut pf = vec![(z.clone(), z.clone())]; for (b, x) in ib.iter().enumerate() { let l = pf[b].clone(); pf.push(if b < self.tb { (l.0.xor(&x.scale(1 << b)), l.1) } else { (l.0, l.1.xor(&x.scale(1 << (16 + b - self.tb)))) }); }
        for k in (0..=self.d()).rev() { let sl = self.sel(k); let mut y: Option<Dv> = None; let q = self.pre(k, sl); let w = [c.word(pf[q].0.v()), c.word(pf[q].1.v())]; c.eqk(&w[0], &pf[q].0); c.eqk(&w[1], &pf[q].1); pf[q] = w.into();
            for j in (0..=sl + self.len(k)).rev() { let n = self.start(k) + j; let mut r = s.rows.get(n).copied().unwrap_or_default(); let (p, i, mut win) = (self.pre(k, j), j.saturating_sub(sl), z.clone());
                for q in 0..i.min(if k < self.d() { 1 } else { wmax }) { for b in 0..2 { win = win.xor(&src[2 * (i - q - 1) + b].scale(1 << (33 + 2 * q + b))); } } if many && k == self.d() && i > 1 { win = and(c, &win, &wm); }
                let (t, fill) = (c.ck(base_tw(k, j)).xor(&pf[p].0).xor(&win), h.fill.is_some_and(|f| n >= f)); if fill && p > self.tb { r.x[2] = pf[p].1.v(); }
                let sel = y.as_ref().filter(|_| on("ht.link")).map(|y| { let (b0, b1) = if j < sl { (&ib[p], if self.pre(k, j + 1) - p == 2 { &ib[p + 1] } else { &z }) } else { (&src[2 * i], &src[2 * i + 1]) }; if fill { let a = 2 * (b0.v() + 2 * b1.v()) as usize; (r.b[a], r.b[a + 1]) = (y[0].v(), y[1].v()); }
                    (y, c.mulk(b0, b1).scale(60).xor(&b0.scale(12)).xor(&b1.scale(20)).xor(&c.ck(4))) });
                let (iv, o) = c.compress(&t, &lf, &std::array::from_fn(|a| if a < 3 { In::New(r.x[a]) } else if a == 3 { In::Wire(&ak[2]) } else { In::New(r.b[a - 4]) }), sel);
                if p > self.tb { let e = andc(c, &iv[2], !0xffff); chk(c, "ht.index", |c| c.eqk(&e, &pf[p].1)); } y = Some(std::array::from_fn(|a| o[a % 2].clone())); }
            let y = y.unwrap(); if k == 0 { chk(c, "ht.root", |c| for i in 0..2 { c.eqk(&y[i], &ak[i]); }); break; } src.clear(); let zs = self.zeros();
            for w in 0..(2 * self.lo + 63) / 64 { let q = (2 * self.lo - 64 * w).min(64); let mk = mask(q) | zs[w]; let x = if mk == !0 { y[w].clone() } else { andc(c, &y[w], mk) }; let v = h.inner.filter(|x| x.0 == k).map_or(x.v(), |x| x.1[w]); src.extend(split(c, ["ht.bit", "ht.inner"], &x, q, |i| v >> i & 1)); } } } }
thread_local!(static FAULT: Cell<u64> = const { Cell::new(0) });
/// Tests: the n-th label the device computes from now is corrupted.
pub fn glitch(n: u64) { FAULT.set(n) }
pub(crate) fn fault() -> [ladder::signer::Fault; 2] { use ladder::signer::Fault::*; [match FAULT.take() { 0 => None, n => Call(n, 5) }, None] }
/// One key of a device, derived from the seed, the network, the index (branch and number), the type and the whole parameter list.
pub struct Dev { g: &'static Geo, set: usize, p: u64, kx: Dg, kr: Dg, pid: u64 }
impl Dev { pub fn new(sk: &Dg, index: u64, ty: u64, g: &'static Geo, set: usize) -> Dev { let (p, n, s) = (g.word(ty, set), kdom("sigkey"), g.params_id()); let k = walk::hash::h3(12 << 54 | 69, sk, &n, &s); let a = xof(12 << 54 | 70, &k, &[index, p, 0, 0, 0, 0, 0, 0]); let kr: Dg = a[4..].try_into().unwrap();
        Dev { g, set, p, kx: a[..4].try_into().unwrap(), kr, pid: xof(12 << 54 | 71, &kr, &CB)[0] } }
    fn label(&self, k: usize, j: usize, idx: u64, win: u64, r: &Row) -> Lb { let mut y = self.g.label(self.pid, k, j, idx, win, r); let f = FAULT.get(); if f > 0 { FAULT.set(f - 1); y[0] ^= (f == 1) as u64; } y }
    /// one walk instance, bottom up; returns its root row and writes the rows on the path
    fn inst(&self, k: usize, idx: u64, mut path: Option<(&[u64], &mut [Row])>) -> Row { let g = self.g; let (sl, w) = (g.sel(k), if k < g.d() { 1 } else { g.sets[self.set].1 }); let mut up: Vec<Lb> = vec![]; let (mut n, mut pb, pin) = (0, [0; 8], on("ht.index"));
        let blk = |up: &[Lb], v: usize| -> [u64; 8] { if up.is_empty() { CB } else { std::array::from_fn(|a| up[(v << 2 | a / 2) & (up.len() - 1)][a % 2]) } };
        for i in (1..=g.len(k)).rev() { let want = path.as_ref().map(|p| window(p.0, i, w) as usize);
            up = (0..1usize << (2 * i.min(w))).map(|v| { if n % 3 == 0 { pb = xof(10 << 54 | (k as u64) << 40 | n / 3, &self.kx, &[idx & mask(g.pre(k, sl)), CB[1], CB[2], CB[3], CB[4], CB[5], CB[6], CB[7]]); } let q = (n % 3) as usize; n += 1;
                let r = Row { x: g.put(k, sl + i, if pin { idx } else { !idx }, [pb[2 * q], pb[2 * q + 1], pb[6] >> (16 * q) & 0xffff]), b: blk(&up, v) }; if want == Some(v) { path.as_mut().unwrap().1[sl + i] = r; } self.label(k, sl + i, idx, v as u64, &r) }).collect(); }
        Row { x: g.put(k, sl, idx, [0; 3]), b: blk(&up, 0) } }
    /// selector rows of layer k over the instance labels; writes the rows on idx's path. Uses no secret.
    fn top(&self, k: usize, idx: u64, mut l: Vec<Lb>, rows: &mut [Row]) { let g = self.g; let o = g.pre(k + 1, 0) - g.sets[self.set].0[k];
        for j in (0..g.sel(k)).rev() { let (p, q) = (g.pre(k, j).saturating_sub(o), g.pre(k, j + 1).saturating_sub(o)); let n = g.pre(k, j + 1) - g.pre(k, j); let z = n - (q - p);
            let row = |v: usize| { let ix = idx & mask(o) | (v as u64) << o; (ix, Row { x: g.put(k, j, ix, [0; 3]), b: std::array::from_fn(|a| if (a / 2) & mask(z) as usize == 0 && a / 2 >> n == 0 { l[v | a / 2 >> z << p][a % 2] } else { 0 }) }) };
            rows[j] = row((idx >> o & mask(p)) as usize).1; if j > 0 { l = (0..1 << p).map(|v| { let (ix, r) = row(v); self.label(k, j, ix, 0, &r) }).collect(); } } }
    fn roots(&self, k: usize, idx: u64, src: &[u64], rows: &mut [Row]) -> Vec<Lb> { let (g, h) = (self.g, self.g.sets[self.set].0[k]); let o = g.pre(k + 1, 0) - h;
        (0..1u64 << h).map(|v| { let ix = idx & mask(o) | v << o; let me = !src.is_empty() && v == idx >> o & mask(h); let r = self.inst(k, ix, me.then_some((src, &mut *rows))); if me { rows[g.sel(k)] = r; } self.label(k, g.sel(k), ix, 0, &r) }).collect() }
    pub fn token(&self, ak: &Desc) -> Dg { walk::hash::h3(12 << 54 | 72, &self.kr, ak, &Z) }
    /// (ak, public labels for the host)
    pub fn gen(&self) -> (Desc, Vec<Lb>) { let mut rows = vec![Row::default(); self.g.sel(0)]; let l = self.roots(0, 0, &[], &mut []); self.top(0, 0, l.clone(), &mut rows); let y = self.label(0, 0, 0, 0, &rows[0]); ([y[0], y[1], self.pid, self.p], l) }
    /// all rows but the selector rows of the top layer
    pub fn sign(&self, ak: &Desc, m: &Dg) -> Sig { let (g, zs, t0) = (self.g, self.g.zeros(), self.g.top0()); let mut r = walk::hash::h3(12 << 54 | 73, &self.kr, ak, m); r[3] &= !0 << 32;
        let dg = loop { let d = digest(&r, ak, m); if d[3] & t0 == 0 { break d; } r[3] += 1; }; let idx = dg[0] & g.imask(self.set); let mut rows = vec![Row::default(); g.rows()]; let mut y = [0; 2];
        for k in (0..=g.d()).rev() { let seg = &mut rows[g.start(k)..g.start(k + 1)];
            if k == g.d() { seg[0] = self.inst(k, idx, Some((&dg[1..], seg))); } else if k == 0 { seg[g.sel(0)] = self.inst(0, idx, Some((&y, seg))); break; } else { let l = self.roots(k, idx, &y, seg); self.top(k, idx, l, seg); }
            loop { y = self.label(k, 0, idx, 0, &seg[0]); if y[0] & zs[0] | y[1] & zs[1] == 0 { break; } seg[0].x[0] += 1; } }
        Sig { r, rows } } }
/// Host side: the public top rows from the cache.
pub fn complete(g: &'static Geo, ak: &Desc, cache: &[Lb], m: &Dg, s: &mut Sig) { if g.coded() { *s = crate::coded::expand(g, ak, cache, m, s); return; } let set = (ak[3] & 3) as usize; Dev { g, set, p: ak[3], kx: Z, kr: Z, pid: ak[2] }.top(0, digest(&s.r, ak, m)[0] & g.imask(set), cache.to_vec(), &mut s.rows) }
