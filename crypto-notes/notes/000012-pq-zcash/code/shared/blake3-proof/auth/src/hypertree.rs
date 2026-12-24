//! Seed-only hypertree signature with uncoded ladders (one-time walks) over a few-time walk. Set 1 is full size, set 2 a toy.
use crate::*; use prover::circuit::*; use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex}; use walk::hash::xof;
#[derive(Clone, Copy)] pub struct Set { pub id: u64, pub h: &'static [usize], pub lo: usize, pub w: usize, pub lb: usize, pub g0: usize }
pub const SETS: [Set; 2] = [Set { id: 1, h: &[9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], lo: 59, w: 3, lb: 89, g0: 8 }, Set { id: 2, h: &[3, 2], lo: 62, w: 2, lb: 70, g0: 2 }];
static MODE: AtomicUsize = AtomicUsize::new(0);
/// Process-wide switch of the authorization rule to this scheme: (set id, rows); id 0 = single walks.
pub fn select(id: usize, rows: usize) { MODE.store(id << 4 | rows, Ordering::Relaxed) }
pub fn selected() -> Option<(Set, usize)> { let m = MODE.load(Ordering::Relaxed); (m >> 4 > 0).then(|| (SETS[(m >> 4) - 1], m & 15)) }
type Lb = [u64; 2]; const TB: usize = 35;
fn mask(n: usize) -> u64 { if n >= 64 { !0 } else { (1 << n) - 1 } }
fn base_tw(k: usize, j: usize) -> u64 { 8 << 54 | (k as u64) << 50 | (j as u64) << 43 }
fn bits_at(d: &[u64], o: usize, n: usize) -> u64 { (0..n).map(|i| (d[(o + i) / 64] >> ((o + i) % 64) & 1) << i).sum() }
impl Set { pub fn word(&self) -> u64 { 6 << 44 | self.id } fn d(&self) -> usize { self.h.len() } fn off(&self, k: usize) -> usize { self.h[..k].iter().sum() }
    fn sel(&self, k: usize) -> usize { self.h.get(k).map_or(0, |h| (h + 1) / 2) } fn len(&self, k: usize) -> usize { if k < self.d() { self.lo } else { self.lb } } fn win(&self, k: usize) -> usize { if k < self.d() { 1 } else { self.w } }
    /// index bits fixed at row j of segment k
    fn pre(&self, k: usize, j: usize) -> usize { self.off(k) + if j == 0 || k == self.d() { 0 } else { (2 * j - self.h[k] % 2).min(self.h[k]) } }
    fn start(&self, k: usize) -> usize { (0..k).map(|q| self.sel(q) + 1 + self.len(q)).sum() } pub fn rows(&self) -> usize { self.start(self.d() + 1) }
    fn put(&self, k: usize, j: usize, idx: u64, mut x: [u64; 3]) -> [u64; 3] { let n = self.pre(k, j); if n > TB { x[2] = x[2] & 0xffff | (idx & mask(n)) >> TB << 16; } x }
    fn label(&self, pid: u64, k: usize, j: usize, idx: u64, win: u64, r: &Row) -> Lb { let o = xof(base_tw(k, j) | win << TB | idx & mask(self.pre(k, j).min(TB)), &[r.x[0], r.x[1], r.x[2], pid], &r.b); [o[0], o[1]] }
    fn window(&self, k: usize, src: &[u64], o: usize, i: usize) -> u64 { (0..i.min(self.win(k))).map(|t| bits_at(src, o + 2 * (i - t - 1), 2) << (2 * t)).sum() }
    pub fn verify(&self, ak: &Desc, m: &Dg, s: &Sig) -> bool { if s.rows.len() != self.rows() || ak[3] != self.word() { return false; } let dg = digest(&s.r, ak, m); let hh = self.off(self.d()); let idx = dg[0] & mask(hh);
        let (mut ok, mut src, mut o) = (dg[3] >> (64 - self.g0) == 0, dg.to_vec(), hh);
        for k in (0..=self.d()).rev() { let (sl, mut y) = (self.sel(k), [0; 2]);
            for j in (0..=sl + self.len(k)).rev() { let r = &s.rows[self.start(k) + j]; ok &= self.put(k, j, idx, r.x) == r.x;
                if j < sl + self.len(k) { let c = if j < sl { bits_at(&dg, self.pre(k, j), self.pre(k, j + 1) - self.pre(k, j)) } else { bits_at(&src, o + 2 * (j - sl), 2) } as usize; ok &= r.b[2 * c..2 * c + 2] == y; }
                y = self.label(ak[2], k, j, idx, self.window(k, &src, o, j.saturating_sub(sl)), r); }
            ok &= if k > 0 { y[1] & !mask(2 * self.lo - 64) == 0 } else { y == ak[..2] }; (src, o) = (y.to_vec(), 0); } ok }
    pub fn verify_in(&self, c: &mut Cx, ak: &[Kv], m: &Dv, s: &Sig) { let (z, t, dr) = (Kv::default(), c.ck(9 << 54), Row::default()); let pw = c.ck(self.word()); c.eqk(&ak[3], &pw);
        let dg = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(s.r[i]) } else if i < 8 { In::Wire(&ak[i - 4]) } else { In::Wire(&m[i - 8]) })).1; let e = andc(c, &dg[3], !mask(64 - self.g0)); c.eqk(&e, &z);
        let hh = self.off(self.d()); let n = hh + 2 * self.lb; let mut db = vec![]; for w in 0..(n + 63) / 64 { let q = (n - 64 * w).min(64); let x = if q == 64 { dg[w].clone() } else { andc(c, &dg[w], mask(q)) }; db.extend(c.bits(&x, 0, q as u32)); }
        let mut src = db[hh..].to_vec();
        for k in (0..=self.d()).rev() { let sl = self.sel(k); let mut y: Option<[Kv; 2]> = None;
            for j in (0..=sl + self.len(k)).rev() { let r = s.rows.get(self.start(k) + j).unwrap_or(&dr); let (p, i) = (self.pre(k, j), j.saturating_sub(sl)); let mut t = c.ck(base_tw(k, j));
                for b in 0..p.min(TB) { t.acc_bit(&db[b], 1 << b); } for q in 0..i.min(self.win(k)) { for b in 0..2 { t.acc_bit(&src[2 * (i - q - 1) + b], 1 << (TB + 2 * q + b)); } }
                let key = [In::New(r.x[0]), In::New(r.x[1]), In::New(r.x[2]), In::Wire(&ak[2])];
                let (iv, o) = match &y { Some(y) => { let (b0, b1) = if j >= sl { (&src[2 * i], &src[2 * i + 1]) } else if self.pre(k, j + 1) - p == 2 { (&db[p], &db[p + 1]) } else { (&db[p], &z) }; c.node4(&t, key, y, b0, b1, &r.b) }
                    _ => { let mut q = key.into_iter(); c.h(&t, &std::array::from_fn(|a| q.next().unwrap_or_else(|| In::New(r.b[a - 4])))) } };
                if p > TB { let mut want = z.clone(); for b in TB..p { want.acc_bit(&db[b], 1 << (16 + b - TB)); } let e = andc(c, &iv[2], !0xffff); c.eqk(&e, &want); }
                y = Some([o[0].clone(), o[1].clone()]); }
            let y = y.unwrap(); if k > 0 { src = c.bits(&y[0], 0, 64); src.extend(c.bits(&y[1], 0, 2 * self.lo as u32 - 64)); } else { for i in 0..2 { c.eqk(&y[i], &ak[i]); } } } } }
/// The device: a seed and nothing else.
pub struct Dev { s: Set, kx: Dg, kr: Dg, pid: u64 }
impl Dev { pub fn new(sk: &Dg, index: u64, s: Set) -> Dev { let a = xof(12 << 54 | 70, sk, &[index, s.word(), 0, 0, 0, 0, 0, 0]); let kr: Dg = a[4..].try_into().unwrap(); Dev { s, kx: a[..4].try_into().unwrap(), kr, pid: xof(12 << 54 | 71, &kr, &[0; 8])[0] } }
    /// one walk instance, bottom up; returns its root row and writes the rows on the path src
    fn inst(&self, k: usize, idx: u64, mut path: Option<(&[u64], usize, &mut [Row])>) -> Row { let s = &self.s; let (sl, w) = (s.sel(k), s.win(k)); let mut up: Vec<Lb> = vec![]; let (mut n, mut pb) = (0, [0; 8]);
        let blk = |up: &[Lb], v: usize| -> [u64; 8] { if up.is_empty() { [0; 8] } else { std::array::from_fn(|a| up[(v << 2 | a / 2) & (up.len() - 1)][a % 2]) } };
        for i in (1..=s.len(k)).rev() { let want = path.as_ref().map(|p| s.window(k, p.0, p.1, i) as usize);
            up = (0..1usize << (2 * i.min(w))).map(|v| { if n % 3 == 0 { pb = xof(10 << 54 | (k as u64) << 40 | n / 3, &self.kx, &[idx & mask(s.pre(k, sl)), 0, 0, 0, 0, 0, 0, 0]); } let q = (n % 3) as usize; n += 1;
                let r = Row { x: s.put(k, sl + i, idx, [pb[2 * q], pb[2 * q + 1], pb[6] >> (16 * q) & 0xffff]), b: blk(&up, v) }; if want == Some(v) { path.as_mut().unwrap().2[sl + i] = r; } s.label(self.pid, k, sl + i, idx, v as u64, &r) }).collect(); }
        Row { x: s.put(k, sl, idx, [0; 3]), b: blk(&up, 0) } }
    /// selector rows of segment k over the given instance labels; returns the rows on idx's path
    fn top(s: &Set, pid: u64, k: usize, idx: u64, mut l: Vec<Lb>, rows: &mut [Row]) { let o = s.off(k);
        for j in (0..s.sel(k)).rev() { let (p, q) = (s.pre(k, j) - o, s.pre(k, j + 1) - o); let row = |v: usize| { let ix = idx & mask(o) | (v as u64) << o; (ix, Row { x: s.put(k, j, ix, [0; 3]), b: std::array::from_fn(|a| if a / 2 >> (q - p) == 0 { l[v | a / 2 << p][a % 2] } else { 0 }) }) };
            rows[j] = row((idx >> o & mask(p)) as usize).1; if j > 0 { l = (0..1 << p).map(|v| { let (ix, r) = row(v); s.label(pid, k, j, ix, 0, &r) }).collect(); } } }
    fn roots(&self, k: usize, idx: u64, src: &[u64], rows: &mut [Row]) -> Vec<Lb> { let (s, o) = (&self.s, self.s.off(k));
        (0..1u64 << s.h[k]).map(|v| { let ix = idx & mask(o) | v << o; let me = !src.is_empty() && v == idx >> o & mask(s.h[k]); let r = self.inst(k, ix, me.then_some((src, 0, &mut *rows))); if me { rows[s.sel(k)] = r; } s.label(self.pid, k, s.sel(k), ix, 0, &r) }).collect() }
    fn token(&self, ak: &Desc) -> Dg { walk::hash::h3(12 << 54 | 72, &self.kr, ak, &Z) }
    /// (ak, token, public labels for the host)
    pub fn gen(&self) -> (Desc, Dg, Vec<Lb>) { let s = &self.s; let mut rows = vec![Row::default(); s.sel(0)]; let l = self.roots(0, 0, &[], &mut []); Dev::top(s, self.pid, 0, 0, l.clone(), &mut rows); let y = s.label(self.pid, 0, 0, 0, 0, &rows[0]); let ak = [y[0], y[1], self.pid, s.word()]; (ak, self.token(&ak), l) }
    /// all rows but the selector rows of the top segment
    pub fn sign(&self, ak: &Desc, token: &Dg, m: &Dg) -> Option<Sig> { if self.token(ak) != *token { return None; } let s = &self.s; let mut r = walk::hash::h3(12 << 54 | 73, &self.kr, ak, m); r[3] &= !0 << 32;
        let dg = loop { let d = digest(&r, ak, m); if d[3] >> (64 - s.g0) == 0 { break d; } r[3] += 1; }; let hh = s.off(s.d()); let idx = dg[0] & mask(hh); let mut rows = vec![Row::default(); s.rows()]; let mut y = [0; 2];
        for k in (0..=s.d()).rev() { let seg = &mut rows[s.start(k)..s.start(k + 1)];
            if k == s.d() { seg[0] = self.inst(k, idx, Some((&dg, hh, seg))); } else if k == 0 { seg[s.sel(0)] = self.inst(0, idx, Some((&y, 0, seg))); break; } else { let l = self.roots(k, idx, &y, seg); Dev::top(s, self.pid, k, idx, l, seg); }
            loop { y = s.label(self.pid, k, 0, idx, 0, &seg[0]); if y[1] & !mask(2 * s.lo - 64) == 0 { break; } seg[0].x[0] += 1; } }
        Some(Sig { r, rows }) } }
pub struct Ht { dev: Dev, pub ak: Desc, token: Dg, cache: Vec<Lb>, pub policy: Policy, n: Mutex<Hashes> }
impl Ht { pub fn new(sk: Dg, index: u64, s: Set) -> Ht { let dev = Dev::new(&sk, index, s); let ((ak, token, cache), g) = counted(|| dev.gen()); Ht { dev, ak, token, cache, policy: Policy::new(vec![Leaf::always(ak)], sk), n: Mutex::new(Hashes { gen: vec![g], sign: vec![] }) } }
    pub fn raw(&self, m: &Dg) -> Sig { let (mut s, n) = counted(|| self.dev.sign(&self.ak, &self.token, m).unwrap()); self.n.lock().unwrap().sign = vec![n]; let i = digest(&s.r, &self.ak, m)[0]; Dev::top(&self.dev.s, self.ak[2], 0, i, self.cache.clone(), &mut s.rows); s } }
impl Signer for Ht { fn pol(&self) -> Dg { self.policy.root() } fn hashes(&self) -> Hashes { self.n.lock().unwrap().clone() } fn sign(&self, m: &Dg) -> AuthWit { let s = self.raw(m); AuthWit::direct(&self.policy, 0, [s.clone(), s]) } }
#[test] fn sets_and_flips() { let inl = |s: &Set, ak: &Desc, m: &Dg, g: &Sig| { let mut c = Cx::native(); let (a, m) = (c.digest(ak), c.digest(m)); s.verify_in(&mut c, &a, &m, g); (c.ok, c.n) };
    for s in SETS { let k = Ht::new([s.id; 4], 0, s); let mut n: Vec<u64> = (0..200).map(|i| { let g = k.raw(&[i; 4]); assert!(s.verify(&k.ak, &[i; 4], &g) && inl(&s, &k.ak, &[i; 4], &g).0 && !s.verify(&k.ak, &[i + 1; 4], &g)); k.hashes().sign[0] }).collect(); n.sort();
        let (g, mut r) = (k.raw(&Z), Rng::new(1)); for _ in 0..2000 { let (mut f, mut a) = (g.clone(), k.ak); let (j, w, b) = (r.below(s.rows() as u64) as usize, r.below(19) as usize, 1 << r.below(64)); if w < 3 { f.rows[j].x[w] ^= b } else if w < 11 { f.rows[j].b[w - 3] ^= b } else if w < 15 { a[w - 11] ^= b } else { f.r[w - 15] ^= b } assert!(!s.verify(&a, &Z, &f) && !inl(&s, &a, &Z, &f).0); }
        println!("set {} gen {} sign mean {} p99 {} cache {} B {:?}", s.id, k.hashes().gen[0], n.iter().sum::<u64>() / 200, n[197], 16 * k.cache.len(), inl(&s, &k.ak, &Z, &g).1); } }
