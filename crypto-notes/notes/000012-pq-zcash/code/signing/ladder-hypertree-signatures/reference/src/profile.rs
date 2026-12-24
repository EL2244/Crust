//! One-pass signer for any ladder profile (uncoded or coded), for counts and toy forgeries.
use crate::{hash::*, signer::C, *};
#[derive(Clone, Debug, PartialEq)]
pub struct Params { pub hs: Vec<u32>, pub prof: Vec<usize>, pub g: u32, pub w: usize, pub lp: usize, pub g0: u32,
    /// Label bits (128 except in toy experiments) and one deliberate weakening used only by tests.
    pub n: u32, pub noidx: bool }
impl Params {
    pub fn new(hs: &[u32], prof: Vec<usize>, g: u32, w: usize, lp: usize, g0: u32) -> Params { let p = Params { hs: hs.to_vec(), prof, g, w, lp, g0, n: 128, noidx: false }; assert!(p.ok()); p }
    pub fn uncoded() -> (Vec<usize>, u32) { (vec![1; 59], 10) }
    pub fn coded() -> (Vec<usize>, u32) { let mut v = vec![1, 2]; v.extend([4; 11]); (v, 2) }
    pub fn d(&self) -> usize { self.hs.len() }
    pub fn t(&self) -> usize { self.prof.len() }
    /// b_j, with b_0 = 1
    pub fn b(&self, j: usize) -> usize { if j == 0 { 1 } else { self.prof[j - 1] } }
    pub fn wd(&self, j: usize) -> usize { 4 * self.b(j - 1) }
    pub fn sel(&self, k: usize) -> usize { (self.hs[k] as usize + 1) / 2 }
    /// index bits of segments k..d
    pub fn below(&self, k: usize) -> u32 { self.hs[k..].iter().sum() }
    pub fn link_bits(&self) -> u32 { self.g + (1..=self.t()).map(|j| self.b(j) as u32 * self.wd(j).trailing_zeros()).sum::<u32>() }
    pub fn ok(&self) -> bool { (1..31).contains(&self.d()) && self.below(0) <= 87 && self.hs.iter().all(|h| (1..=24).contains(h)) && self.link_bits() <= 256
        && (1..=self.t()).all(|j| self.b(j) < self.wd(j) && (j == self.t() || [1, 2, 4].contains(&self.b(j)))) && (1..=5).contains(&self.w) && self.lp > self.w
        && self.g0 + self.below(0) + 2 * self.lp as u32 <= 256 }
    pub fn rows(&self) -> usize { 2 + self.lp + (0..self.d()).map(|k| self.sel(k) + 1 + self.prof.iter().sum::<usize>()).sum::<usize>() }
    /// -log2 of the chance that one link query gives a fixed sequence of sets
    pub fn link_sec(&self) -> f64 { self.link_bits() as f64 - self.prof.iter().map(|&b| (1..=b).map(|i| (i as f64).log2()).sum::<f64>()).sum::<f64>() }
    /// Firmware constant: hash of the whole parameter set.
    pub fn id(&self) -> Dg { let mut s = [1, 0, 0, 0]; let mut v = vec![self.d() as u64, self.t() as u64, self.g as u64, self.w as u64, self.lp as u64, self.g0 as u64, self.n as u64];
        v.extend(self.hs.iter().map(|&x| x as u64)); v.extend(self.prof.iter().map(|&x| x as u64));
        uncounted(|| for c in v.chunks(8) { let mut b = [0; 8]; b[..c.len()].copy_from_slice(c); s = h(tw(T_KDF, 0, 0), &s, &b); }); s }
}
/// tweak = tag 4 | segment 5 | layer 8 | position 10 | index high 31; key = x 136 | index low 56 | pid 64
#[inline] pub fn node(p: &Params, pid: u64, k: usize, layer: usize, pos: usize, idx: u128, x: &Sec, b: &Blk) -> Dg { let idx = if p.noidx { 0 } else { idx };
    h(T_NODE << 54 | (k as u64) << 49 | (layer as u64) << 41 | (pos as u64) << 31 | (idx >> 56) as u64, &[x[0], x[1], x[2] & 255 | (idx as u64) << 8, pid], b) }
#[inline] pub fn lab(p: &Params, o: &Dg) -> Label { if p.n == 128 { [o[0], o[1]] } else { [o[0] & ((1 << p.n) - 1), 0] } }
/// Positions opened per ladder layer, whether the g bits are zero, whether positions are distinct.
pub fn link(p: &Params, y: &Dg) -> (Vec<Vec<usize>>, bool, bool) { let mut at = p.g; let mut dis = true;
    let v = (1..=p.t()).map(|j| { let n = p.wd(j).trailing_zeros(); let mut seen = 0u32;
        (0..p.b(j)).map(|_| { let e = bits(y, at, n) as usize; at += n; dis &= seen >> e & 1 == 0; seen |= 1 << e; e }).collect() }).collect();
    (v, y[0] & ((1 << p.g) - 1) == 0, dis) }
pub fn link_ok(p: &Params, y: &Dg) -> bool { y[0] & ((1 << p.g) - 1) == 0 && link(p, y).2 }
pub fn digest(r: &Dg, ak: &Dg, m: &Dg) -> Dg { h3(tw(T_MSG, 0, 0), r, ak, m) }
pub fn index(p: &Params, d: &Dg) -> u128 { bits(d, p.g0, p.below(0)) }
/// Bottom digit j = 1..lp, and window of layer j (newest digit lowest).
pub fn digit(p: &Params, d: &Dg, j: usize) -> usize { bits(d, p.g0 + p.below(0) + 2 * (j as u32 - 1), 2) as usize }
pub fn win(p: &Params, d: &Dg, j: usize) -> usize { (0..j.min(p.w)).map(|k| digit(p, d, j - k) << (2 * k)).sum() }

/// One upper segment of the witness. labs[j-1] = all labels of ladder layer j; xs[j-1] = secrets in digit order.
#[derive(Clone, Default, PartialEq, Debug)] pub struct Seg { pub sel: Vec<(Sec, Blk)>, pub x0: Sec, pub labs: Vec<Vec<Label>>, pub xs: Vec<Vec<Sec>> }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Sig { pub r: Dg, pub segs: Vec<Seg>, pub bot: Vec<(Sec, Blk)> }
/// A check removed from the verifier (mutation testing). Row(segment, layer, rank).
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Skip { None, Param, G0, G, Distinct, Row(usize, usize, usize) }
pub fn verify(p: &Params, ak: &Dg, m: &Dg, s: &Sig) -> bool { verify_mut(p, ak, m, s, Skip::None) }
pub fn verify_mut(p: &Params, ak: &Dg, m: &Dg, s: &Sig, skip: Skip) -> bool {
    if s.bot.len() != p.lp + 1 || s.segs.len() != p.d() || s.segs.iter().enumerate().any(|(k, g)| g.sel.len() != p.sel(k) || g.labs.len() != p.t() || g.xs.len() != p.t()
        || (1..=p.t()).any(|j| g.labs[j - 1].len() != p.wd(j) || g.xs[j - 1].len() != p.b(j))) { return false; }
    let (pid, d) = (ak[2], digest(&s.r, ak, m)); let idx = index(p, &d);
    let mut ok = (ak[3] == p.id()[0] || skip == Skip::Param) && (bits(&d, 0, p.g0) == 0 || skip == Skip::G0);
    for j in 1..=p.lp { ok &= lab(p, &node(p, pid, p.d(), j, win(p, &d, j), idx, &s.bot[j].0, &s.bot[j].1)) == slot(&s.bot[j - 1].1, digit(p, &d, j)) || skip == Skip::Row(p.d(), j, 0); }
    let mut y = node(p, pid, p.d(), 0, 0, idx, &s.bot[0].0, &s.bot[0].1);
    for k in (0..p.d()).rev() { let (g, at, n) = (&s.segs[k], idx >> p.below(k + 1), p.sel(k)); let (e, z, dis) = link(p, &y);
        ok &= (z || skip == Skip::G) && (dis || skip == Skip::Distinct);
        for j in 1..=p.t() { let c = Code::new(if j < p.t() { &g.labs[j] } else { &[] });
            for (i, &e) in e[j - 1].iter().enumerate() { ok &= lab(p, &node(p, pid, k, n + j, e, at, &g.xs[j - 1][i], &c.at(e))) == g.labs[j - 1][e] || skip == Skip::Row(k, n + j, i); } }
        y = node(p, pid, k, n, 0, at, &g.x0, &blk(&g.labs[0]));
        for j in (0..n).rev() { let (c, a) = sel_step(p, k, at, j); ok &= lab(p, &y) == slot(&g.sel[j].1, c) || skip == Skip::Row(k, j + 1, 0);
            y = node(p, pid, k, j, 0, a, &g.sel[j].0, &g.sel[j].1); } }
    ok && (lab(p, &y) == [ak[0], ak[1]] || skip == Skip::Row(0, 0, 0)) }
/// Slot taken at selector layer j on the way to instance 'at', and the address of that selector node. An odd height makes layer 0 binary.
pub fn sel_step(p: &Params, k: usize, at: u128, j: usize) -> (usize, u128) { let lo = 2 * (p.sel(k) - 1 - j) as u32; let hi = (lo + 2).min(p.hs[k]);
    ((at >> lo) as usize & ((1 << (hi - lo)) - 1), at >> hi) }

struct Prf { k: Dg, c: u64, buf: [u8; 80], at: usize, end: usize }
impl Prf { fn new(k: Dg) -> Prf { Prf { k, c: 0, buf: [0; 80], at: 0, end: 0 } }
    fn next(&mut self) -> Sec { if self.end - self.at < 17 { let r = self.end - self.at; self.buf.copy_within(self.at..self.end, 0); let o = xof(tw(T_PRF, 0, self.c), &self.k, &C); self.c += 1;
            for i in 0..8 { self.buf[r + 8 * i..r + 8 * i + 8].copy_from_slice(&o[i].to_le_bytes()); } self.at = 0; self.end = r + 64; }
        let s = &self.buf[self.at..]; self.at += 17; [u64::from_le_bytes(s[..8].try_into().unwrap()), u64::from_le_bytes(s[8..16].try_into().unwrap()), s[16] as u64] } }
struct Out(Vec<u8>);
impl Out { fn put(&mut self, w: &[u64], n: usize) { for i in 0..n { self.0.push((w[i / 8] >> (8 * (i % 8))) as u8); } } }

/// Test hooks: a fault XORed into the first block of segment .0; skip the first .1 valid counters of segment .0.
#[derive(Clone, Copy, Default)] pub struct Opt { pub fault: Option<(usize, u64)>, pub nth: Option<(usize, u32)> }
/// Holds functions of the seed only.
pub struct Device { pub p: Params, top: Dg, kr: Dg, km: Dg, pub pid: u64 }
impl Device {
    pub fn new(sk: &Dg, account: u64, p: &Params) -> Device { let c = cat(&p.id(), &[account, 0, 0, 0]);
        let a = xof(tw(T_KDF, 1, 0), sk, &c); let b = xof(tw(T_KDF, 2, 0), sk, &c);
        Device { p: p.clone(), top: a[..4].try_into().unwrap(), kr: a[4..].try_into().unwrap(), km: b[..4].try_into().unwrap(), pid: b[4] } }
    /// Tree key -> (secret-stream key of instance i, key of the tree below it)
    fn split(k: &Dg, i: u128) -> (Dg, Dg) { let o = xof(tw(T_KDF, 3, i as u64), k, &C); (o[..4].try_into().unwrap(), o[4..].try_into().unwrap()) }
    fn local(&self, k: usize, at: u128) -> u128 { at & ((1 << self.p.hs[k]) - 1) }
    /// keys of segments 0..=d on the path to index idx
    fn keys(&self, idx: u128) -> Vec<Dg> { let mut v = vec![self.top]; for j in 0..self.p.d() { v.push(Self::split(&v[j], self.local(j, idx >> self.p.below(j + 1))).1); } v }
    fn ladder(&self, k: usize, key: &Dg, at: u128, mut open: Option<(&Dg, &mut Out)>) -> Label { let p = &self.p; let n = p.sel(k);
        let mut prf = Prf::new(Self::split(key, self.local(k, at)).0); let mut l = [[0; 2]; 16]; let e = open.as_ref().map(|o| link(p, o.0).0);
        for j in (1..=p.t()).rev() { let c = Code::new(&l[..if j < p.t() { p.wd(j + 1) } else { 0 }]);
            for i in 0..p.wd(j) { let x = prf.next(); l[i] = lab(p, &node(p, self.pid, k, n + j, i, at, &x, &c.at(i)));
                if let Some((_, o)) = open.as_mut() { if e.as_ref().unwrap()[j - 1].contains(&i) { o.put(&x, 17) } else { o.put(&l[i], 16) } } } }
        lab(p, &node(p, self.pid, k, n, 0, at, &[0; 3], &blk(&l[..4]))) }
    /// First block of tree (k, pre). Emits the opening of one instance and its siblings in computation order.
    fn tree(&self, k: usize, key: &Dg, pre: u128, mut open: Option<(u128, &Dg, &mut Out)>, mut leaf: impl FnMut(Label)) -> Blk { let p = &self.p; let n = p.sel(k); let mut st = [C; 12];
        for i in 0..1u128 << p.hs[k] { let at = pre << p.hs[k] | i;
            let mut l = self.ladder(k, key, at, open.as_mut().filter(|o| o.0 == at).map(|o| (o.1, &mut *o.2))); leaf(l);
            for j in (0..n).rev() { let (c, a) = sel_step(p, k, at, j); st[j][2 * c] = l[0]; st[j][2 * c + 1] = l[1];
                if (i + 1) & ((1 << (2 * (n - j) as u32).min(p.hs[k])) - 1) != 0 { break; }
                if let Some((t, _, o)) = open.as_mut() { let (tc, ta) = sel_step(p, k, *t, j); if ta == a { for s in 0..=c { if s != tc { o.put(&slot(&st[j], s), 16); } } } }
                if j > 0 { l = lab(p, &node(p, self.pid, k, j, 0, a, &[0; 3], &st[j])); } } }
        st[0] }
    fn bottom(&self, key: &Dg, idx: u128, d: &Dg, o: &mut Out) -> Blk { let p = &self.p; let w = p.w; let mut ram = vec![[0u64; 2]; 1 << 2 * w]; let mut b = C;
        let pos = |i: usize, v: usize| -> usize { (0..i.min(w)).map(|k| (v >> (2 * k) & 3) << (2 * ((i - k - 1) % w))).sum() };
        for i in (0..=p.lp).rev() { let sh = 2 * (i % w); let want = win(p, d, i);
            let mut prf = Prf::new(if i > 0 { h(tw(T_KDF, 4, i as u64), key, &C) } else { Z });
            for s in 0..1usize << 2 * i.min(w) { let v = if i < w { s } else { s >> 2 | (s & 3) << (2 * (w - 1)) }; let at = pos(i, v);
                if i < p.lp && (i < w || s & 3 == 0) { let base = at & !(3 << sh); b = blk(&[ram[base], ram[base | 1 << sh], ram[base | 2 << sh], ram[base | 3 << sh]]); }
                let x = if i > 0 { prf.next() } else { [0; 3] };
                if want == v { if i < p.lp { for c in 0..4 { if c != digit(p, d, i + 1) { o.put(&slot(&b, c), 16); } } } if i > 0 { o.put(&x, 17); } }
                if i > 0 { ram[at] = lab(p, &node(p, self.pid, p.d(), i, v, idx, &x, &b)); } } }
        b }
    fn grind(&self, k: usize, pre: u128, b: &Blk, mut skip: u32) -> (u64, Dg) { for c in 0.. { let y = node(&self.p, self.pid, k, 0, 0, pre, &[c, 0, 0], b);
        if link_ok(&self.p, &y) { if skip == 0 { return (c, y); } skip -= 1; } } unreachable!() }
    fn tau(&self, ak: &Dg) -> Dg { kdf(&self.km, 5, ak, ak) }
    /// (ak, token, instance labels of the top tree). All public to the host.
    pub fn gen(&self) -> (Dg, Dg, Vec<Label>) { let mut c = vec![]; let b = self.tree(0, &self.top, 0, None, |l| c.push(l));
        let r = lab(&self.p, &node(&self.p, self.pid, 0, 0, 0, 0, &[0; 3], &b)); let ak = [r[0], r[1], self.pid, self.p.id()[0]]; (ak, self.tau(&ak), c) }
    pub fn run(&self, ak: &Dg, tau: &Dg, m: &Dg, o: Opt) -> Option<Vec<u8>> { (self.tau(ak) == *tau).then(|| self.run_r(&grind0(&self.p, &kdf(&self.kr, 6, ak, m), ak, m), ak, m, o)) }
    /// Not a device call: public so that tests can show why R must not be the host's and so that forgers can build subtrees.
    pub fn run_r(&self, r: &Dg, ak: &Dg, m: &Dg, o: Opt) -> Vec<u8> { let p = &self.p; let d = uncounted(|| digest(r, ak, m)); let idx = index(p, &d);
        let ks = self.keys(idx); let mut out = Out(vec![]); out.put(r, 32); let mut y = Z;
        for k in (1..=p.d()).rev() { let pre = idx >> p.below(k);
            let mut b = if k == p.d() { self.bottom(&ks[k], idx, &d, &mut out) } else { self.tree(k, &ks[k], pre, Some((idx >> p.below(k + 1), &y, &mut out)), |_| ()) };
            if let Some((f, v)) = o.fault { if f == k { b[0] ^= v; } }
            let c = self.grind(k, pre, &b, o.nth.filter(|x| x.0 == k).map_or(0, |x| x.1)); out.put(&[c.0], 4); y = c.1; }
        self.ladder(0, &ks[0], idx >> p.below(1), Some((&y, &mut out))); out.0 }
}
pub fn grind0(p: &Params, r: &Dg, ak: &Dg, m: &Dg) -> Dg { let mut r = *r; r[3] &= !0 << 32; loop { if digest(&r, ak, m)[0] & ((1 << p.g0) - 1) == 0 { return r; } r[3] += 1; } }

struct Rd<'a>(&'a [u8]);
impl Rd<'_> { fn get(&mut self, n: usize) -> Dg { let mut o = Z; for i in 0..n { o[i / 8] |= (self.0[i] as u64) << (8 * (i % 8)); } self.0 = &self.0[n..]; o }
    fn l(&mut self) -> Label { let o = self.get(16); [o[0], o[1]] } fn x(&mut self) -> Sec { let o = self.get(17); [o[0], o[1], o[2]] }
    fn blk(&mut self, n: usize, c: usize, l: Label) -> Blk { let mut v: [Label; 4] = core::array::from_fn(|s| slot(&C, s)); for s in 0..n { v[s] = if s == c { l } else { self.l() }; } blk(&v) } }
/// Host: rebuild a ladder opening; returns the segment (no selector rows) and the instance label.
fn read_ladder(p: &Params, pid: u64, k: usize, at: u128, y: &Dg, r: &mut Rd) -> (Seg, Label) { let e = link(p, y).0; let n = p.sel(k);
    let mut g = Seg { labs: vec![vec![]; p.t()], xs: vec![vec![]; p.t()], ..Default::default() };
    for j in (1..=p.t()).rev() { let c = Code::new(if j < p.t() { &g.labs[j] } else { &[] }); g.xs[j - 1] = vec![[0; 3]; p.b(j)];
        for i in 0..p.wd(j) { let l = if let Some(q) = e[j - 1].iter().position(|&a| a == i) { let x = r.x(); g.xs[j - 1][q] = x; lab(p, &node(p, pid, k, n + j, i, at, &x, &c.at(i))) } else { r.l() }; g.labs[j - 1].push(l); } }
    let l = lab(p, &node(p, pid, k, n, 0, at, &[0; 3], &blk(&g.labs[0]))); (g, l) }
/// Host: selector rows of the top tree from the cached instance labels.
fn top_rows(p: &Params, pid: u64, at: u128, leaves: &[Label]) -> Vec<(Sec, Blk)> { let n = p.sel(0); let mut cur = leaves.to_vec(); let mut rows = vec![([0; 3], C); n];
    for j in (0..n).rev() { while cur.len() < 4 { cur.push(slot(&C, cur.len())); } rows[j].1 = blk(&cur[4 * sel_step(p, 0, at, j).1 as usize..][..4]);
        cur = cur.chunks(4).enumerate().map(|(i, c)| lab(p, &node(p, pid, 0, j, 0, i as u128, &[0; 3], &blk(c)))).collect(); } rows }
/// Host: expand a stream (selector rows of the top tree are left empty). 'fault' repeats a known fault so that faulty streams parse.
fn expand(p: &Params, ak: &Dg, m: &Dg, s: &[u8], fault: Option<(usize, u64)>) -> Sig { let mut r = Rd(s); let pid = ak[2]; let rr = r.get(32); let d = digest(&rr, ak, m); let idx = index(p, &d);
    let mut bot = vec![([0; 3], C); p.lp + 1]; let mut l = [0; 2]; let f = |k| fault.filter(|f| f.0 == k).map_or(0, |f| f.1);
    for i in (0..=p.lp).rev() { if i < p.lp { bot[i].1 = r.blk(4, digit(p, &d, i + 1), l); } if i > 0 { bot[i].0 = r.x(); l = lab(p, &node(p, pid, p.d(), i, win(p, &d, i), idx, &bot[i].0, &bot[i].1)); } }
    bot[0].0[0] = r.get(4)[0]; bot[0].1[0] ^= f(p.d()); let mut y = node(p, pid, p.d(), 0, 0, idx, &bot[0].0, &bot[0].1); let mut segs = vec![Seg::default(); p.d()];
    for k in (0..p.d()).rev() { let at = idx >> p.below(k + 1); let (mut g, mut l) = read_ladder(p, pid, k, at, &y, &mut r);
        if k > 0 { let n = p.sel(k); g.sel = vec![([0; 3], C); n];
            for j in (0..n).rev() { let (c, a) = sel_step(p, k, at, j); g.sel[j].1 = r.blk(1 << p.hs[k].saturating_sub(2 * (n - 1 - j) as u32).min(2), c, l);
                if j == 0 { g.sel[0].0[0] = r.get(4)[0]; g.sel[0].1[0] ^= f(k); } y = node(p, pid, k, j, 0, a, &g.sel[j].0, &g.sel[j].1); l = lab(p, &y); } }
        segs[k] = g; }
    assert!(r.0.is_empty()); Sig { r: rr, segs, bot } }
/// Key with its host-side data.
pub struct Key { pub dev: Device, pub ak: Dg, pub tau: Dg, pub cache: Vec<Label> }
impl Key { pub fn new(sk: &Dg, p: &Params) -> Key { let dev = Device::new(sk, 0, p); let (ak, tau, cache) = dev.gen(); Key { dev, ak, tau, cache } }
    pub fn finish(&self, m: &Dg, out: &[u8], fault: Option<(usize, u64)>) -> Sig { let p = &self.dev.p; let mut s = expand(p, &self.ak, m, out, fault);
        s.segs[0].sel = top_rows(p, self.ak[2], index(p, &digest(&s.r, &self.ak, m)) >> p.below(1), &self.cache); s }
    pub fn sign_opt(&self, m: &Dg, o: Opt) -> Sig { self.finish(m, &self.dev.run(&self.ak, &self.tau, m, o).unwrap(), o.fault) }
    pub fn sign(&self, m: &Dg) -> Sig { self.sign_opt(m, Opt::default()) } }
