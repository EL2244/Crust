//! Two-pass signer and verifier for 2^64 messages: skip or coded ladders, signatures released only after the user's approval.
use crate::hash::*; use crate::{kmul, kinv, Code, bits, blk, slot, Label, Sec}; use core::cell::Cell;
/// Fixed block (SHA-512 IV): padding, labels past N, last layer, PRF input.
pub const C: Blk = [0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179];
pub const SPEC: &str = "pq-ladder";
pub type Row = (Sec, Blk);
#[derive(Clone, Debug, PartialEq)] pub struct Set { pub hs: Vec<u32>, pub w: usize, pub lp: usize, pub g0: u32, pub v: usize, pub n: usize, pub g: u32, /** empty: skip ladder */ pub prof: Vec<usize>, /** key type: 1 direct, 2 chain */ pub ty: u64 }
impl Set { pub fn skip(hs: &[u32], w: usize, lp: usize, g0: u32) -> Set { Set { hs: hs.to_vec(), w, lp, g0, v: 60, n: 146, g: 8, prof: vec![], ty: 1 }.ck() }
    pub fn coded(hs: &[u32], w: usize, lp: usize, g0: u32) -> Set { let mut p = vec![1, 2]; p.extend([4; 11]); Set { hs: hs.to_vec(), w, lp, g0, v: 47, n: 176, g: 2, prof: p, ty: 1 }.ck() }
    /// uncoded ladder (every b_j = 1), whose node e of layer j has the number 4j + e
    pub fn uncoded(hs: &[u32], w: usize, lp: usize, g0: u32) -> Set { Set { hs: hs.to_vec(), w, lp, g0, v: 59, n: 236, g: 10, prof: vec![1; 59], ty: 1 }.ck() }
    /// bits of the digit in a node number
    pub fn nb(&self) -> usize { if self.prof.len() > 15 { 2 } else { 4 } }
    pub fn sel(&self, k: usize) -> usize { (self.hs[k] as usize + 1) / 2 }
    pub fn wd(&self, j: usize) -> usize { if j == 1 { 4 } else { 4 * self.prof[j - 2] } }
    /// value that ladder row i (>= 1) is compared with; repeated points give coefficient 0
    pub fn expect(&self, e: &[usize], lad: &[Row], i: usize) -> Label { if self.prof.is_empty() { return slot(&lad[i - 1].1, e[i] - e[i - 1] - 1); }
        if self.nb() == 2 { return slot(&lad[i - 1].1, e[i] & 3); }
        let par: Vec<usize> = (0..i).filter(|&q| e[q] >> 4 == (e[i] >> 4) - 1).collect(); let be = 16 + (e[i] as u64 >> 2 & 3); let mut o = [0; 2];
        for &a in &par { let (mut nu, mut de) = (1, 1); for &b in &par { if a != b { nu = kmul(nu, be ^ (e[b] & 15) as u64); de = kmul(de, ((e[a] ^ e[b]) & 15) as u64); } }
            let l = kmul(kinv(de), nu); let z = slot(&lad[a].1, e[i] & 3); o[0] ^= kmul(z[0], l); o[1] ^= kmul(z[1], l); } o }
    pub fn shape(&self, e: &[usize]) -> bool { if self.prof.is_empty() { e[self.v] <= self.n } else { (1..e.len()).all(|i| !e[..i].contains(&e[i])) } }
    /// Walks all nodes bottom-up; f gets (node, block) and returns the label.
    pub fn build(&self, mut f: impl FnMut(usize, &Blk) -> Label) -> Label { let mut b = C;
        if self.prof.is_empty() { for p in (0..=self.n).rev() { let l = f(p, &b); b.copy_within(0..6, 2); b[0] = l[0]; b[1] = l[1]; } return slot(&b, 0); }
        let (t, mut l) = (self.prof.len(), [[0; 2]; 16]);
        for j in (1..=t).rev() { let c = Code::new(&l[..if j < t { self.wd(j + 1) } else { 0 }]); for i in 0..self.wd(j) { l[i] = f(j << self.nb() | i, &if j < t { c.at(i) } else { C }); } } f(0, &blk(&l[..4])) }
    pub fn ck(self) -> Set { assert!(self.below(0) + 2 * self.w as u32 <= 78 && self.below(0) <= 72 && self.d() < 16 && self.n < 252 && self.lp < 128 && self.g0 + self.below(0) + 2 * self.lp as u32 <= 256 && (self.prof.len() < 16 || self.prof.len() < 64 && self.prof.iter().all(|&b| b == 1))
        && self.hs.iter().enumerate().all(|(k, &h)| (1..=12).contains(&h) && k < 16)); self }
    pub fn d(&self) -> usize { self.hs.len() }
    pub fn below(&self, k: usize) -> u32 { self.hs[k..].iter().sum() }
    pub fn rows(&self) -> usize { 2 + self.lp + (0..self.d()).map(|k| self.sel(k) + 1 + self.v).sum::<usize>() }
    /// hash of the structure read: 64 bytes = text(16)|v n g w L' g0 d T|0(8)|heights(16)|profile(16), then C
    pub fn id(&self) -> Dg { let mut t = [0u8; 64]; t[..SPEC.len()].copy_from_slice(SPEC.as_bytes()); for (i, x) in [self.v, self.n, self.g as usize, self.w, self.lp, self.g0 as usize, self.d(), self.prof.len()].into_iter().enumerate() { t[16 + i] = x as u8; }
        for (i, x) in self.hs.iter().enumerate() { t[32 + i] = *x as u8; } for (i, x) in self.prof.iter().take(16).enumerate() { t[48 + i] = *x as u8; }
        let b: Blk = core::array::from_fn(|i| u64::from_le_bytes(t[8 * i..8 * i + 8].try_into().unwrap())); h(tw(T_KDF, 0, 1), &h(tw(T_KDF, 0, 0), &[C[0], C[1], C[2], C[3]], &b), &C) }
    pub fn word(&self) -> u64 { self.ty << 24 | uncounted(|| self.id())[0] << 32 }
    pub fn named(&self, ak: &Dg) -> bool { ak[3] >> 24 == self.word() >> 24 }
    pub fn index(&self, d: &Dg) -> u128 { bits(d, self.g0, self.below(0)) }
    pub fn digit(&self, d: &Dg, j: usize) -> usize { bits(d, self.g0 + self.below(0) + 2 * (j as u32 - 1), 2) as usize }
    pub fn win(&self, d: &Dg, j: usize) -> usize { (0..j.min(self.w)).map(|k| self.digit(d, j - k) << (2 * k)).sum() }
    /// p_0 = 0, p_1.. p_v
    pub fn pos(&self, y: &Dg) -> Vec<usize> { let mut p = vec![0]; if !self.prof.is_empty() { let mut at = self.g; for j in 1..=self.prof.len() { let n = self.wd(j).trailing_zeros(); for _ in 0..self.prof[j - 1] { p.push(j << self.nb() | bits(y, at, n) as usize); at += n; } } return p; } for i in 0..self.v { p.push(p[i] + 1 + bits(y, self.g + 2 * i as u32, 2) as usize); } p }
    pub fn valid(&self, y: &Dg) -> bool { y[0] & ((1 << self.g) - 1) == 0 && self.shape(&self.pos(y)) }
    /// slot taken at selector level j and address of that node
    pub fn step(&self, k: usize, at: u128, j: usize) -> (usize, u128) { let lo = 2 * (self.sel(k) - 1 - j) as u32; let hi = (lo + 2).min(self.hs[k]); (((at & ((1 << hi) - 1)) >> lo) as usize, at >> hi << hi) } }
thread_local! { /// Test hooks for deviating builds: XOR into the node tag; keep the head counter between levels; bits stuck at 1 in the root of the path's ladder.
    pub static TAG: Cell<u64> = const { Cell::new(0) }; pub static NORESET: Cell<bool> = const { Cell::new(false) }; pub static STUCK: Cell<u64> = const { Cell::new(0) }; }
pub type Pid = [u64; 2];
pub fn pid(ak: &Dg) -> Pid { [ak[2], ak[3] & 0xffffff] }
#[inline] fn row(t: u64, p: &Pid, i: u128, r: &Row) -> Dg { h((T_NODE ^ TAG.get()) << 54 | t | (i >> 32) as u64, &[r.0[0], r.0[1], r.0[2] & 255 | (i as u32 as u64) << 8 | p[1] << 40, p[0]], &r.1) }
/// upper: 0|seg4|node9|idx hi 40 (node = p, or 256+level); bottom: 1|layer7|window 2w, top aligned|idx hi
#[inline] pub fn up(p: &Pid, k: usize, n: usize, i: u128, r: &Row) -> Dg { row((k as u64) << 49 | (n as u64) << 40, p, i, r) }
#[inline] pub fn bo(s: &Set, p: &Pid, j: usize, w: usize, i: u128, r: &Row) -> Dg { row(1 << 53 | (j as u64) << 46 | (w as u64) << (46 - 2 * s.w), p, i, r) }
pub fn head(s: &Set, p: &Pid, k: usize, pre: u128, r: &Row) -> Dg { if k == s.d() { bo(s, p, 0, 0, pre, r) } else { up(p, k, 256, pre << s.hs[k], r) } }
pub fn lb(o: &Dg) -> Label { [o[0], o[1]] }
pub fn digest(r: &Dg, ak: &Dg, m: &Dg) -> Dg { h3(tw(T_MSG, 0, 0), r, ak, m) }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Seg { pub sel: Vec<Row>, pub lad: Vec<Row> }
#[derive(Clone, Default, PartialEq, Debug)] pub struct Sig { pub r: Dg, pub segs: Vec<Seg>, pub bot: Vec<Row> }
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Skip { None, Param, G0, G, Range, Row(usize, usize) }
pub fn verify(s: &Set, ak: &Dg, m: &Dg, g: &Sig) -> bool { g.segs.len() == s.d() && g.segs.iter().enumerate().all(|(k, x)| x.sel.len() == s.sel(k)) && lane(s, ak, m, &g.r, &g.segs, &g.bot, Skip::None) }
/// Row(k, j): j counts selector rows then ladder rows.
pub fn lane(s: &Set, ak: &Dg, m: &Dg, r: &Dg, segs: &[Seg], bot: &[Row], sk: Skip) -> bool {
    if bot.len() != s.lp + 1 || segs.iter().enumerate().any(|(k, g)| g.sel.len() != s.sel(k) || g.lad.len() != s.v + 1) { return false; }
    let (p, d) = (pid(ak), digest(r, ak, m)); let idx = s.index(&d); let mut ok = (s.named(ak) || sk == Skip::Param) && (bits(&d, 0, s.g0) == 0 || sk == Skip::G0);
    for j in 1..=s.lp { ok &= lb(&bo(s, &p, j, s.win(&d, j), idx, &bot[j])) == slot(&bot[j - 1].1, s.digit(&d, j)) || sk == Skip::Row(s.d(), j); }
    let mut y = head(s, &p, s.d(), idx, &bot[0]);
    for k in (0..s.d()).rev() { let (g, at, n) = (&segs[k], idx >> s.below(k + 1), s.sel(k)); let e = s.pos(&y); let rows = &g.sel;
        ok &= (bits(&y, 0, s.g) == 0 || sk == Skip::G) && (s.shape(&e) || sk == Skip::Range);
        for i in 1..=s.v { ok &= lb(&up(&p, k, e[i], at, &g.lad[i])) == s.expect(&e, &g.lad, i) || sk == Skip::Row(k, n + i); }
        y = up(&p, k, 0, at, &g.lad[0]);
        for j in (0..n).rev() { let (c, a) = s.step(k, at, j); ok &= lb(&y) == slot(&rows[j].1, c) || sk == Skip::Row(k, j + 1); y = up(&p, k, 256 + j, a, &rows[j]); } }
    ok && (lb(&y) == lb(ak) || sk == Skip::Row(0, 0)) }
fn name(p: &Pid, l: usize, i: u128) -> Blk { [p[0], p[1] | (l as u64) << 24, i as u64, (i >> 64) as u64, 0, C[5], C[6], C[7]] }
struct Prf { k: Dg, c: Blk, buf: [u8; 80], at: usize, end: usize }
impl Prf { fn new(k: Dg, c: Blk) -> Prf { Prf { k, c, buf: [0; 80], at: 0, end: 0 } }
    fn next(&mut self) -> Sec { if self.end - self.at < 17 { let r = self.end - self.at; self.buf.copy_within(self.at..self.end, 0); let o = xof(tw(T_PRF, 0, 0), &self.k, &self.c); self.c[4] += 1;
            for i in 0..8 { self.buf[r + 8 * i..r + 8 * i + 8].copy_from_slice(&o[i].to_le_bytes()); } self.at = 0; self.end = r + 64; }
        let s = &self.buf[self.at..]; self.at += 17; [u64::from_le_bytes(s[..8].try_into().unwrap()), u64::from_le_bytes(s[8..16].try_into().unwrap()), s[16] as u64] } }
pub const CH: usize = 512;
/// Pass 1 (want = None) emits nothing and keeps a 16-byte tag per staged chunk; pass 2 emits on a match and stops at the first mismatch.
pub struct Gate { k: Dg, buf: Vec<u8>, pub tags: Vec<Label>, want: Option<Vec<Label>>, ok: bool, pub out: Vec<u8>, /** test taps */ pub clear: Vec<u8>, pub xs: Vec<(usize, Sec)>, pub cuts: Vec<usize>, ptr: Option<(usize, Dg)> }
impl Gate { fn new(k: Dg, want: Option<Vec<Label>>) -> Gate { Gate { k, buf: vec![], tags: vec![], want, ok: true, out: vec![], clear: vec![], xs: vec![], cuts: vec![], ptr: None } }
    fn put(&mut self, w: &[u64], n: usize) { let z; let mut w = w; if let Some((c, k)) = &mut self.ptr { if *c == 0 { z = *k; w = &z; } *c = c.wrapping_sub(1); } if n == 17 { self.xs.push((self.clear.len(), [w[0], w[1], w[2]])); } for i in 0..n { if self.buf.len() == CH { self.flush(); } let b = (w[i / 8] >> (8 * (i % 8))) as u8; self.buf.push(b); self.clear.push(b); } }
    fn flush(&mut self) { let d = std::mem::take(&mut self.buf); let (mut st, j) = (self.k, self.tags.len());
        for (i, c) in d.chunks(64).enumerate() { let mut b = C; for (q, &x) in c.iter().enumerate() { b[q / 8] ^= (x as u64) << (8 * (q % 8)); } st = h(tw(T_TR, j as u64, (d.len() << 8 | i) as u64), &st, &b); }
        self.tags.push(lb(&st)); self.ok &= self.want.as_ref().and_then(|w| w.get(j)) == Some(&lb(&st)); if self.ok { self.out.extend(d); } } }
/// Test hooks. Call(i, bit): flip an output bit of the i-th compression of the pass. Dig: flip a bit of D. Sel(k, bit): flip Y after grinding. Ctr(k, n): skip n valid counters. At(k): other instance.
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Fault { None, Call(u64, u32), Dig(u32), Sel(usize, u32), Ctr(usize, u32), At(usize), /** parameter flip before / after key derivation */ Pre(u32), Post(u32), /** the i-th staged value is read from a key */ Ptr(usize) }
pub struct Keys { pub s: Set, top: Dg, pub kr: Dg, km: Dg, pub pid: Pid }
fn two(o: Blk) -> (Dg, Dg) { (o[..4].try_into().unwrap(), o[4..].try_into().unwrap()) }
impl Keys { pub fn new(seed: &Dg, path: &Dg, s: &Set, id: &Dg) -> Keys { let sk = kdf(seed, 7, id, &[path[0], path[1], path[2], s.ty]); let (top, kr) = two(xof(tw(T_KDF, 1, 0), &sk, &C)); let (km, p) = two(xof(tw(T_KDF, 2, 0), &sk, &C));
        Keys { s: s.clone(), top, kr, km, pid: [p[0], p[1] & 0xffffff] } }
    fn split(&self, k: &Dg, l: usize, at: u128) -> (Dg, Dg) { two(xof(tw(T_KDF, 3, 0), k, &name(&self.pid, l, at))) }
    pub fn keys(&self, idx: u128) -> Vec<Dg> { let mut v = vec![self.top]; for j in 0..self.s.d() { v.push(self.split(&v[j], j, idx >> self.s.below(j + 1)).1); } v }
    pub fn ladder(&self, k: usize, key: &Dg, at: u128, mut f: impl FnMut(usize, &Row, &Label)) -> Label { let mut prf = Prf::new(self.split(key, k, at).0, name(&self.pid, k, at));
        self.s.build(|p, b| { let r = (if p > 0 { prf.next() } else { [0; 3] }, *b); let l = lb(&up(&self.pid, k, p, at, &r)); f(p, &r, &l); l }) }
    fn opened(&self, k: usize, key: &Dg, at: u128, y: &Dg, o: &mut Gate) -> Label { let e = self.s.pos(y); let l = self.ladder(k, key, at, |p, r, l| if p > 0 { if e.contains(&p) { o.put(&r.0, 17) } else { o.put(l, 16) } }); [l[0] | STUCK.get(), l[1]] }
    fn tree(&self, k: usize, key: &Dg, pre: u128, mut op: Option<(u128, &Dg, &mut Gate)>, mut leaf: impl FnMut(Label)) -> Blk { let s = &self.s; let n = s.sel(k); let mut st = [C; 6];
        for i in 0..1u128 << s.hs[k] { let at = pre << s.hs[k] | i;
            let mut l = match op.as_mut() { Some((t, y, o)) if *t == at => self.opened(k, key, at, y, o), _ => self.ladder(k, key, at, |_, _, _| ()) }; leaf(l);
            for j in (0..n).rev() { let (c, a) = s.step(k, at, j); st[j][2 * c] = l[0]; st[j][2 * c + 1] = l[1];
                if (i + 1) & ((1 << (2 * (n - j) as u32).min(s.hs[k])) - 1) != 0 { break; }
                if let Some((t, _, o)) = op.as_mut() { let (tc, ta) = s.step(k, *t, j); if ta == a { for q in 0..=c { if q != tc { o.put(&slot(&st[j], q), 16); } } } }
                if j > 0 { l = lb(&up(&self.pid, k, 256 + j, a, &([0; 3], st[j]))); } } } st[0] }
    fn bottom(&self, key: &Dg, idx: u128, d: &Dg, o: &mut Gate) -> Blk { let s = &self.s; let w = s.w; let mut ram = vec![[0u64; 2]; 1 << 2 * w]; let mut b = C; let mut prf = Prf::new(*key, name(&self.pid, s.d(), idx));
        let pos = |i: usize, v: usize| -> usize { (0..i.min(w)).map(|k| (v >> (2 * k) & 3) << (2 * ((i - k - 1) % w))).sum() };
        for i in (0..=s.lp).rev() { let sh = 2 * (i % w); let want = s.win(d, i);
            for q in 0..1usize << 2 * i.min(w) { let v = if i < w { q } else { q >> 2 | (q & 3) << (2 * (w - 1)) }; let at = pos(i, v);
                if i < s.lp && (i < w || q & 3 == 0) { let a = at & !(3 << sh); b = blk(&[ram[a], ram[a | 1 << sh], ram[a | 2 << sh], ram[a | 3 << sh]]); }
                let x = if i > 0 { prf.next() } else { [0; 3] };
                if want == v { if i < s.lp { for c in 0..4 { if c != s.digit(d, i + 1) { o.put(&slot(&b, c), 16); } } } if i > 0 { o.put(&x, 17); } }
                if i > 0 { ram[at] = lb(&bo(s, &self.pid, i, v, idx, &(x, b))); } } } b }
    fn tau(&self, ak: &Dg) -> Dg { kdf(&self.km, 5, ak, ak) }
    /// cache (ladder roots), ak, token: staged under the same tag rule
    pub fn gen(&self, want: Option<Vec<Label>>, f: Fault) -> Gate { let mut o = Gate::new(h(tw(T_KDF, 4, 0), &self.km, &C), want); if let Fault::Ptr(i) = f { o.ptr = Some((i, self.top)); }
        let b = self.tree(0, &self.top, 0, None, |l| o.put(&l, 16)); let r = head(&self.s, &self.pid, 0, 0, &([0; 3], b));
        let ak = [r[0], r[1], self.pid[0], self.pid[1] | self.s.word()]; o.put(&ak, 32); o.put(&self.tau(&ak), 32); o.flush(); o }
    /// One pass; no token check (forgers use it with a foreign ak).
    pub fn pass(&self, ak: &Dg, m: &Dg, want: Option<Vec<Label>>, stop: usize, f: Fault) -> Gate { let s = &self.s; let (mut r, ke) = two(xof(tw(T_KDF, 6, 0), &self.kr, &cat(ak, m))); r[3] &= !0 << 32;
        let mut d = loop { let d = digest(&r, ak, m); if bits(&d, 0, s.g0) == 0 { break d; } r[3] += 1; }; if let Fault::Dig(b) = f { d[b as usize / 64] ^= 1 << (b % 64); }
        let idx = s.index(&d); let ks = self.keys(idx); let mut o = Gate::new(kdf(&ke, 8, &d, &r), want); if let Fault::Ptr(i) = f { o.ptr = Some((i, self.top)); } o.put(&r, 32); let (mut y, mut c) = (Z, 0);
        let at = |k: usize| idx >> s.below(k + 1) ^ (f == Fault::At(k)) as u128;
        for k in (stop + 1..=s.d()).rev() { let pre = idx >> s.below(k);
            let b = if k == s.d() { self.bottom(&ks[k], idx, &d, &mut o) } else { self.tree(k, &ks[k], pre, Some((at(k), &y, &mut o)), |_| ()) };
            let mut skip = match f { Fault::Ctr(a, n) if a == k => n, _ => 0 }; if !NORESET.get() { c = 0; }
            y = loop { let y = head(s, &self.pid, k, pre, &([c, 0, 0], b)); if s.valid(&y) { if skip == 0 { break y; } skip -= 1; } c += 1; };
            if let Fault::Sel(a, b) = f { if a == k { y[b as usize / 64] ^= 1 << (b % 64); } } o.k = kdf(&o.k, 9, &y, &[at(k - 1) as u64, (at(k - 1) >> 64) as u64, C[0], C[1]]); o.put(&[c], 4); o.cuts.push(o.clear.len()); }
        self.opened(stop, &ks[stop], at(stop), &y, &mut o); o.flush(); o } }
fn with<T>(f: Fault, g: impl FnOnce() -> T) -> T { if let Fault::Call(i, b) = f { arm(Some((i, b))); } let r = g(); arm(None); r }
/// The device: seed, derivation path (three words read; the key type comes from the set) and a firmware set. Every pass re-derives all keys.
pub struct Device { pub seed: Dg, pub path: Dg, pub s: Set, /** test weakening: sk hashes the stored set, not the one read */ pub stored: bool }
pub const NP: u32 = 13;
pub fn flip(s: &Set, i: u32) -> Set { let mut t = s.clone(); let d = t.d() - 1; match i { 0..=4 => t.lp ^= 1 << i, 5 => t.w ^= 1, 12 => t.ty ^= 2, 6 => t.g ^= 1, 7 => t.g0 ^= 1, 8 => t.hs[d] ^= 2, 9 => t.hs[1] ^= 2, 10 => if t.prof.is_empty() { t.n ^= 1 } else { *t.prof.last_mut().unwrap() ^= 1 }, _ => if t.prof.is_empty() { t.v ^= 1 } else { t.prof.pop(); } } t }
impl Device { /// reload: read parameters, derive every key from the seed and the structure read
    pub fn load(&self, f: Fault) -> Keys { let s = if let Fault::Pre(i) = f { flip(&self.s, i) } else { self.s.clone() }; let mut k = Keys::new(&self.seed, &self.path, &s, &if self.stored { self.s.id() } else { s.id() }); if let Fault::Post(i) = f { k.s = flip(&s, i); } k }
    pub fn k(&self) -> Keys { self.load(Fault::None) }
    pub fn gen(&self, f: [Fault; 2]) -> Gate { let a = with(f[0], || self.load(f[0]).gen(None, f[0])); with(f[1], || self.load(f[1]).gen(Some(a.tags), f[1])) }
    pub fn own(&self, ak: &Dg, tau: &Dg) -> bool { self.k().tau(ak) == *tau }
    /// One pass: reload, recompute m from the displayed data, check the token (None skips it: tests).
    pub fn one(&self, ak: &Dg, tau: Option<&Dg>, m: &dyn Fn() -> Dg, stop: usize, w: Option<Vec<Label>>, f: Fault) -> Option<Gate> { with(f, || { let (k, m) = (self.load(f), m()); tau.is_none_or(|t| k.tau(ak) == *t).then(|| k.pass(ak, &m, w, stop, f)) }) }
    /// Signing runs only after the user's approval (press).
    pub fn session(&self, ak: &Dg, tau: Option<&Dg>, m: &dyn Fn() -> Dg, stop: usize, press: bool, f: [Fault; 2]) -> Option<Gate> { if !press { return None; } let a = self.one(ak, tau, m, stop, None, f[0])?; self.one(ak, tau, m, stop, Some(a.tags), f[1]) } }
pub struct Rd<'a>(pub &'a [u8]);
impl Rd<'_> { fn get(&mut self, n: usize) -> Dg { let mut o = Z; for i in 0..n { o[i / 8] |= (self.0[i] as u64) << (8 * (i % 8)); } self.0 = &self.0[n..]; o }
    fn l(&mut self) -> Label { lb(&self.get(16)) } fn x(&mut self) -> Sec { let o = self.get(17); [o[0], o[1], o[2]] }
    fn blk(&mut self, n: usize, c: usize, l: Label) -> Blk { let mut b = C; for q in 0..n { let z = if q == c { l } else { self.l() }; b[2 * q] = z[0]; b[2 * q + 1] = z[1]; } b } }
pub fn expand(s: &Set, ak: &Dg, m: &Dg, cl: &[u8], cache: &[Label]) -> Sig { expand_p(s, ak, &pid(ak), m, cl, cache) }
pub fn expand_p(s: &Set, ak: &Dg, p: &Pid, m: &Dg, cl: &[u8], cache: &[Label]) -> Sig { let mut r = Rd(cl); let p = *p; let rr = r.get(32); let d = digest(&rr, ak, m); let idx = s.index(&d);
    let mut bot = vec![([0; 3], C); s.lp + 1]; let mut l = [0; 2];
    for i in (0..=s.lp).rev() { if i < s.lp { bot[i].1 = r.blk(4, s.digit(&d, i + 1), l); } if i > 0 { bot[i].0 = r.x(); l = lb(&bo(s, &p, i, s.win(&d, i), idx, &bot[i])); } }
    bot[0].0[0] = r.get(4)[0]; let mut y = head(s, &p, s.d(), idx, &bot[0]); let mut segs = vec![Seg::default(); s.d()];
    for k in (0..s.d()).rev() { let at = idx >> s.below(k + 1); let e = s.pos(&y); let n = s.sel(k); let g = &mut segs[k];
        g.lad = vec![([0; 3], C); e.len()];
        l = s.build(|q, b| if let Some(i) = e.iter().position(|&a| a == q) { g.lad[i] = (if q > 0 { r.x() } else { [0; 3] }, *b); lb(&up(&p, k, q, at, &g.lad[i])) } else { r.l() }); g.sel = vec![([0; 3], C); n]; let mut cur = cache.to_vec();
        for j in (0..n).rev() { let (c, a) = s.step(k, at, j); let lo = 2 * (n - 1 - j) as u32; let ar = 1usize << s.hs[k].saturating_sub(lo).min(2);
            if k > 0 { g.sel[j].1 = r.blk(ar, c, l); if j == 0 { g.sel[0].0[0] = r.get(4)[0]; } y = up(&p, k, 256 + j, a, &g.sel[j]); l = lb(&y); }
            else { let hi = (lo + 2).min(s.hs[0]); cur = cur.chunks(ar).enumerate().map(|(i, c)| { let mut b = C; b[..2 * ar].copy_from_slice(&c.concat()); let ad = (i as u128) << hi; if ad == a { g.sel[j].1 = b; } lb(&up(&p, 0, 256 + j, ad, &([0; 3], b))) }).collect(); } } }
    assert!(r.0.is_empty()); Sig { r: rr, segs, bot } }
pub struct Key { pub dev: Device, pub ak: Dg, pub tau: Dg, pub cache: Vec<Label> }
pub const NF: [Fault; 2] = [Fault::None; 2];
impl Key { pub fn new(seed: u64, s: &Set) -> Key { let dev = Device { seed: [seed, 7, 7, 7], path: [1, 0, 0, 1], s: s.clone(), stored: false }; let o = dev.gen(NF).out; let mut r = Rd(&o); let cache = (0..1 << s.hs[0]).map(|_| r.l()).collect(); let (ak, tau) = (r.get(32), r.get(32)); Key { dev, ak, tau, cache } }
    pub fn sign_f(&self, m: &Dg, f: [Fault; 2]) -> Sig { let o = self.dev.session(&self.ak, Some(&self.tau), &|| *m, 0, true, f).unwrap(); expand(&self.dev.s, &self.ak, m, &o.out, &self.cache) }
    pub fn sign(&self, m: &Dg) -> Sig { self.sign_f(m, NF) } }
#[path = "guarded.rs"] pub mod guarded;
#[cfg(test)] #[path = "builds.rs"] mod builds;
