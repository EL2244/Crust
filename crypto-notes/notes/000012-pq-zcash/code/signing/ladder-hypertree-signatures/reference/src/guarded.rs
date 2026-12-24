//! The signer with every defense of Section H: approval, a recorded request, the fingerprint in par, a gate with its own key, whole items and padding.
//! It also builds shared roots. Without them its keys and replies are those of the verifier in signer.
use super::*;

/// A parameter set, with shared roots on the levels below the top that have odd height at least 3, if b_1 = 1.
#[derive(Clone, Debug, PartialEq)]
pub struct Scheme { pub s: Set, pub share: bool }
impl Scheme {
    pub fn shared(&self, k: usize) -> u32 { (self.share && self.s.prof.first() == Some(&1) && k > 0 && self.s.hs[k] >= 3 && self.s.hs[k] % 2 == 1) as u32 }
    pub fn sel(&self, k: usize) -> usize { (self.s.hs[k] - self.shared(k) + 1) as usize / 2 }
    pub fn rows(&self) -> usize { 2 + self.s.lp + (0..self.s.d()).map(|k| self.sel(k) + 1 + self.s.v).sum::<usize>() }
    /// With a shared root, the low bit of the first digit is one more zero bit.
    pub fn valid(&self, k: usize, y: &Dg) -> bool { self.s.valid(y) && (self.shared(k) == 0 || bits(y, self.s.g, 1) == 0) }
    /// Node numbers for ladder at of level k. Under a shared root, a node of layer 1 is numbered by its slot in the root.
    pub fn pos(&self, k: usize, at: u128, y: &Dg) -> Vec<usize> { let mut e = self.s.pos(y);
        if self.shared(k) == 1 { e[1] = 1 << self.s.nb() | 2 * (at & 1) as usize | (e[1] >> 1 & 1); } e }
    fn owns(&self, k: usize, at: u128, p: usize) -> bool { self.shared(k) == 0 || p >> self.s.nb() != 1 || (p >> 1 & 1) as u128 == at & 1 }
    fn root(&self, k: usize, at: u128) -> u128 { at >> self.shared(k) << self.shared(k) }
    /// Slot taken at selector depth j, the address of that node, and its number of children.
    fn step(&self, k: usize, at: u128, j: usize) -> (usize, u128, usize) { let lo = 2 * (self.sel(k) - 1 - j) as u32 + self.shared(k); let hi = (lo + 2).min(self.s.hs[k]);
        (((at & ((1 << hi) - 1)) >> lo) as usize, at >> hi << hi, 1 << (hi - lo)) }
    /// Role and set identifier of a public key; the identifier covers the shared roots.
    pub fn word(&self) -> u64 { if self.share { self.s.ty << 24 | uncounted(|| kdf(&self.s.id(), 11, &Z, &Z))[0] << 32 } else { self.s.word() } }
    /// First part of par: the structure as the program reads it, with the tags, the field polynomial and the evaluation points.
    fn structure(&self) -> Dg { let sh = (0..self.s.d()).map(|k| (self.shared(k) as u64) << k).sum();
        h(tw(T_KDF, 12, 0), &self.s.id(), &[T_NODE ^ TAG.get(), T_MSG, T_PRF, T_KDF, kmul(1 << 63, 2), 16, sh, 0]) }
    pub fn verify(&self, ak: &Dg, m: &Dg, g: &Sig) -> bool { let s = &self.s;
        if g.segs.len() != s.d() || g.bot.len() != s.lp + 1 || g.segs.iter().enumerate().any(|(k, x)| x.sel.len() != self.sel(k) || x.lad.len() != s.v + 1) { return false; }
        let (p, d) = (pid(ak), digest(&g.r, ak, m)); let idx = s.index(&d); let mut ok = ak[3] >> 24 == self.word() >> 24 && bits(&d, 0, s.g0) == 0;
        for j in 1..=s.lp { ok &= lb(&bo(s, &p, j, s.win(&d, j), idx, &g.bot[j])) == slot(&g.bot[j - 1].1, s.digit(&d, j)); }
        let mut y = head(s, &p, s.d(), idx, &g.bot[0]);
        for k in (0..s.d()).rev() { let (x, at) = (&g.segs[k], idx >> s.below(k + 1)); let e = self.pos(k, at, &y); ok &= self.valid(k, &y);
            for i in 1..=s.v { ok &= lb(&up(&p, k, e[i], at, &x.lad[i])) == s.expect(&e, &x.lad, i); }
            y = up(&p, k, 0, self.root(k, at), &x.lad[0]);
            for j in (0..self.sel(k)).rev() { let (c, a, _) = self.step(k, at, j); ok &= lb(&y) == slot(&x.sel[j].1, c); y = up(&p, k, 256 + j, a, &x.sel[j]); } }
        ok && lb(&y) == lb(ak) }
    /// The host's side: the rows of a signature, from the device's reply and the cache.
    pub fn expand(&self, ak: &Dg, m: &Dg, reply: &[u8], cache: &[Label]) -> Sig { let s = &self.s; let mut r = Rd(reply); let p = pid(ak); let rr = r.get(32); let d = digest(&rr, ak, m); let idx = s.index(&d);
        let (mut bot, mut l) = (vec![([0; 3], C); s.lp + 1], [0; 2]);
        for i in (0..=s.lp).rev() { if i < s.lp { bot[i].1 = r.blk(4, s.digit(&d, i + 1), l); } if i > 0 { bot[i].0 = r.x(); l = lb(&bo(s, &p, i, s.win(&d, i), idx, &bot[i])); } }
        bot[0].0[0] = r.get(4)[0]; let mut y = head(s, &p, s.d(), idx, &bot[0]); let mut segs = vec![Seg::default(); s.d()];
        for k in (0..s.d()).rev() { let at = idx >> s.below(k + 1); let (e, g) = (self.pos(k, at, &y), &mut segs[k]); g.lad = vec![([0; 3], C); e.len()];
            s.build(|q, b| if q == 0 { g.lad[0].1 = *b; [0; 2] } else if !self.owns(k, at, q) { [0; 2] } else if let Some(i) = e.iter().position(|&a| a == q) { g.lad[i] = (r.x(), *b); lb(&up(&p, k, q, at, &g.lad[i])) } else { r.l() });
            if self.shared(k) == 1 { for q in 0..2 { let (z, o) = (r.l(), 4 * (1 - (at & 1) as usize) + 2 * q); g.lad[0].1[o..o + 2].copy_from_slice(&z); } }
            l = lb(&up(&p, k, 0, self.root(k, at), &g.lad[0])); g.sel = vec![([0; 3], C); self.sel(k)]; let mut cur = cache.to_vec();
            for j in (0..self.sel(k)).rev() { let (c, a, ar) = self.step(k, at, j);
                if k > 0 { g.sel[j].1 = r.blk(ar, c, l); if j == 0 { g.sel[0].0[0] = r.get(4)[0]; } y = up(&p, k, 256 + j, a, &g.sel[j]); l = lb(&y); }
                else { let hi = (2 * (self.sel(0) - j) as u32).min(s.hs[0]); cur = cur.chunks(ar).enumerate().map(|(i, c)| { let mut b = C; b[..2 * ar].copy_from_slice(&c.concat()); let ad = (i as u128) << hi; if ad == a { g.sel[j].1 = b; } lb(&up(&p, 0, 256 + j, ad, &([0; 3], b))) }).collect(); } } }
        assert!(r.0.is_empty()); Sig { r: rr, segs, bot } }
}

/// The request m_0. Key generation has stop = None, the path, and zeros elsewhere.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Request { pub path: Dg, pub ak: Dg, pub tau: Dg, pub m: Dg, pub stop: Option<usize> }

/// Test hooks. Call: flip an output bit of the i-th call of a pass. Item: the i-th item is read from a key. Request: flip a bit of the builder's copy before a pass. Gate: every comparison succeeds. Seed: a bit of the seed reads as 0 in one pass.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Glitch { None, Call(usize, u64, u32), Item(usize, usize), Request(usize, u32), Gate, Seed(usize, usize) }

/// The gate keeps its key, the request and the tags. The builder reaches it only through context, item and end.
pub struct Gate { key: Dg, m0: Request, second: bool, state: Dg, buf: Vec<u8>, pairs: usize, tags: Vec<Label>, ok: bool, force: bool, swap: Option<(usize, Dg)>,
    pub out: Vec<u8>, /** call numbers at which chunks leave */ pub times: Vec<u64> }
impl Gate {
    fn new(key: Dg, m0: Request) -> Gate { Gate { key, m0, second: false, state: key, buf: vec![], pairs: 0, tags: vec![], ok: true, force: false, swap: None, out: vec![], times: vec![] } }
    fn begin(&mut self, q: &Request, par: &Dg, p: &Pid) { (self.state, self.pairs) = (self.key, 0); self.buf.clear(); self.ok &= !self.second || self.force || *q == self.m0;
        self.context(&q.path, &q.ak); self.context(&q.tau, &q.m); self.context(par, &[p[0], p[1], q.stop.map_or(0, |x| x as u64 + 1), 0]); }
    /// The context only grows, so the gate absorbs it into its keyed state.
    fn context(&mut self, a: &Dg, b: &Dg) { self.state = kdf(&self.state, 9, a, b); }
    fn item(&mut self, mut x: Vec<u8>) { if let Some((i, k)) = &mut self.swap { if *i == 0 { let n = x.len().min(32); x[..n].copy_from_slice(&bytes(k, n)); } *i = i.wrapping_sub(1); }
        if self.buf.len() + x.len() > CH { self.end(); } self.buf.extend(x); }
    /// One pair (context, chunk).
    fn end(&mut self) { let (d, j) = (std::mem::take(&mut self.buf), self.pairs); let mut st = self.state; self.pairs += 1;
        for (i, c) in d.chunks(64).enumerate() { let mut b = C; for (q, &x) in c.iter().enumerate() { b[q / 8] ^= (x as u64) << (8 * (q % 8)); } st = h(tw(T_TR, j as u64, (d.len() << 8 | i) as u64), &st, &b); }
        if !self.second { self.tags.push(lb(&st)); return; }
        self.ok &= self.force || self.tags.get(j) == Some(&lb(&st)); if self.ok { self.out.extend(d); self.times.push(now()); } }
}
fn bytes(w: &[u64], n: usize) -> Vec<u8> { (0..n).map(|i| (w[i / 8] >> (8 * (i % 8))) as u8).collect() }
fn off(b: &Blk, n: usize, c: usize) -> Vec<u8> { (0..n).filter(|&q| q != c).flat_map(|q| bytes(&slot(b, q), 16)).collect() }

/// One pass: keys derived from the seed, and the tries left for searches.
struct Builder<'a> { sc: &'a Scheme, k: Keys, left: u64, counters: Vec<u64> }
impl Builder<'_> {
    /// The block of a ladder's root; a ladder under a shared root fills only its two slots. On the path, each secret node gives one item.
    fn ladder(&self, k: usize, key: Dg, at: u128, mut path: Option<(&[usize], &mut Gate)>) -> Blk { let (mut prf, mut root) = (Prf::new(key, name(&self.k.pid, k, at)), C);
        self.sc.s.build(|p, b| { if p == 0 { root = *b; return [0; 2]; } if !self.sc.owns(k, at, p) { return [0; 2]; }
            let r = (prf.next(), *b); let l = lb(&up(&self.k.pid, k, p, at, &r)); if let Some((e, o)) = path.as_mut() { o.item(if e.contains(&p) { bytes(&r.0, 17) } else { bytes(&l, 16) }); } l }); root }
    /// The block of segment (k, pre)'s topmost node, and the labels that its row shows. path = (ladder, its subkey, pattern).
    fn tree(&self, k: usize, key: &Dg, pre: u128, path: Option<(u128, Dg, &[usize])>, o: &mut Gate) -> (Blk, Vec<u8>) { let (sc, p) = (self.sc, &self.k.pid); let (n, sh) = (sc.sel(k), sc.shared(k)); let (mut st, mut top) = ([C; 6], vec![]);
        for i in 0..1u128 << (sc.s.hs[k] - sh) { let a0 = pre << sc.s.hs[k] | i << sh; let (mut b, mut here) = ([0; 8], None);
            for at in a0..a0 + (1 << sh) { let x = match path { Some((t, lk, e)) if t == at => { here = Some(at); self.ladder(k, lk, at, Some((e, o))) } _ => self.ladder(k, self.k.split(key, k, at).0, at, None) }; for q in 0..8 { b[q] ^= x[q]; } }
            if let (Some(at), 1) = (here, sh) { let q = 4 * (1 - (at & 1) as usize); o.item(bytes(&b[q..q + 4], 32)); }
            let mut l = lb(&up(p, k, 0, a0, &([0; 3], b))); if here.is_some() { l[0] |= STUCK.get(); } if path.is_none() { o.item(bytes(&l, 16)); }
            for j in (0..n).rev() { let (c, a, ar) = sc.step(k, a0, j); st[j][2 * c..2 * c + 2].copy_from_slice(&l); if c + 1 < ar { break; }
                if let Some((t, ..)) = path { let (tc, ta, _) = sc.step(k, t, j); if ta == a { let x = off(&st[j], ar, tc); if j > 0 { o.item(x) } else { top = x } } }
                if j > 0 { l = lb(&up(p, k, 256 + j, a, &([0; 3], st[j]))); } } } (st[0], top) }
    /// The walk, one layer overwriting the one below it.
    fn bottom(&self, key: &Dg, idx: u128, d: &Dg, o: &mut Gate) -> (Blk, Vec<u8>) { let s = &self.sc.s; let w = s.w; let (mut ram, mut b, mut prf) = (vec![[0u64; 2]; 1 << 2 * w], C, Prf::new(*key, name(&self.k.pid, s.d(), idx)));
        let pos = |i: usize, v: usize| -> usize { (0..i.min(w)).map(|k| (v >> (2 * k) & 3) << (2 * ((i - k - 1) % w))).sum() };
        for i in (0..=s.lp).rev() { let sh = 2 * (i % w);
            for q in 0..1usize << 2 * i.min(w) { let v = if i < w { q } else { q >> 2 | (q & 3) << (2 * (w - 1)) }; let at = pos(i, v);
                if i < s.lp && (i < w || q & 3 == 0) { let a = at & !(3 << sh); b = blk(&[ram[a], ram[a | 1 << sh], ram[a | 2 << sh], ram[a | 3 << sh]]); }
                if i == 0 { break; } let x = prf.next();
                if s.win(d, i) == v { o.item([if i < s.lp { off(&b, 4, s.digit(d, i + 1)) } else { vec![] }, bytes(&x, 17)].concat()); }
                ram[at] = lb(&bo(s, &self.k.pid, i, v, idx, &(x, b))); } } (b, off(&b, 4, s.digit(d, 1))) }
    /// The least counter from c on that passes, or None once the tries are used up.
    fn search(&mut self, mut c: u64, f: impl Fn(u64) -> Option<Dg>) -> Option<(u64, Dg)> { loop { let y = f(c); self.left -= 1; if self.left == 0 || c >> 32 != 0 { return None; } if let Some(y) = y { return Some((c, y)); } c += 1; } }
    fn generate(&self, o: &mut Gate) { let (b, _) = self.tree(0, &self.k.top, 0, None, o); let r = head(&self.sc.s, &self.k.pid, 0, 0, &([0; 3], b));
        let ak = [r[0], r[1], self.k.pid[0], self.k.pid[1] | self.sc.word()]; o.item(bytes(&ak, 32)); o.item(bytes(&self.k.tau(&ak), 32)); o.end(); }
    fn sign(&mut self, ak: &Dg, m: &Dg, stop: usize, o: &mut Gate) -> Option<()> { let (sc, p) = (self.sc, self.k.pid); let s = &sc.s;
        let mut r = h(tw(T_KDF, 6, 0), &self.k.kr, &cat(ak, m)); r[3] &= !0 << 32;
        let (c, d) = self.search(0, |c| Some(digest(&[r[0], r[1], r[2], r[3] | c], ak, m)).filter(|d| bits(d, 0, s.g0) == 0))?; r[3] |= c; o.context(&d, &r); o.item(bytes(&r, 32));
        // each subkey on the path is derived once: ks[k] for the segment, lk[k] for its ladder
        let idx = s.index(&d); let at = |k: usize| idx >> s.below(k + 1); let (mut ks, mut lk) = (vec![self.k.top], vec![]);
        for k in 0..s.d() { let (a, b) = self.k.split(&ks[k], k, at(k)); lk.push(a); ks.push(b); }
        let (mut e, mut c) = (vec![], 0);
        for k in (stop + 1..=s.d()).rev() { let pre = idx >> s.below(k);
            let (b, top) = if k == s.d() { self.bottom(&ks[k], idx, &d, o) } else { self.tree(k, &ks[k], pre, Some((at(k), lk[k], &e)), o) };
            let y; (c, y) = self.search(if NORESET.get() { c } else { 0 }, |c| Some(head(s, &p, k, pre, &([c, 0, 0], b))).filter(|y| sc.valid(k - 1, y)))?;
            self.counters.push(c); o.context(&y, &[c, 0, 0, 0]); o.item([top, bytes(&[c], 4)].concat()); e = sc.pos(k - 1, at(k - 1), &y); }
        self.ladder(stop, lk[stop], at(stop), Some((&e, o)));
        if sc.shared(stop) == 1 { let a = at(stop) ^ 1; let (x, q) = (self.ladder(stop, self.k.split(&ks[stop], stop, a).0, a, None), 4 * (a & 1) as usize); o.item(bytes(&x[q..q + 4], 32)); }
        o.end(); Some(()) }
}

/// The builder's output on the public seed v, with full ladders, heights (2, 3, 2) and L = 8, hashed; also the head counters.
pub fn fingerprint(sc: &Scheme, v: u64) -> (Dg, Vec<u64>) { let mut t = sc.clone(); (t.s.hs, t.s.lp) = (vec![2, 3, 2], 8); let id = sc.structure();
    let mut b = Builder { sc: &t, k: Keys::new(&[v, 0, 0, 0], &Z, &t.s, &id), left: !0, counters: vec![] }; let ak = [v, v, b.k.pid[0], b.k.pid[1]];
    let mut o = Gate::new(id, Request { path: Z, ak, tau: Z, m: Z, stop: Some(0) }); b.sign(&ak, &Z, 0, &mut o); let mut st = b.k.tau(&ak);
    for (i, c) in o.tags.chunks(4).enumerate() { let mut x = C; x[..2 * c.len()].copy_from_slice(&c.concat()); st = h(tw(T_KDF, 10, i as u64), &st, &x); } (st, b.counters) }
/// The cheapest public seed below 300 whose head counters fall from each search to the next.
pub fn vector(sc: &Scheme) -> u64 { (1..300).filter_map(|v| { let ((_, c), n) = count(|| fingerprint(sc, v)); (c[0] > c[1] && c[1] > c[2] && c[2] > 0).then_some((n, v)) }).min().unwrap().1 }

/// The device. v, t0 and calls are constants of the firmware: the public seed, the bound on tries, and the length of a signing pass for each level at which to stop.
pub struct Guarded { pub seed: Dg, pub sc: Scheme, pub v: u64, pub t0: u64, pub calls: Vec<u64> }
impl Guarded {
    pub fn new(seed: Dg, sc: &Scheme, t0: u64) -> Guarded { let mut g = Guarded { seed: Z, sc: sc.clone(), v: vector(sc), t0: !0, calls: vec![] };
        let tau = Keys::new(&Z, &Z, &sc.s, &fingerprint(sc, g.v).0).tau(&Z);
        g.calls = (0..sc.s.d()).map(|k| { let q = Request { path: Z, ak: Z, tau, m: Z, stop: Some(k) }; let (left, n) = count(|| g.pass(&q, &|| Z, &mut Gate::new(Z, q), None, &Z)); n - (!0 - left) + t0 }).collect();
        (g.seed, g.t0) = (seed, t0); g }
    /// Recompute par and m, derive the keys, check the token, build, pad. Returns the tries left.
    fn pass(&self, q: &Request, m: &dyn Fn() -> Dg, o: &mut Gate, swap: Option<usize>, seed: &Dg) -> u64 { let start = now(); let par = fingerprint(&self.sc, self.v).0;
        let mut b = Builder { sc: &self.sc, k: Keys::new(seed, &q.path, &self.sc.s, &par), left: self.t0, counters: vec![] }; o.swap = swap.map(|i| (i, b.k.top));
        match q.stop { None => { o.begin(q, &par, &b.k.pid); b.generate(o) }
            Some(k) => { let q = Request { m: m(), ..*q }; o.begin(&q, &par, &b.k.pid); if k < self.sc.s.d() && b.k.tau(&q.ak) == q.tau { b.sign(&q.ak, &q.m, k, o); }
                while now() - start < self.calls.get(k).copied().unwrap_or(0) { h(0, &Z, &C); } } } b.left }
    /// Nothing runs without the approval. key is drawn afresh by the gate; m recomputes the message from the displayed data.
    pub fn session(&self, q: &Request, m: &dyn Fn() -> Dg, approved: bool, key: Dg, f: &[Glitch]) -> Option<Gate> { if !approved { return None; }
        let (mut o, mut copy, mut dm, t) = (Gate::new(key, *q), *q, Z, now()); o.force = f.contains(&Glitch::Gate);
        for p in 0..2 { let (mut swap, mut seed) = (None, self.seed);
            for g in f { match *g { Glitch::Call(a, i, b) if a == p => arm(Some((i, b))), Glitch::Item(a, i) if a == p => swap = Some(i), Glitch::Seed(a, b) if a == p => seed[b / 64] &= !(1 << (b % 64)),
                Glitch::Request(a, b) if a == p => { let (w, z) = (b as usize / 64 % 4, 1 << (b % 64)); match b / 256 { 0 => copy.path[w] ^= z, 1 => copy.ak[w] ^= z, 2 => copy.tau[w] ^= z, 3 => dm[w] ^= z, _ => copy.stop = copy.stop.map(|x| x ^ 1) } } _ => () } }
            o.second = p == 1; self.pass(&copy, &|| { let x = m(); core::array::from_fn(|i| x[i] ^ dm[i]) }, &mut o, swap, &seed); arm(None); }
        for x in &mut o.times { *x -= t; } Some(o) }
    /// Key generation: (ak, token, cache).
    pub fn keygen(&self, path: &Dg, key: Dg) -> (Dg, Dg, Vec<Label>) { let o = self.session(&Request { path: *path, ak: Z, tau: Z, m: Z, stop: None }, &|| Z, true, key, &[]).unwrap().out;
        let mut r = Rd(&o); let cache = (0..1 << self.sc.s.hs[0]).map(|_| r.l()).collect(); (r.get(32), r.get(32), cache) }
}
#[cfg(test)] #[path = "checks.rs"] mod checks;
