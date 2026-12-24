//! Threshold walk signatures: the ceremony, Construction 1 (2-of-3, no dealer) and Construction 2 (t-of-n, distributed dealer).
//! Names follow Section C of notes/signing/threshold-walk-signatures.md. A call returns None where the device refuses. A value marked "private" travels on the
//! private channel; everything else passes through the host. A call named confirm or replace stands for one that the user approved.
use crate::{fp::*, hash::*, host::*, walk::*};

// ---- functions ----
#[derive(Clone, Copy)] #[repr(u64)]
pub enum L { Seed = 64, Idc, Pid, Tag, Term, Cmt, Tab, Row, Pt, F, E, B, Delta, Tok, Coin, Test, Sid, Com, Nonce, Last, Ready, Table, Stored, Share }
/// Cascade over 8-word blocks; every tweak names the label, the length and the block, so no input is a prefix of another.
fn cascade(tag: u64, key: &Dg, l: L, w: &[u64]) -> Dg { assert!(w.len() < 1 << 22);
    (0..w.len().div_ceil(8).max(1)).fold(*key, |a, i| h(tw(tag, l as u64, (w.len() << 22 | i) as u64), &a, &core::array::from_fn(|j| *w.get(8 * i + j).unwrap_or(&0)))) }
pub fn kk(key: &Dg, l: L, w: &[&[u64]]) -> Dg { cascade(T_COIN, key, l, &w.concat()) }
pub fn hh(l: L, w: &[&[u64]]) -> Dg { cascade(T_TR, &Z, l, &w.concat()) }
/// Terms of the nodes 3 s3, 3 s3 + 1 and 3 s3 + 2 (in processing order) of one layer, XORed over the given (name, key) pairs.
fn terms(ks: &[(u64, Dg)], inst: usize, i: usize, s3: usize) -> [Sec; 3] { let mut o = [0u64; 8];
    for (e, k) in ks { let x = xof(tw(T_PRF, i as u64, (inst << 20 | s3) as u64), k, &[*e, 1, 0, 0, 0, 0, 0, 0]); for j in 0..8 { o[j] ^= x[j]; } }
    let by: Vec<u8> = o.iter().flat_map(|x| x.to_le_bytes()).collect();
    core::array::from_fn(|c| core::array::from_fn(|j| { let mut b = [0; 8]; let n = if j < 2 { 8 } else { 5 }; b[..n].copy_from_slice(&by[21 * c + 8 * j..][..n]); u64::from_le_bytes(b) })) }
/// The least accepted counter, with its digest; None if no 32-bit counter is accepted.
pub fn path(r: &Dg, ak: &Desc, m: &Dg) -> Option<(Dg, Dg)> { (0..1u64 << 32).find_map(|c| { let r = [r[0], r[1], r[2], r[3] & !0 << 32 | c]; let d = digest(&r, ak, m); ground(ak, &d).then_some((r, d)) }) }
pub fn node_secret(p: &Params, ks: &[(u64, Dg)], inst: usize, i: usize, v: usize) -> Sec { let s = ord(p, i, v); terms(ks, inst, i, s / 3)[s % 3] }
/// Overwrites the labels of layer i + 1 in ram by those of layer i.
fn step(p: &Params, ks: &[(u64, Dg)], pid: u64, inst: usize, i: usize, ram: &mut [Label]) { let (mut x, mut b, sh) = ([[0; 3]; 3], [0; 8], 2 * (i % p.w));
    for s in 0..p.layer(i) { let v = if i < p.w { s } else { s >> 2 | (s & 3) << (2 * (p.w - 1)) }; let at = pos(p, i, v);
        if i < p.lp() && (i < p.w || s & 3 == 0) { let base = at & !(3 << sh); for c in 0..4 { b[2 * c..2 * c + 2].copy_from_slice(&ram[base | c << sh]); } }
        if s % 3 == 0 { x = terms(ks, inst, i, s / 3); }
        ram[at] = label(pid, p.h + i, node_addr(p, inst, i, v), &x[s % 3], &b); } }
fn load(p: &Params, i: usize, l: &[Label], ram: &mut [Label]) { for v in 0..p.layer(i) { ram[pos(p, i, v)] = l[v]; } }
fn save(p: &Params, i: usize, ram: &[Label]) -> Vec<Label> { (0..p.layer(i)).map(|v| ram[pos(p, i, v)]).collect() }
/// Layer i of an instance from the layer beneath, both listed by window.
pub fn layer_from(p: &Params, ks: &[(u64, Dg)], pid: u64, inst: usize, i: usize, below: &[Label]) -> Vec<Label> { let mut ram = vec![[0; 2]; p.width()];
    if i < p.lp() { load(p, i + 1, below, &mut ram); } step(p, ks, pid, inst, i, &mut ram); save(p, i, &ram) }
/// Running hash of one instance, four labels per compression.
fn absorb(acc: &mut Dg, i: usize, l: &[Label]) { for (n, c) in l.chunks(4).enumerate() { *acc = h(tw(T_TR, L::Row as u64, (i << 20 | n) as u64), acc, &core::array::from_fn(|k| c.get(k / 2).map_or(0, |x| x[k % 2]))); } }

// ---- fixed data ----
/// The rules that Proposition 13 removes one at a time. Firmware uses ALL.
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Rules { pub attest_table: bool, pub directed_tags: bool, pub tag_shares: bool, pub check_seeds: bool, pub one_encoding: bool }
pub const ALL: Rules = Rules { attest_table: true, directed_tags: true, tag_shares: true, check_seeds: true, one_encoding: true };
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Fw { pub p: Params, pub delta: usize, pub q0: u64, pub rules: Rules }
/// The main parameters.
pub const MAIN: Fw = Fw { p: Params { l: 96, h: 2, w: 6, g: 12, ty: TY_DIRECT }, delta: 4095, q0: 1024, rules: ALL };
impl Fw { fn ok(&self) -> bool { self.p.ok() && self.p.h >= 1 && self.p.lp() >= 2 && self.p.ty == TY_DIRECT && self.delta % 2 == 1 } }
/// ctx in 32 bytes: construction (1 or 2), t, n, the number of ceremony devices n0, and a hash of the remaining address data.
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Ctx { pub cons: usize, pub t: usize, pub n: usize, pub n0: usize, pub rest: [u64; 3] }
impl Ctx { pub fn one(rest: [u64; 3]) -> Ctx { Ctx { cons: 1, t: 2, n: 3, n0: 3, rest } }
    pub fn two(t: usize, n: usize, n0: usize, rest: [u64; 3]) -> Ctx { Ctx { cons: 2, t, n, n0, rest } }
    fn ok(&self) -> bool { if self.cons == 1 { (self.t, self.n, self.n0) == (2, 3, 3) } else { self.cons == 2 && 2 <= self.t && self.t <= self.n && self.n <= 16 && (3..=4).contains(&self.n0) } }
    fn words(&self) -> Dg { [(self.cons | self.t << 8 | self.n << 16 | self.n0 << 24) as u64, self.rest[0], self.rest[1], self.rest[2]] }
    pub fn psi(&self) -> usize { 6 - self.n0 }
    pub fn class(&self, i: usize) -> usize { i % self.psi() }
    /// The two holders of a class: triangle, then square.
    pub fn holders(&self, w: usize) -> [usize; 2] { if self.n0 == 3 { [(w == 0) as usize, 2 - (w == 2) as usize] } else { [2 * w, 2 * w + 1] } }
    pub fn missing(&self, x: usize) -> usize { if self.n0 == 3 { x } else { 1 - x / 2 } }
    /// Term names as bit masks.
    pub fn names(&self) -> Vec<u64> { if self.cons == 1 { vec![0] } else { subsets(self.n, self.t - 1) } } }
pub fn subsets(n: usize, k: usize) -> Vec<u64> { (0..1u64 << n).filter(|x| x.count_ones() as usize == k).collect() }
pub fn members(s: u64) -> Vec<usize> { (0..64).filter(|j| s >> j & 1 == 1).collect() }
#[derive(Clone, PartialEq, Debug)] pub struct Header { pub ak: Desc, pub ctx: Ctx, pub theta: Vec<Vec<Dg>>, pub lambda: Dg }
impl Header { pub fn bytes(&self) -> usize { 32 * (3 + self.theta.iter().flatten().count()) } }
pub fn term_keys(ctx: &Ctx, seed: &Dg) -> Vec<(u64, Dg)> { ctx.names().into_iter().map(|e| (e, kk(seed, L::Term, &[&[e]]))).collect() }
fn cmt_seed(w: usize, s: &Dg) -> Dg { hh(L::Cmt, &[&[1, w as u64], s]) }
fn cmt_key(w: usize, e: u64, k: &Dg) -> Dg { hh(L::Cmt, &[&[2, w as u64, e], k]) }
pub fn tag(r: &Rules, s: &Dg, x: usize, y: usize, l: L, msg: &[&[u64]]) -> Dg { let d = if r.directed_tags { [x, y] } else { [x.min(y), x.max(y)] };
    kk(s, L::Tag, &[&[(d[0] | d[1] << 8 | (l as usize) << 16) as u64], &msg.concat()]) }
fn lambda(r: &Rules, ak: &Desc, ctx: &Ctx, theta: &[Vec<Dg>], acc: &[Dg], top: &[Vec<Label>]) -> Dg { let th: Vec<u64> = theta.iter().flatten().flatten().copied().collect();
    let tab: Vec<u64> = if r.attest_table { acc.iter().flatten().chain(top[..top.len() - 1].iter().flatten().flatten()).copied().collect() } else { vec![] };
    hh(L::Tab, &[ak, &ctx.words(), &th, &tab]) }
/// Lambda of a full copy of the table.
pub fn lambda_of(fw: &Fw, hd: &Header, t: &Cache) -> Option<Dg> { let p = &fw.p;
    if t.lab.len() != p.insts() || t.top.len() != p.h + 1 || (0..p.h).any(|j| t.top[j].len() != 1 << (2 * j)) || t.lab.iter().any(|x| x.len() != p.lp() + 1 || (0..x.len()).any(|i| x[i].len() != p.layer(i))) { return None; }
    let acc: Vec<Dg> = (0..p.insts()).map(|n| { let mut a = [n as u64, 0, 0, 0]; for i in (0..=p.lp()).rev() { absorb(&mut a, i, &t.lab[n][i]); } a }).collect();
    Some(lambda(&fw.rules, &hd.ak, &hd.ctx, &hd.theta, &acc, &t.top)) }

// ---- C.1 the ceremony ----
#[derive(Clone, Copy, PartialEq, Debug)] enum At { Seeds, Commit, Open, Barrier, Table, Attest, Accepted, Stopped }
#[derive(Clone)] pub struct Cer { pub id: usize, fw: Fw, ctx: Ctx, at: At, share: Vec<Dg>, pub pair: Vec<Dg>, r: Dg, com: Vec<Dg>, pub pid: u64,
    keys: Vec<Vec<(u64, Dg)>>, ram: Vec<Label>, left: Vec<usize>, acc: Vec<Dg>, top: Cache, hd: Option<Header>, acks: u64 }
impl Cer {
    /// The user has approved ctx on this device.
    pub fn new(fw: &Fw, ctx: &Ctx, id: usize, rng: &mut Rng) -> Option<Cer> { let p = &fw.p; (fw.ok() && ctx.ok() && id < ctx.n0).then(|| Cer { id, fw: *fw, ctx: *ctx, at: At::Seeds,
        share: (0..ctx.n0).map(|_| rng.dg()).collect(), pair: vec![], r: rng.dg(), com: vec![], pid: 0, keys: vec![], ram: vec![[0; 2]; p.width()], left: vec![p.lp() + 1; p.insts()],
        acc: (0..p.insts()).map(|n| [n as u64, 0, 0, 0]).collect(), top: Cache::new(p, 0, false), hd: None, acks: 0 }) }
    /// Runs a step only in its turn; a failed check stops the device for good.
    fn run<T>(&mut self, at: At, next: At, f: impl FnOnce(&mut Cer) -> Option<T>) -> Option<T> { if self.at != at { return None; }
        let o = f(self); self.at = if o.is_some() { next } else { At::Stopped }; o }
    fn peers(&self) -> impl Iterator<Item = usize> + '_ { (0..self.ctx.n0).filter(|&y| y != self.id) }
    fn tags(&self, l: L, m: &[u64]) -> Vec<Dg> { (0..self.ctx.n0).map(|y| if y == self.id { Z } else { tag(&self.fw.rules, &self.pair[y], self.id, y, l, &[m]) }).collect() }
    fn valid(&self, l: L, m: &[u64], t: &[Dg]) -> bool { t.len() == self.ctx.n0 && self.peers().all(|y| t[y] == tag(&self.fw.rules, &self.pair[y], y, self.id, l, &[m])) }
    /// Step 1, private: the share for peer y.
    pub fn share_for(&self, y: usize) -> Option<Dg> { (self.at == At::Seeds).then(|| self.share[y]) }
    /// Steps 1 and 2: takes the peers' shares (private), outputs the commitment.
    pub fn seeds(&mut self, got: &[Dg]) -> Option<Dg> { self.run(At::Seeds, At::Commit, |c| { let x = c.id;
        c.pair = (0..c.ctx.n0).map(|y| if y == x { Z } else { let (a, b) = if x < y { (c.share[y], got[y]) } else { (got[y], c.share[y]) }; hh(L::Seed, &[&[1 << x | 1 << y], &a, &b]) }).collect();
        c.share.clear(); Some(hh(L::Idc, &[&[x as u64], &c.r])) }) }
    pub fn open(&mut self, com: &[Dg]) -> Option<Dg> { self.run(At::Commit, At::Open, |c| (com.len() == c.ctx.n0).then(|| { c.com = com.to_vec(); c.r })) }
    /// End of step 2, start of step 3: outputs the ready tags.
    pub fn identify(&mut self, r: &[Dg]) -> Option<Vec<Dg>> { self.run(At::Open, At::Barrier, |c| { if r.len() != c.ctx.n0 || c.peers().any(|y| hh(L::Idc, &[&[y as u64], &r[y]]) != c.com[y]) { return None; }
        let mut r = r.to_vec(); r[c.id] = c.r; c.pid = hh(L::Pid, &[&r.concat()])[0]; c.top.pid = c.pid; Some(c.tags(L::Ready, &[c.pid])) }) }
    pub fn seed(&self, w: usize) -> Option<Dg> { let [a, b] = self.ctx.holders(w); if a == self.id { self.pair.get(b).copied() } else if b == self.id { self.pair.get(a).copied() } else { None } }
    fn entries(&self, w: usize) -> Vec<Dg> { if self.ctx.cons == 1 { vec![cmt_seed(w, &self.seed(w).unwrap())] } else { self.keys[w].iter().map(|(e, k)| cmt_key(w, *e, k)).collect() } }
    /// Step 3. Outputs the entries of Theta for the held classes.
    pub fn barrier(&mut self, t: &[Dg]) -> Option<Vec<Vec<Dg>>> { self.run(At::Barrier, At::Table, |c| { if !c.valid(L::Ready, &[c.pid], t) { return None; }
        c.keys = (0..c.ctx.psi()).map(|w| c.seed(w).map_or(vec![], |s| term_keys(&c.ctx, &s))).collect();
        let theta: Vec<Vec<Dg>> = (0..c.ctx.psi()).map(|w| if c.keys[w].is_empty() { vec![] } else { c.entries(w) }).collect();
        c.hd = Some(Header { ak: Z, ctx: c.ctx, theta: theta.clone(), lambda: Z }); Some(theta) }) }
    /// The layer of this instance that the next turn starts at.
    pub fn next_layer(&self, inst: usize) -> Option<usize> { self.left[inst].checked_sub(1) }
    /// Step 4, one turn on one instance: takes the next layer from the host if it is of the missing class, then computes and
    /// outputs layers up to the next such layer. Only the running hash and the root of an instance are kept between turns.
    pub fn turn(&mut self, inst: usize, given: &[Label]) -> Option<Vec<(usize, Vec<Label>)>> { self.run(At::Table, At::Table, |c| { let p = c.fw.p; let mut i = c.left.get(inst)?.checked_sub(1)?; let mut out = vec![];
        let miss = c.ctx.missing(c.id); let mut first = true;
        loop { let l = if c.ctx.class(i) == miss { if !first { break; } if given.len() != p.layer(i) { return None; } load(&p, i, given, &mut c.ram); given.to_vec() }
                else { step(&p, &c.keys[c.ctx.class(i)], c.pid, inst, i, &mut c.ram); let l = save(&p, i, &c.ram); out.push((i, l.clone())); l };
            absorb(&mut c.acc[inst], i, &l); c.left[inst] = i; first = false; if i == 0 { c.top.top[p.h][inst] = l[0]; break; } i -= 1; }
        Some(out) }) }
    /// End of step 4, start of step 5: takes the entries of Theta for the missing class, outputs Lambda and the tags on it.
    pub fn attest(&mut self, theta: &[Dg]) -> Option<(Dg, Vec<Dg>)> { self.run(At::Table, At::Attest, |c| { if c.left.iter().any(|&x| x > 0) || theta.len() != c.ctx.names().len() { return None; }
        let ak = c.top.finish(); let (miss, hd) = (c.ctx.missing(c.id), c.hd.as_mut()?); hd.theta[miss] = theta.to_vec(); hd.ak = ak;
        hd.lambda = lambda(&c.fw.rules, &ak, &c.ctx, &hd.theta, &c.acc, &c.top.top); let l = hd.lambda; Some((l, c.tags(L::Table, &l))) }) }
    pub fn accept(&mut self, t: &[Dg]) -> Option<()> { self.run(At::Attest, At::Accepted, |c| c.valid(L::Table, &c.hd.as_ref()?.lambda, t).then_some(())) }
    pub fn header(&self) -> Option<&Header> { self.hd.as_ref().filter(|_| self.at == At::Accepted) }
    /// Construction 1: the record.
    pub fn into_device(self, rng: &mut Rng) -> Option<Dev> { let hd = self.header()?.clone(); (hd.ctx.cons == 1).then(|| Dev::store(&self.fw, self.id, core::array::from_fn(|w| self.seed(w).unwrap_or(Z)), hd, false, rng)) }
    /// Construction 2, private: the enrollment message for signer j.
    pub fn enroll(&self, j: usize) -> Option<Keys> { let hd = self.header()?.clone(); (hd.ctx.cons == 2 && j < hd.ctx.n).then(|| Keys { complete: false,
        k: self.keys.iter().enumerate().flat_map(|(w, ks)| ks.iter().filter(|x| x.0 >> j & 1 == 0).map(move |x| (w, x.0, x.1))).collect(), hd }) }
    /// Private: signer j acknowledges. After the n-th, returns true (the completion message to every signer) and erases.
    pub fn ack(&mut self, j: usize) -> Option<bool> { let n = self.header()?.ctx.n; if j >= n { return None; } self.acks |= 1 << j; let done = self.acks.count_ones() as usize == n;
        if done { self.pair.clear(); self.keys.clear(); self.hd = None; self.r = Z; self.at = At::Stopped; } Some(done) }
}

// ---- C.2 Construction 1 ----
fn coef(s: &Dg, l: L, x: usize, y: usize, n: usize) -> [Fp; 2] { let o = xof(tw(T_COIN, l as u64, (1 << 43 | x << 34 | y << 32 | n) as u64), s, &[0; 8]); [Fp::new(o[..4].try_into().unwrap()), Fp::new(o[4..].try_into().unwrap())] }
/// Horner's rule, two coefficients per compression, nothing stored.
pub fn eval(s: &Dg, l: L, x: usize, y: usize, delta: usize, z: Fp) -> Fp { (0..delta.div_ceil(2)).rev().fold(Fp::ZERO, |a, n| { let c = coef(s, l, x, y, n); (a * z + c[1]) * z + c[0] }) }
pub fn poly(s: &Dg, l: L, x: usize, y: usize, delta: usize) -> Vec<Fp> { (0..delta.div_ceil(2)).flat_map(|n| coef(s, l, x, y, n)).collect() }
pub fn scalar(s: &Dg, x: usize, y: usize) -> Fp { Fp::new(kk(s, L::Delta, &[&[x as u64, y as u64]])) }
pub fn ev(c: &[Fp], z: Fp) -> Fp { c.iter().rev().fold(Fp::ZERO, |a, &x| a * z + x) }
pub fn point(ak: &Desc, set: u64, m: &Dg) -> Fp { Fp::new(hh(L::Pt, &[ak, &[set], m])) }
pub fn coin1(sz: &Dg, x: usize, y: usize, z: Fp, rx: &Dg, ry: &Dg) -> Dg { let (a, b) = if x < y { (rx, ry) } else { (ry, rx) }; kk(sz, L::Coin, &[&[1 << x | 1 << y], &z.0, a, b]) }
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Msg { Sighash(Dg), Test(Dg) }
impl Msg { pub fn m(&self) -> Dg { match self { Msg::Sighash(m) => *m, Msg::Test(r) => hh(L::Test, &[r]) } } }
/// Output of Confirm. The share is a 256-bit string, as it travels.
#[derive(Clone, Copy, PartialEq, Debug)] pub struct Share { pub rho: Dg, pub mask: Fp, pub tag: Dg, pub token: Dg }
/// Output of Respond: the randomizer with its counter, the digest, and (row, secret or XOR of terms).
#[derive(Clone, PartialEq, Debug)] pub struct Opened { pub r: Dg, pub d: Dg, pub x: Vec<(usize, Sec)> }
#[derive(Clone)] pub struct Dev { pub id: usize, fw: Fw, pub s: [Dg; 3], eta: Dg, pub hd: Header, pub count: u64, passed: [bool; 3], pub complete: bool }
#[derive(Clone)] pub struct Handover { pub seed: Dg, pub hd: Header, pub complete: bool }
impl Dev {
    fn store(fw: &Fw, id: usize, s: [Dg; 3], hd: Header, complete: bool, rng: &mut Rng) -> Dev { Dev { id, fw: *fw, s, eta: rng.dg(), hd, count: 0, passed: [false; 3], complete } }
    pub fn record_bytes(&self) -> usize { 3 * 32 + self.hd.bytes() }
    fn peer(&self, y: usize) -> Option<usize> { (y < 3 && y != self.id).then(|| 3 - self.id - y) }
    fn keys(&self, w: usize) -> Vec<(u64, Dg)> { term_keys(&self.hd.ctx, &self.s[w]) }
    /// Gamma_XY and Gamma_YX, for X < Y the other two roles.
    pub fn deal(&self) -> [Vec<Fp>; 2] { let [a, b] = self.hd.ctx.holders(self.id); [(a, b), (b, a)].map(|(x, y)| { let d = scalar(&self.s[x], x, y);
        (0..self.fw.delta.div_ceil(2)).flat_map(|n| { let (f, e, m) = (coef(&self.s[y], L::F, x, y, n), coef(&self.s[y], L::E, x, y, n), coef(&self.s[x], L::B, x, y, n)); [m[0] + d * f[0] + e[0], m[1] + d * f[1] + e[1]] }).collect() }) }
    pub fn confirm(&mut self, y: usize, msg: &Msg) -> Option<Share> { let (x, w) = (self.id, self.peer(y)?); if self.count >= self.fw.q0 { return None; } self.count += 1;
        let z = point(&self.hd.ak, 1 << x | 1 << y, &msg.m()); let rho = eval(&self.s[y], L::F, x, y, self.fw.delta, z).0;
        Some(Share { rho, mask: eval(&self.s[y], L::E, x, y, self.fw.delta, z), tag: tag(&self.fw.rules, &self.s[w], x, y, L::Share, &[&z.0, &rho]), token: kk(&self.eta, L::Tok, &[&z.0, &rho]) }) }
    pub fn respond(&mut self, x: usize, msg: &Msg, mine: &Dg, token: &Dg, rho: &Dg, tg: &Dg, gamma: &Dg) -> Option<Opened> { let (y, w, r, p, ak, m) = (self.id, self.peer(x)?, self.fw.rules, self.fw.p, self.hd.ak, msg.m());
        let z = point(&ak, 1 << x | 1 << y, &m); if r.one_encoding && (Fp::new(*rho).0 != *rho || Fp::new(*gamma).0 != *gamma) { return None; }
        if kk(&self.eta, L::Tok, &[&z.0, mine]) != *token || (r.tag_shares && tag(&r, &self.s[w], x, y, L::Share, &[&z.0, rho]) != *tg) { return None; }
        if Fp::new(*gamma) != eval(&self.s[x], L::B, x, y, self.fw.delta, z) + scalar(&self.s[x], x, y) * Fp::new(*rho) { return None; }
        if let Msg::Test(_) = msg { self.passed[x] = true; }
        let (r, d) = path(&coin1(&self.s[w], x, y, z, rho, mine), &ak, &m)?; let ks = [self.keys(x), if y < x { self.keys(w) } else { vec![] }];
        let x = (0..=p.lp()).filter_map(|i| { let c = i % 3; (c == x || (c == w && y < x)).then(|| (p.h + i, node_secret(&p, &ks[(c != x) as usize], inst_of(&p, &d), i, win_of(&p, &d, i)))) }).collect();
        Some(Opened { r, d, x }) }
    pub fn layer(&self, inst: usize, i: usize, below: &[Label]) -> Option<Vec<Label>> { let p = &self.fw.p;
        (inst < p.insts() && i <= p.lp() && i % 3 != self.id && (i == p.lp() || below.len() == p.layer(i + 1))).then(|| layer_from(p, &self.keys(i % 3), self.hd.ak[2], inst, i, below)) }
    /// Private, to the newcomer for role y.
    pub fn replace(&self, y: usize) -> Option<Handover> { Some(Handover { seed: self.s[self.peer(y)?], hd: self.hd.clone(), complete: self.complete }) }
    /// from[x] is the message of role x.
    pub fn newcomer(fw: &Fw, ctx: &Ctx, y: usize, from: &[Option<Handover>; 3], rng: &mut Rng) -> Option<Dev> { if y > 2 || !fw.ok() { return None; } let [a, b] = ctx.holders(y); let (ma, mb) = (from[a].as_ref()?, from[b].as_ref()?);
        if ma.hd != mb.hd || ma.hd.ctx != *ctx || ctx.cons != 1 || ma.hd.ak[3] != fw.p.word() { return None; }
        if fw.rules.check_seeds && (ma.hd.theta[b] != [cmt_seed(b, &ma.seed)] || ma.hd.theta[a] != [cmt_seed(a, &mb.seed)]) { return None; }
        let mut s = [Z; 3]; s[b] = ma.seed; s[a] = mb.seed; Some(Dev::store(fw, y, s, ma.hd.clone(), ma.complete && mb.complete, rng)) }
    fn stored(&self, x: usize, y: usize) -> Dg { tag(&self.fw.rules, &self.s[3 - x - y], x, y, L::Stored, &[&self.hd.lambda]) }
    pub fn stored_tags(&self) -> Option<[Dg; 3]> { (0..3).all(|y| y == self.id || self.passed[y]).then(|| core::array::from_fn(|y| if y == self.id { Z } else { self.stored(self.id, y) })) }
    pub fn finish(&mut self, t: &[Dg; 3]) -> bool { if self.stored_tags().is_some() && (0..3).all(|y| y == self.id || t[y] == self.stored(y, self.id)) { self.complete = true; } self.complete }
    /// What an address is computed from.
    pub fn address(&self) -> Option<(Desc, Ctx)> { self.complete.then_some((self.hd.ak, self.hd.ctx)) }
}

// ---- C.3 Construction 2 ----
/// Private: a header and term keys (class, name, key).
#[derive(Clone)] pub struct Keys { pub hd: Header, pub k: Vec<(usize, u64, Dg)>, pub complete: bool }
#[derive(Clone)] pub struct Signer { pub id: usize, fw: Fw, pub hd: Header, pub k: Vec<(usize, u64, Dg)>, eta: Dg, nu: Dg, next: u64, pub count: u64, done: u64, pub complete: bool }
#[derive(Clone, PartialEq, Debug)] pub struct Session { pub set: u64, pub m: Dg, pub a: Vec<Dg> }
pub fn com(j: usize, r: &Dg) -> Dg { hh(L::Com, &[&[j as u64], r]) }
pub fn sid(ak: &Desc, s: &Session) -> Dg { hh(L::Sid, &[ak, &[s.set], &s.m, &s.a.concat()]) }
pub fn coin2(sid: &Dg, r: &[Dg]) -> Dg { hh(L::Coin, &[sid, &r.concat()]) }
impl Signer {
    fn store(fw: &Fw, ctx: &Ctx, j: usize, from: &[&Keys], rng: &mut Rng) -> Option<Signer> { let hd = &from.first()?.hd;
        if !fw.ok() || ctx.cons != 2 || j >= ctx.n || hd.ctx != *ctx || from.iter().any(|x| x.hd != *hd) || hd.ak[3] != fw.p.word() || hd.theta.len() != ctx.psi() { return None; } let mut k = vec![];
        for w in 0..ctx.psi() { for (n, e) in ctx.names().into_iter().enumerate().filter(|x| x.1 >> j & 1 == 0) { let c = hd.theta[w].get(n)?;
            k.push(*from.iter().flat_map(|x| &x.k).find(|x| x.0 == w && x.1 == e && cmt_key(w, e, &x.2) == *c)?); } }
        Some(Signer { id: j, fw: *fw, hd: hd.clone(), k, eta: rng.dg(), nu: rng.dg(), next: 0, count: 0, done: 0, complete: false }) }
    /// One message from each ceremony role, and the copy of the table that the user keeps. Storing the record is followed by the acknowledgments.
    pub fn enroll(fw: &Fw, ctx: &Ctx, j: usize, from: &[Keys], table: &Cache, rng: &mut Rng) -> Option<Signer> { if from.len() != ctx.n0 { return None; }
        let s = Signer::store(fw, ctx, j, &from.iter().collect::<Vec<_>>(), rng)?; (lambda_of(fw, &s.hd, table)? == s.hd.lambda).then_some(s) }
    /// Private: the completion message of ceremony role x.
    pub fn completion(&mut self, x: usize) -> bool { if x < self.hd.ctx.n0 { self.done |= 1 << x; } self.complete |= self.done.count_ones() as usize == self.hd.ctx.n0; self.complete }
    pub fn record_bytes(&self) -> usize { 32 * (1 + self.k.len()) + self.hd.bytes() }
    pub fn reset(&mut self, rng: &mut Rng) { self.nu = rng.dg(); self.next = 0; }
    fn nonce(&self, i: u64) -> Dg { kk(&self.nu, L::Nonce, &[&[i]]) }
    pub fn commit(&self, i: u64) -> Dg { com(self.id, &self.nonce(i)) }
    /// (sid, position of this signer in S)
    fn at(&self, s: &Session) -> Option<(Dg, usize)> { let (ms, c) = (members(s.set), &self.hd.ctx); let k = ms.iter().position(|&j| j == self.id)?;
        (ms.len() == c.t && s.set >> c.n == 0 && s.a.len() == c.t - 1).then(|| (sid(&self.hd.ak, s), k)) }
    fn token(&self, sid: &Dg, rt: &Dg) -> Dg { kk(&self.eta, L::Tok, &[sid, rt]) }
    /// At the last signer: (R_t, token).
    pub fn confirm_last(&mut self, s: &Session) -> Option<(Dg, Dg)> { let (id, k) = self.at(s)?; if k != s.a.len() || self.count >= self.fw.q0 { return None; } self.count += 1;
        let rt = kk(&self.eta, L::Last, &[&id]); Some((rt, self.token(&id, &rt))) }
    /// At any other signer: (R_k, token).
    pub fn confirm(&mut self, s: &Session, rt: &Dg, i: u64) -> Option<(Dg, Dg)> { let (id, k) = self.at(s)?; if k == s.a.len() || self.count >= self.fw.q0 || i < self.next || i == u64::MAX { return None; }
        let r = self.nonce(i); if com(self.id, &r) != s.a[k] { return None; } self.next = i + 1; self.count += 1; Some((r, self.token(&id, rt))) }
    pub fn respond(&self, s: &Session, r: &[Dg], token: &Dg) -> Option<Opened> { let (id, _) = self.at(s)?; let (ms, p, c) = (members(s.set), self.fw.p, self.hd.ctx);
        if r.len() != c.t || self.token(&id, &r[c.t - 1]) != *token || (0..c.t - 1).any(|k| com(ms[k], &r[k]) != s.a[k]) { return None; }
        let (r, d) = path(&coin2(&id, r), &self.hd.ak, &s.m)?;
        let ks: Vec<Vec<(u64, Dg)>> = (0..c.psi()).map(|w| self.k.iter().filter(|x| x.0 == w && (s.set & !x.1).trailing_zeros() as usize == self.id).map(|x| (x.1, x.2)).collect()).collect();
        Some(Opened { r, d, x: (0..=p.lp()).map(|i| (p.h + i, node_secret(&p, &ks[c.class(i)], inst_of(&p, &d), i, win_of(&p, &d, i)))).collect() }) }
    /// Private, to the newcomer for role j.
    pub fn replace(&self, j: usize) -> Option<Keys> { (j != self.id && j < self.hd.ctx.n).then(|| Keys { hd: self.hd.clone(), k: self.k.iter().filter(|x| x.1 >> j & 1 == 0).copied().collect(), complete: self.complete }) }
    /// from: (role, message).
    pub fn newcomer(fw: &Fw, ctx: &Ctx, j: usize, from: &[(usize, Keys)], rng: &mut Rng) -> Option<Signer> { let set = from.iter().fold(0u64, |a, x| a | 1 << x.0);
        if from.len() != ctx.t || set.count_ones() as usize != ctx.t || set >> j & 1 == 1 || set >> ctx.n != 0 { return None; }
        let mut s = Signer::store(fw, ctx, j, &from.iter().map(|x| &x.1).collect::<Vec<_>>(), rng)?; s.complete = from.iter().all(|x| x.1.complete); Some(s) }
    pub fn export(&self) -> Keys { Keys { hd: self.hd.clone(), k: self.k.clone(), complete: self.complete } }
    pub fn address(&self) -> Option<(Desc, Ctx)> { self.complete.then_some((self.hd.ak, self.hd.ctx)) }
}

// ---- an honest host ----
/// Compressions and bytes of labels per ceremony device, and the number of times the table changes hands between the two builders.
#[derive(Clone, Default, Debug)] pub struct Setup { pub calls: Vec<u64>, pub bytes_in: Vec<usize>, pub bytes_out: Vec<usize>, pub handovers: usize }
fn column(t: &[Vec<Dg>], x: usize) -> Vec<Dg> { t.iter().map(|r| r[x]).collect() }
/// Steps 1 and 2. Returns the devices and their ready tags, by sender.
pub fn start(fw: &Fw, ctxs: &[Ctx], rng: &mut Rng, calls: &mut [u64]) -> Option<(Vec<Cer>, Vec<Vec<Dg>>)> { let n0 = ctxs.len(); let mut c = (0..n0).map(|x| Cer::new(fw, &ctxs[x], x, rng)).collect::<Option<Vec<_>>>()?;
    let sh: Vec<Vec<Dg>> = c.iter().map(|x| (0..n0).map(|y| x.share_for(y).unwrap()).collect()).collect(); let (mut com, mut r, mut t) = (vec![], vec![], vec![]);
    for x in 0..n0 { let (o, n) = count(|| c[x].seeds(&column(&sh, x))); com.push(o?); calls[x] += n; }
    for x in 0..n0 { r.push(c[x].open(&com)?); }
    for x in 0..n0 { let (o, n) = count(|| c[x].identify(&r)); t.push(o?); calls[x] += n; } Some((c, t)) }
/// The whole ceremony. Two devices with different missing classes build the table in alternation, each turn serving all instances;
/// the others follow in one pass. alter(receiver, instance, layer, labels) may change what a device is given.
pub fn ceremony(fw: &Fw, ctxs: &[Ctx], rng: &mut Rng, mut alter: impl FnMut(usize, usize, usize, &mut Vec<Label>)) -> Option<(Vec<Cer>, Cache, Setup)> { let (n0, p, ctx) = (ctxs.len(), fw.p, ctxs[0]);
    let mut st = Setup { calls: vec![0; n0], bytes_in: vec![0; n0], bytes_out: vec![0; n0], handovers: 0 }; let (mut c, t) = start(fw, ctxs, rng, &mut st.calls)?; let mut theta = vec![vec![]; ctx.psi()];
    for x in 0..n0 { let (o, n) = count(|| c[x].barrier(&column(&t, x))); st.calls[x] += n; for (w, e) in o?.into_iter().enumerate() { if !e.is_empty() { theta[w] = e; } } }
    let mut tab = Cache::new(&p, c[0].pid, true); let (b, mut last) = ([0, n0 - 2], None);
    let mut turn = |c: &mut Cer, tab: &mut Cache, st: &mut Setup| -> Option<bool> { let x = c.id; let Some(i) = c.next_layer(0) else { return Some(false) }; let need = ctx.class(i) == ctx.missing(x);
        if need && tab.lab[0][i].is_empty() { return Some(false); }
        for n in 0..p.insts() { let mut g = if need { tab.lab[n][i].clone() } else { vec![] }; if need { alter(x, n, i, &mut g); } st.bytes_in[x] += 16 * g.len();
            let (o, k) = count(|| c.turn(n, &g)); st.calls[x] += k; for (j, l) in o? { st.bytes_out[x] += 16 * l.len(); if tab.lab[n][j].is_empty() { tab.lab[n][j] = l; } } } Some(true) };
    while b.iter().any(|&x| c[x].next_layer(0).is_some()) { for x in b { while turn(&mut c[x], &mut tab, &mut st)? { if last.replace(x).is_some_and(|y| y != x) { st.handovers += 1; } } } }
    for x in 0..n0 { while turn(&mut c[x], &mut tab, &mut st)? {} }
    for n in 0..p.insts() { tab.top[p.h][n] = tab.lab[n][0][0]; } tab.finish(); let mut t = vec![];
    for x in 0..n0 { let (o, n) = count(|| c[x].attest(&theta[ctx.missing(x)])); st.calls[x] += n; t.push(o?.1); }
    for x in 0..n0 { let (o, n) = count(|| c[x].accept(&column(&t, x))); st.calls[x] += n; o?; } Some((c, tab, st)) }
pub fn assemble(tab: &Cache, parts: &[&Opened]) -> Sig { let mut rows = vec![Row::default(); tab.p.l]; for o in parts { for (j, x) in &o.x { for k in 0..3 { rows[*j].x[k] ^= x[k]; } } }
    tab.fill_blocks(&parts[0].d, &mut rows); Sig { r: parts[0].r, rows } }
/// A 2-of-3 key: three devices, and the host's table and polynomials gamma[x][y].
#[derive(Clone)] pub struct Group { pub d: Vec<Dev>, pub tab: Cache, pub gamma: Vec<Vec<Vec<Fp>>>, pub setup: Setup, pub deal: [u64; 3], pub tests: [u64; 3] }
impl Group {
    pub fn new(fw: &Fw, ctx: &Ctx, rng: &mut Rng, alter: impl FnMut(usize, usize, usize, &mut Vec<Label>)) -> Option<Group> { let (c, tab, setup) = ceremony(fw, &[*ctx; 3], rng, alter)?;
        let d = c.into_iter().map(|x| x.into_device(rng)).collect::<Option<Vec<_>>>()?; let mut g = Group { d, tab, gamma: vec![vec![vec![]; 3]; 3], setup, deal: [0; 3], tests: [0; 3] };
        for z in 0..3 { g.deal[z] = count(|| g.redeal(z)).1; } g.test(rng).then_some(g) }
    pub fn redeal(&mut self, z: usize) { let ([x, y], [a, b]) = (self.d[z].hd.ctx.holders(z), self.d[z].deal()); self.gamma[x][y] = a; self.gamma[y][x] = b; }
    pub fn ak(&self) -> Desc { self.d[0].hd.ak }
    pub fn gamma_at(&self, x: usize, y: usize, m: &Msg, s: &Share) -> Dg { (ev(&self.gamma[x][y], point(&self.ak(), 1 << x | 1 << y, &m.m())) - s.mask).0 }
    /// Three visits: x approves, y approves and responds, x responds. Returns the two responses and the compressions per visit.
    pub fn session(&mut self, x: usize, y: usize, mx: &Msg, my: &Msg) -> Option<([Opened; 2], [u64; 3])> { let (a, n1) = count(|| self.d[x].confirm(y, mx)); let a = a?; let g = self.gamma_at(x, y, my, &a);
        let (o, n2) = count(|| { let b = self.d[y].confirm(x, my)?; Some((b, self.d[y].respond(x, my, &b.rho, &b.token, &a.rho, &a.tag, &g)?)) }); let (b, oy) = o?; let g = self.gamma_at(y, x, mx, &b);
        let (ox, n3) = count(|| self.d[x].respond(y, mx, &a.rho, &a.token, &b.rho, &b.tag, &g)); Some(([oy, ox?], [n1, n2, n3])) }
    pub fn sign(&mut self, x: usize, y: usize, m: &Dg) -> Option<(Sig, [u64; 3])> { let m = Msg::Sighash(*m); let (o, n) = self.session(x, y, &m, &m)?; Some((assemble(&self.tab, &[&o[0], &o[1]]), n)) }
    /// The three test sessions and the stored tags.
    pub fn test(&mut self, rng: &mut Rng) -> bool { for (x, y) in [(0, 1), (1, 2), (2, 0)] { let m = Msg::Test(rng.dg()); let Some((o, n)) = self.session(x, y, &m, &m) else { return false };
            self.tests[x] += n[0] + n[2]; self.tests[y] += n[1]; if !assemble(&self.tab, &[&o[0], &o[1]]).check(self.tab.p.l, TY_DIRECT, &self.ak(), &m.m()) { return false; } }
        let Some(t) = self.d.iter().map(|d| d.stored_tags()).collect::<Option<Vec<_>>>() else { return false }; (0..3).all(|x| self.d[x].finish(&core::array::from_fn(|y| t[y][x]))) } }
/// A t-of-n key after enrollment and erasure.
#[derive(Clone)] pub struct Quorum { pub s: Vec<Signer>, pub tab: Cache, pub setup: Setup, pub enroll: Vec<u64>, pub next: Vec<u64> }
impl Quorum {
    pub fn new(fw: &Fw, ctx: &Ctx, rng: &mut Rng) -> Option<Quorum> { let (mut c, tab, setup) = ceremony(fw, &vec![*ctx; ctx.n0], rng, |_, _, _, _| {})?; let (mut s, mut enroll) = (vec![], vec![]);
        for j in 0..ctx.n { let k = c.iter().map(|x| x.enroll(j)).collect::<Option<Vec<_>>>()?; let (o, n) = count(|| Signer::enroll(fw, ctx, j, &k, &tab, rng)); s.push(o?); enroll.push(n - 2); } // less the two draws from rng
        for x in &mut c { for j in 0..ctx.n { if x.ack(j)? { for y in &mut s { y.completion(x.id); } } } } Some(Quorum { next: vec![0; s.len()], s, tab, setup, enroll }) }
    pub fn ak(&self) -> Desc { self.s[0].hd.ak }
    /// 2t - 1 visits; each approving visit also leaves the next commitment. Returns the compressions per visit.
    pub fn sign(&mut self, set: u64, m: &Dg) -> Option<(Sig, Vec<u64>)> { let ms = members(set); let t = ms.len(); let s = Session { set, m: *m, a: ms[..t - 1].iter().map(|&j| self.s[j].commit(self.next[j])).collect() };
        let (o, n) = count(|| self.s[ms[t - 1]].confirm_last(&s)); let (mut v, mut ns, last) = (vec![], vec![n], o?);
        for &j in &ms[..t - 1] { let i = self.next[j]; let (o, n) = count(|| { let o = self.s[j].confirm(&s, &last.0, i); self.s[j].commit(i + 1); o }); v.push(o?); ns.push(n); self.next[j] += 1; }
        v.push(last); let r: Vec<Dg> = v.iter().map(|x| x.0).collect(); let mut os = vec![];
        for k in core::iter::once(t - 2).chain((0..t).filter(|&k| k != t - 2)) { let (o, n) = count(|| self.s[ms[k]].respond(&s, &r, &v[k].1)); os.push(o?); if k == t - 2 { ns[t - 1] += n } else { ns.push(n) } }
        Some((assemble(&self.tab, &os.iter().collect::<Vec<_>>()), ns)) } }
/// The table from all term keys, as t exports give them.
pub fn rebuild(fw: &Fw, ex: &[Keys]) -> Option<Cache> { let (hd, p) = (&ex.first()?.hd, &fw.p); let mut tab = Cache::new(p, hd.ak[2], true);
    let ks = (0..hd.ctx.psi()).map(|w| hd.ctx.names().into_iter().map(|e| ex.iter().flat_map(|x| &x.k).find(|x| (x.0, x.1) == (w, e)).map(|x| (e, x.2))).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
    for n in 0..p.insts() { for i in (0..=p.lp()).rev() { tab.lab[n][i] = layer_from(p, &ks[hd.ctx.class(i)], tab.pid, n, i, tab.lab[n].get(i + 1).map_or(&[], |x| x)); } tab.top[p.h][n] = tab.lab[n][0][0]; }
    (tab.finish() == hd.ak).then_some(tab) }
