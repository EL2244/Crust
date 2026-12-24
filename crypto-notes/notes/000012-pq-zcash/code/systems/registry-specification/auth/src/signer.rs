//! Devices (a seed, nothing else) and hosts (public caches, assembly).
use crate::{hypertree::*, *}; use std::sync::Mutex; use walk::hash::kdf;
/// Firmware: geometry, the set of new keys, and whether everything is computed twice.
#[derive(Clone, Copy)] pub struct Fw { pub g: &'static Geo, pub set: usize, pub twice: bool }
pub static WALLET: Fw = Fw { g: &MAIN, set: 0, twice: true }; pub static TEST: Fw = Fw { g: &CTINY, set: 0, twice: false };
/// Index branches of 64.
pub const SHARED: u64 = 64; pub const DELEGATE: u64 = 128;
pub fn counted<T>(f: impl FnOnce() -> T) -> (T, u64) { let ((r, a), b) = count(|| walk::hash::count(|| ladder::hash::count(f))); (r.0, a + b + r.1) }
/// Device compressions, per device at setup and per touch in the last signature.
#[derive(Clone, Default, Debug)] pub struct Hashes { pub gen: Vec<u64>, pub sign: Vec<u64> }
pub trait Signer: Send + Sync { fn pol(&self) -> Dg; fn sign(&self, msg: &Dg) -> AuthWit; fn hashes(&self) -> Hashes; }
/// What the host stores for one key.
#[derive(Clone)] pub struct HostKey { pub index: u64, pub g: &'static Geo, pub ak: Desc, pub token: Dg, pub cache: Vec<Lb> }
impl HostKey { pub fn ty(&self) -> u64 { self.g.ty(&self.ak) } pub fn assemble(&self, m: &Dg, mut s: Sig) -> Sig { complete(self.g, &self.ak, &self.cache, m, &mut s); s } }
pub struct Device { sk: Dg, pub fw: Fw }
impl Device { pub fn new(sk: Dg, fw: Fw) -> Device { Device { sk, fw } }
    fn twice<T: PartialEq>(&self, f: impl Fn() -> T) -> Option<T> { let a = f(); (!self.fw.twice || need("auth.dev.twice", a == f())).then_some(a) }
    pub fn gen(&self, index: u64, ty: u64) -> Option<HostKey> { if !need("auth.dev.index", index < 192 && (1..4).contains(&ty)) { return None; }
        if self.fw.g.coded() { let d = self.fw.g.cl_dev(&self.sk, index, ty); let o = if self.fw.twice { d.gen(fault()) } else { d.k().gen(None, fault()[1]) }; if self.fw.twice && o.out != o.clear { return None; } let (ak, token, cache) = crate::coded::key(&o.clear); return Some(HostKey { index, g: self.fw.g, ak, token, cache }); }
        let d = Dev::new(&self.sk, index, ty, self.fw.g, self.fw.set); let (ak, cache) = self.twice(|| d.gen())?; Some(HostKey { index, g: self.fw.g, token: d.token(&ak), ak, cache }) }
    fn key(&self, k: &HostKey) -> Option<Dev> { let d = Dev::new(&self.sk, k.index, k.ty(), self.fw.g, (k.ak[3] & 3) as usize % self.fw.g.sets.len()); need("auth.dev.token", d.token(&k.ak) == k.token).then_some(d) }
    pub fn owns(&self, k: &HostKey) -> bool { if self.fw.g.coded() { return need("auth.dev.token", self.fw.g.cl_dev(&self.sk, k.index, self.fw.g.ty(&k.ak)).own(&k.ak, &k.token)); } self.key(k).is_some() }
    /// m is recomputed, with the type check, in each pass
    fn raw(&self, k: &HostKey, ty: u64, name: &'static str, mf: &dyn Fn() -> Dg) -> Option<Sig> { let g = self.fw.g; if !need(name, g.ty(&k.ak) == ty) { return None; } let once = (!on("auth.dev.msg2")).then(mf); let ok = std::cell::Cell::new(true); let m = &|| { ok.set(ok.get() & need(name, g.ty(&k.ak) == ty)); once.unwrap_or_else(mf) };
        if g.coded() { let two = self.fw.twice && on("auth.dev.twice"); let (d, t, f) = (g.cl_dev(&self.sk, k.index, g.ty(&k.ak)), on("auth.dev.token").then_some(&k.token), fault()); let o = if two { d.session(&k.ak, t, m, 0, true, f) } else { d.one(&k.ak, t, m, 0, None, f[0]) }?; return (ok.get() && (!two || o.out == o.clear)).then(|| crate::coded::wrap(&o.clear)); }
        let t = self.pre(k, &m())?; self.post(k, &m(), &t, &mut |_| ()).filter(|_| ok.get()) }
    fn tags(s: &Sig) -> Vec<Lb> { let mut t = s.r; s.rows.rchunks(16).enumerate().map(|(i, c)| { for r in c { t = walk::hash::h(12 << 54 | 90 << 32 | i as u64, &std::array::from_fn(|j| t[j] ^ r.x.get(j).unwrap_or(&0)), &r.b); } [t[0], t[1]] }).collect() }
    /// Plain sets. Pass 1, after the confirmation: keeps one chained tag per chunk, in RAM.
    pub fn pre(&self, k: &HostKey, m: &Dg) -> Option<Vec<Lb>> { let d = self.key(k)?; Some(if self.fw.twice && on("auth.dev.twice") { Device::tags(&d.sign(&k.ak, m)) } else { vec![] }) }
    /// Pass 2: emits chunks up to the first mismatch.
    pub fn post(&self, k: &HostKey, m: &Dg, pre: &[Lb], emit: &mut dyn FnMut(&[Row])) -> Option<Sig> { let s = self.key(k)?.sign(&k.ak, m); let t = if self.fw.twice { Device::tags(&s) } else { vec![] };
        for (i, c) in s.rows.rchunks(16).enumerate() { if !need("auth.dev.twice", t.get(i) == pre.get(i)) { return None; } emit(c); } Some(s) }
    /// After the user confirms m. Reads only index, ak and token; the host completes the rows.
    pub fn sign(&self, k: &HostKey, m: &Dg) -> Option<Sig> { self.sign_with(k, &|| *m) }
    pub fn sign_with(&self, k: &HostKey, m: &dyn Fn() -> Dg) -> Option<Sig> { self.raw(k, TY_DIRECT, "auth.dev.type", m) }
    pub fn ident(&self, k: &HostKey, m: &Dg) -> Option<Sig> { self.ident_with(k, &|| *m) }
    pub fn ident_with(&self, k: &HostKey, m: &dyn Fn() -> Dg) -> Option<Sig> { self.raw(k, TY_IDENT, "auth.dev.ident_type", m) }
    /// Confirmed: certifies a delegate until an epoch.
    pub fn delegate(&self, k: &HostKey, sub: &Desc, pol: &Dg, until: u64) -> Option<Sig> { if !need("auth.dev.finite", until < 1 << 20) || !need("auth.dev.sub_set", self.fw.g.listed(sub, TY_DIRECT)) { return None; } self.raw(k, TY_CHAIN, "auth.dev.chain_type", &|| chain_msg(sub, pol, until)) }
    pub fn view_seed(&self, index: u64) -> Dg { kdf(&self.sk, 60, &[index, 1, 2, 3], &kdom("sigkey")) }
    fn listed(&self, ak: &Desc) -> bool { self.fw.g.listed(ak, TY_DIRECT) || self.fw.g.listed(ak, TY_CHAIN) }
    /// Registration tag for (pol, vs). Every leaf is an owned key or was confirmed by the user (by leaf digest); so is the view seed. The upgrade word is zero.
    pub fn enrol(&self, p: &Policy, own: &[&HostKey], confirmed: &[Dg]) -> Option<Dg> {
        (need("auth.dev.leaf_set", p.leaves.iter().all(|l| self.listed(&l.aka) && self.listed(&l.akb))) & need("auth.dev.leaves", p.leaves.iter().all(|l| confirmed.contains(&l.hash()) || own.iter().any(|k| *l == Leaf::always(k.ak) && self.owns(k))))
            & need("auth.dev.vs", confirmed.contains(&p.vs) || own.iter().any(|k| p.vs == self.view_seed(k.index)))
            & need("auth.dev.uw", p.uw == Z)).then(|| kdf(&self.sk, 61, &p.root(), &p.vs)) }
    pub fn enrolled(&self, pol: &Dg, vs: &Dg, tau: &Dg) -> bool { need("auth.dev.tau", kdf(&self.sk, 61, pol, vs) == *tau) } }
/// One device and its host, with a direct or a chain key at leaf 'at' of the policy.
pub struct Single { pub dev: Device, pub key: HostKey, pub policy: Policy, pub at: usize, n: Mutex<Hashes> }
impl Single { fn make(sk: Dg, index: u64, fw: Fw, ty: u64) -> Single { let dev = Device::new(sk, fw); let (key, g) = counted(|| dev.gen(index, ty).unwrap());
        let policy = Policy::new(vec![Leaf::always(key.ak)], dev.view_seed(index)); Single { dev, key, policy, at: 0, n: Mutex::new(Hashes { gen: vec![g], sign: vec![] }) } }
    pub fn new(sk: Dg, index: u64, fw: Fw) -> Single { Single::make(sk, index, fw, TY_DIRECT) }
    pub fn chain(sk: Dg, index: u64, fw: Fw) -> Single { Single::make(sk, index, fw, TY_CHAIN) }
    pub fn with_policy(mut self, p: Policy, at: usize) -> Single { self.policy = p; self.at = at; self }
    pub fn walk(&self, m: &Dg) -> Sig { let (s, n) = counted(|| self.dev.sign(&self.key, m).unwrap()); self.n.lock().unwrap().sign = vec![n]; self.key.assemble(m, s) } }
impl Signer for Single { fn pol(&self) -> Dg { self.policy.root() } fn hashes(&self) -> Hashes { self.n.lock().unwrap().clone() }
    fn sign(&self, m: &Dg) -> AuthWit { let s = self.walk(m); AuthWit::direct(&self.policy, self.at, [s.clone(), s]) } }
/// 2-of-n (n <= 4) from independent keys: one leaf per pair, one touch each, no ceremony; needs the two-row circuit.
pub struct Pairs { pub members: Vec<Single>, pub policy: Policy, pub quorum: (usize, usize) }
impl Pairs { pub fn new(members: Vec<Single>, vs: Dg) -> Pairs { let n = members.len(); let l = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).map(|(a, b)| Leaf::pair(members[a].key.ak, members[b].key.ak)).collect(); Pairs { policy: Policy::new(l, vs), members, quorum: (0, 1) } } }
impl Signer for Pairs { fn pol(&self) -> Dg { self.policy.root() }
    fn hashes(&self) -> Hashes { Hashes { gen: self.members.iter().flat_map(|s| s.hashes().gen).collect(), sign: [self.quorum.0, self.quorum.1].iter().flat_map(|&i| self.members[i].hashes().sign).collect() } }
    fn sign(&self, m: &Dg) -> AuthWit { let (a, b) = (&self.members[self.quorum.0], &self.members[self.quorum.1]); let l = Leaf::pair(a.key.ak, b.key.ak);
        AuthWit::direct(&self.policy, self.policy.leaves.iter().position(|x| *x == l).unwrap(), [a.walk(m), b.walk(m)]) } }
