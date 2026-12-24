//! Devices (secrets, no state unless said) and hosts (caches, assembly).
use crate::*; use std::sync::Mutex; use walk::{hash::kdf, host::Cache, threshold::{self, assemble, Ctx, Group, Msg}};
const fn q(l: usize, h: usize, w: usize, g: usize, ty: u64) -> Params { Params { l, h, w, g, ty } }
/// Firmware: one parameter set per key type; deg is the coin degree of the shared key.
#[derive(Clone, Copy)] pub struct Fw { pub direct: Params, pub chain: Params, pub sub: Params, pub nsub: u64, pub batch: Params, pub exposed: Params, pub shared: Params, pub deg: usize }
pub const WALLET: Fw = Fw { direct: q(L, 4, 4, 12, TY_DIRECT), chain: q(L, 4, 4, 12, TY_CHAIN), sub: q(L, 0, 4, 12, TY_SUB), nsub: 4096, batch: q(L, 2, 4, 12, TY_BATCH), exposed: q(LE, 0, 2, 0, TY_EXPOSED), shared: q(L, 2, 6, 12, TY_DIRECT), deg: 4095 };
/// Same verifier, tiny keys, a budget of a few signatures: tests only.
pub const TEST: Fw = Fw { direct: q(L, 1, 2, 2, TY_DIRECT), chain: q(L, 1, 2, 2, TY_CHAIN), sub: q(L, 0, 2, 2, TY_SUB), nsub: 16, batch: q(L, 0, 2, 2, TY_BATCH), exposed: q(LE, 0, 1, 0, TY_EXPOSED), shared: q(L, 1, 2, 2, TY_DIRECT), deg: 63 };
/// One-signature key.
pub const ONCE: Fw = Fw { direct: q(L, 0, 1, 0, TY_DIRECT), ..TEST };
pub fn counted<T>(f: impl FnOnce() -> T) -> (T, u64) { let ((r, a), b) = count(|| walk::hash::count(f)); (r, a + b) }
/// Device compressions, per device at setup and per touch in the last signature.
#[derive(Clone, Default, Debug)] pub struct Hashes { pub gen: Vec<u64>, pub sign: Vec<u64> }
pub trait Signer: Send + Sync { fn pol(&self) -> Dg; fn sign(&self, msg: &Dg) -> AuthWit; fn hashes(&self) -> Hashes; }
#[derive(Clone, Copy, PartialEq)] pub enum SignMode { R, C }
/// What the host stores for one key.
#[derive(Clone)] pub struct HostKey { pub index: u64, pub p: Params, pub ak: Desc, pub token: Dg, pub cache: Cache, pub mode: SignMode }
impl HostKey { pub fn cache_bytes(&self) -> usize { 16 * (self.p.insts() + if self.mode == SignMode::C { self.p.insts() * self.p.inst_nodes() } else { 0 }) }
    pub fn assemble(&self, m: &Dg, mut s: Sig) -> Sig { let d = digest(&s.r, &self.ak, m); if self.mode == SignMode::C { self.cache.fill_blocks(&d, &mut s.rows) } else { self.cache.fill_top(&d, &mut s.rows) } s } }
pub struct Device { sk: Dg, pub fw: Fw }
impl Device { pub fn new(sk: Dg, fw: Fw) -> Device { Device { sk, fw } }
    pub fn gen(&self, index: u64, p: &Params, mode: SignMode) -> Option<HostKey> { if !need("auth.dev.list", [self.fw.direct, self.fw.chain, self.fw.batch].contains(p)) { return None; }
        let w = walk::host::Wallet::new(&self.sk, index, p, mode == SignMode::C); Some(HostKey { index, p: *p, ak: w.ak, token: w.token, cache: w.cache, mode }) }
    pub fn owns(&self, k: &HostKey) -> bool { k.p.ok() && walk::walk::Device::new(&self.sk, k.index, &k.p).owns(&k.ak, &k.token) }
    fn raw(&self, k: &HostKey, m: &Dg) -> Option<Sig> { if !k.p.ok() { return None; } let (d, mut s) = (walk::walk::Device::new(&self.sk, k.index, &k.p), blank_sig(k.p.l));
        s.r = if k.mode == SignMode::C { d.sign_secrets(&k.ak, &k.token, m, |j, x| s.rows[j].x = x) } else { d.sign(&k.ak, &k.token, m, &mut vec![[0; 2]; k.p.width()], |j, r| s.rows[j] = r) }?; Some(s) }
    /// After the user confirms m. Reads only index, p, ak, token and mode; the host completes the rows.
    pub fn sign(&self, k: &HostKey, m: &Dg) -> Option<Sig> { if !need("auth.dev.type", k.p.ty == TY_DIRECT) { return None; } self.raw(k, m) }
    /// Confirmed: certifies a delegate until an epoch.
    pub fn delegate(&self, k: &HostKey, sub: &Desc, pol: &Dg, until: u64) -> Option<Sig> { if !need("auth.dev.chain_type", k.p.ty == TY_CHAIN) || !need("auth.dev.finite", until < !0) || !need("auth.dev.sub_set", sub[3] == self.fw.direct.word()) { return None; } self.raw(k, &chain_msg(sub, pol, until)) }
    /// Larger budget: the device picks the sub-key from m, under a seed that gen and sign cannot name; until is fixed.
    pub fn chain_sign(&self, k: &HostKey, pol: &Dg, m: &Dg) -> Option<(Desc, Sig, Sig)> { let s = kdf(&self.sk, 44, &k.ak, &Z); let w = walk::host::Wallet::new(&s, kdf(&s, 45, m, &Z)[0] % self.fw.nsub, &self.fw.sub, false); Some((w.ak, self.raw(Some(k).filter(|k| need("auth.dev.chain_type", k.p.ty == TY_CHAIN))?, &chain_msg(&w.ak, pol, !0))?, w.sign(m))) }
    pub fn view_seed(&self, index: u64) -> Dg { kdf(&self.sk, 60, &[index, 0, 0, 0], &Z) }
    fn listed(&self, ak: &Desc) -> bool { let f = &self.fw; [f.direct, f.chain, f.sub, f.batch, f.shared].iter().any(|p| p.word() == ak[3]) }
    /// Registration tag for (pol, vs). Every leaf is an owned key or was confirmed by the user (by leaf digest); so is the view seed.
    pub fn enrol(&self, p: &Policy, own: &[&HostKey], confirmed: &[Dg]) -> Option<Dg> {
        (need("auth.dev.leaf_set", p.leaves.iter().all(|l| self.listed(&l.aka) && self.listed(&l.akb))) & need("auth.dev.leaves", p.leaves.iter().all(|l| confirmed.contains(&l.hash()) || own.iter().any(|k| *l == Leaf::always(k.ak) && self.owns(k))))
            & need("auth.dev.vs", confirmed.contains(&p.vs) || own.iter().any(|k| p.vs == self.view_seed(k.index)))).then(|| kdf(&self.sk, 61, &p.root(), &p.vs)) }
    pub fn enrolled(&self, pol: &Dg, vs: &Dg, tau: &Dg) -> bool { need("auth.dev.tau", kdf(&self.sk, 61, pol, vs) == *tau) }
    /// Button press: makes the exposed keys from fresh randomness and certifies the root it built.
    pub fn issue(&self, k: &HostKey, fresh: Dg, until: u64) -> Option<(Batch, Vec<(Desc, Dg)>, Sig)> { if !need("auth.dev.issue_type", k.p.ty == TY_BATCH) { return None; } let p = self.fw.exposed; let mut ram = vec![[0; 2]; p.width()];
        let ks: Vec<(Desc, Dg)> = (0..3u64.pow(BATCH_DEPTH as u32)).map(|i| (walk::walk::Device::new(&fresh, i, &p).keygen(&mut ram, |_, _| {}, |_, _, _| {}).0, kdf(&fresh, 7, &[i, 0, 0, 0], &Z))).collect();
        let s = self.raw(k, &cert_msg(&batch_tree(&ks).root(), until))?; Some((Batch { k: fresh, p, next: 0, last: None }, ks, s)) } }
pub fn batch_tree(ks: &[(Desc, Dg)]) -> Tree { Tree::new(P_BATCH, BATCH_DEPTH, ks.iter().map(|k| salted(&k.1, &k.0)).collect()) }
/// Device state for exposed keys; losing it disables the batch.
pub struct Batch { k: Dg, p: Params, next: u64, last: Option<Dg> }
impl Batch { /// Keys are used in order; repeating the last request repeats the answer.
    pub fn sign(&mut self, i: u64, m: &Dg) -> Option<Sig> { let again = i + 1 == self.next && self.last == Some(*m);
        if !(need("auth.dev.reuse", i >= self.next || again) & need("auth.dev.skip", i <= self.next)) { return None; }
        self.next = i + 1; self.last = Some(*m); Some(walk::host::Wallet::new(&self.k, i, &self.p, false).sign(m)) } }
/// One device and its host, with a direct or a chain key at leaf 'at' of the policy.
pub struct Single { pub dev: Device, pub key: HostKey, pub policy: Policy, pub at: usize, n: Mutex<Hashes> }
impl Single { fn make(sk: Dg, index: u64, fw: Fw, p: Params, mode: SignMode) -> Single { let dev = Device::new(sk, fw); let (key, g) = counted(|| dev.gen(index, &p, mode).unwrap());
        let policy = Policy { leaves: vec![Leaf::always(key.ak)], vs: dev.view_seed(index) }; Single { dev, key, policy, at: 0, n: Mutex::new(Hashes { gen: vec![g], sign: vec![] }) } }
    pub fn new(sk: Dg, index: u64, fw: Fw, mode: SignMode) -> Single { Single::make(sk, index, fw, fw.direct, mode) }
    pub fn chain(sk: Dg, index: u64, fw: Fw, mode: SignMode) -> Single { Single::make(sk, index, fw, fw.chain, mode) }
    pub fn once(seed: Dg) -> Single { Single::new(seed, 0, ONCE, SignMode::R) }
    pub fn with_policy(mut self, p: Policy, at: usize) -> Single { self.policy = p; self.at = at; self }
    pub fn walk(&self, m: &Dg) -> Sig { let (s, n) = counted(|| self.dev.sign(&self.key, m).unwrap()); self.n.lock().unwrap().sign = vec![n]; self.key.assemble(m, s) } }
impl Signer for Single { fn pol(&self) -> Dg { self.policy.root() } fn hashes(&self) -> Hashes { self.n.lock().unwrap().clone() }
    fn sign(&self, m: &Dg) -> AuthWit { if self.key.p.ty == TY_DIRECT { let s = self.walk(m); return AuthWit::direct(&self.policy, self.at, [s.clone(), s]); }
        let ((sub, a, b), n) = counted(|| self.dev.chain_sign(&self.key, &self.pol(), m).unwrap()); self.n.lock().unwrap().sign = vec![n];
        AuthWit { chain: 1, sub, ..AuthWit::direct(&self.policy, self.at, [self.key.assemble(&chain_msg(&sub, &self.pol(), !0), a), b]) } } }
/// 2-of-n (n <= 4) from independent keys: one leaf per pair, one touch each, no ceremony; needs the two-row circuit.
pub struct Pairs { pub members: Vec<Single>, pub policy: Policy, pub quorum: (usize, usize) }
impl Pairs { pub fn new(members: Vec<Single>, vs: Dg) -> Pairs { let n = members.len(); let l = (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).map(|(a, b)| Leaf::pair(members[a].key.ak, members[b].key.ak)).collect(); Pairs { policy: Policy::new(l, vs), members, quorum: (0, 1) } } }
impl Signer for Pairs { fn pol(&self) -> Dg { self.policy.root() }
    fn hashes(&self) -> Hashes { Hashes { gen: self.members.iter().flat_map(|s| s.hashes().gen).collect(), sign: [self.quorum.0, self.quorum.1].iter().flat_map(|&i| self.members[i].hashes().sign).collect() } }
    fn sign(&self, m: &Dg) -> AuthWit { let (a, b) = (&self.members[self.quorum.0], &self.members[self.quorum.1]); let l = Leaf::pair(a.key.ak, b.key.ak);
        AuthWit::direct(&self.policy, self.policy.leaves.iter().position(|x| *x == l).unwrap(), [a.walk(m), b.walk(m)]) } }
/// Dealerless 2-of-3 (walk::threshold, Construction 1): three devices and the host's table and polynomials.
pub struct TwoOfThree { pub g: Mutex<Group>, pub policy: Policy, pub quorum: (usize, usize), n: Mutex<Hashes> }
impl TwoOfThree {
    /// alter may change a layer on its way through the host; None unless all three devices are complete.
    pub fn ceremony(fw: Fw, coins: u64, alter: impl FnMut(usize, usize, usize, &mut Vec<[u64; 2]>)) -> Option<TwoOfThree> { let mut r = walk::hash::Rng::new(coins);
        let g = Group::new(&threshold::Fw { p: fw.shared, delta: fw.deg, q0: fw.deg as u64, rules: threshold::ALL }, &Ctx::one([0; 3]), &mut r, alter)?;
        let gen = (0..3).map(|x| g.setup.calls[x] + g.deal[x] + g.tests[x]).collect(); let policy = Policy::new(vec![Leaf::always(g.ak())], r.dg());
        Some(TwoOfThree { g: Mutex::new(g), policy, quorum: (0, 1), n: Mutex::new(Hashes { gen, sign: vec![] }) }) }
    pub fn new(fw: Fw, coins: u64) -> TwoOfThree { TwoOfThree::ceremony(fw, coins, |_, _, _, _| {}).unwrap() }
    /// Three visits: a confirms ma; b confirms mb and responds; a responds, and its response is dropped if last is false.
    pub fn session(&self, a: usize, b: usize, ma: &Dg, mb: &Dg, last: bool) -> Option<AuthWit> { let mut g = self.g.lock().unwrap(); let (o, n) = g.session(a, b, &Msg::Sighash(*ma), &Msg::Sighash(*mb))?;
        self.n.lock().unwrap().sign = n.to_vec(); let s = assemble(&g.tab, &[&o[0], &o[1]][..1 + last as usize]); Some(AuthWit::direct(&self.policy, 0, [s.clone(), s])) } }
impl Signer for TwoOfThree { fn pol(&self) -> Dg { self.policy.root() } fn hashes(&self) -> Hashes { self.n.lock().unwrap().clone() }
    fn sign(&self, m: &Dg) -> AuthWit { self.session(self.quorum.0, self.quorum.1, m, m, true).unwrap() } }
/// Exposed mode: the host hands (kappa, certificate) to the prover while the device signs under kappa.
/// The policy holds the direct key at leaf 0 and the certifying key at leaf 1, so notes can be spent in either mode.
pub struct Exposed { pub inline: Single, pub cert_key: HostKey, pub batch: Batch, pub keys: Vec<(Desc, Dg)>, tree: Tree, cert: Sig, until: u64, pub hashes: Hashes }
impl Exposed { pub fn new(sk: Dg, index: u64, fw: Fw, fresh: Dg, until: u64) -> Exposed { let s = Single::new(sk, index, fw, SignMode::R); let (ck, g) = counted(|| s.dev.gen(index, &fw.batch, SignMode::R).unwrap());
        let p = Policy { leaves: vec![Leaf::always(s.key.ak), Leaf::always(ck.ak)], ..s.policy.clone() }; let ((batch, keys, sig), n) = counted(|| s.dev.issue(&ck, fresh, until).unwrap()); let tree = batch_tree(&keys);
        Exposed { cert: ck.assemble(&cert_msg(&tree.root(), until), sig), inline: s.with_policy(p, 0), cert_key: ck, batch, keys, tree, until, hashes: Hashes { gen: vec![g, n], sign: vec![] } } }
    pub fn pol(&self) -> Dg { self.inline.pol() }
    pub fn cert(&self, i: usize) -> (Desc, CertWit) { (self.keys[i].0, CertWit { auth: AuthWit::direct(&self.inline.policy, 1, [self.cert.clone(), self.cert.clone()]), until: self.until, salt: self.keys[i].1, path: self.tree.path(i) }) }
    pub fn sign(&mut self, i: usize, m: &Dg) -> Option<Sig> { let (s, n) = counted(|| self.batch.sign(i as u64, m)); self.hashes.sign = vec![n]; s } }
