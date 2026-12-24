//! Payment delivery. Native code only.
use base::*; use ml_kem::{ml_kem_1024 as mk, Decapsulate, KeyExport}; use std::collections::{HashMap, HashSet}; use std::sync::atomic::{AtomicBool, Ordering};
pub type Header = [u8; 16];
pub const GAP: i64 = 4; pub const VMAX: u64 = 1 << 51; pub const CLS: [usize; 3] = [0, 80, 528]; pub const BLOB: usize = 1616; pub const TOK: usize = 120; pub const NONE: u64 = !0;
static SMALL: AtomicBool = AtomicBool::new(false);
/// Tests: 4 device numbers and 2 handles per class, so that a restore is quick.
pub fn small() { SMALL.store(true, Ordering::Relaxed) }
pub fn nd() -> u64 { if SMALL.load(Ordering::Relaxed) { 4 } else { 16 } }
fn need(name: &'static str, ok: bool) -> bool { !on(name) || ok }
pub trait Arg { fn b(&self) -> Vec<u8>; }
impl Arg for u64 { fn b(&self) -> Vec<u8> { self.to_le_bytes().into() } } impl Arg for Dg { fn b(&self) -> Vec<u8> { bytes(self) } } impl Arg for &str { fn b(&self) -> Vec<u8> { self.as_bytes().into() } }
impl Arg for &[u8] { fn b(&self) -> Vec<u8> { self.to_vec() } } impl Arg for Header { fn b(&self) -> Vec<u8> { self.to_vec() } }
pub fn enc(a: &[&dyn Arg]) -> Vec<u8> { let mut o = vec![]; for x in a { let b = x.b(); o.extend((b.len() as u32).to_le_bytes()); o.extend(b); } o }
thread_local!(static N: std::cell::Cell<u64> = const { std::cell::Cell::new(0) });
/// Keccak permutations made by xof on this thread (those inside ML-KEM are not counted)
pub fn perms() -> u64 { N.get() }
fn xof(x: &[u8], n: usize) -> Vec<u8> { use shake::digest::{ExtendableOutput, Update, XofReader}; N.set(N.get() + 1 + (x.len() / 136 + n.saturating_sub(1) / 136) as u64); let mut h = shake::Shake256::default(); h.update(x); let mut o = vec![0; n]; h.finalize_xof().read(&mut o); o }
pub fn fn_(k: &Dg, t: &str, a: &[&dyn Arg], n: usize) -> Vec<u8> { xof(&[enc(&[&"H2", &t, k]), enc(a)].concat(), n) }
pub fn dg(b: &[u8]) -> Dg { words(&b[..32]).try_into().unwrap() }
pub fn f(k: &Dg, t: &str, a: &[&dyn Arg]) -> Dg { dg(&fn_(k, t, a, 32)) }
fn g(t: &str, a: &[&dyn Arg], n: usize) -> Vec<u8> { xof(&[enc(&[&"G", &t]), enc(a)].concat(), n) }
fn xor(a: &[u8], b: &[u8]) -> Vec<u8> { a.iter().zip(b).map(|(x, y)| x ^ y).collect() }
pub fn siv(k: &Dg, tag: &str, ad: &[u8], p: &[u8]) -> Vec<u8> { let m = fn_(k, "mac", &[&tag, &ad, &p], 16); let c = xor(p, &fn_(k, "pad", &[&tag, &&m[..]], p.len())); [m, c].concat() }
pub fn unsiv(name: &'static str, k: &Dg, tag: &str, ad: &[u8], c: &[u8]) -> Option<Vec<u8>> { let m = c.get(..16)?; let p = xor(&c[16..], &fn_(k, "pad", &[&tag, &m], c.len() - 16)); need(name, fn_(k, "mac", &[&tag, &ad, &&p[..]], 16) == m).then_some(p) }
#[derive(Clone)] struct Tree { name: &'static str, d: u64, node: HashMap<(u64, u64), Dg> }
impl Tree { fn new(k: &Dg, name: &'static str, d: u64) -> Tree { Tree { name, d, node: [((!0, 0), *k)].into() } }
    fn node(&mut self, i: u64, y: u64) -> Dg { if let Some(x) = self.node.get(&(i, y)) { return *x; } let x = if i == 0 { f(self.node.get(&(!0, 0)).unwrap_or(&Z), "root", &[&self.name]) } else { f(&self.node(i - 1, y >> 1), "ggm", &[&self.name, &i, &y]) }; self.node.insert((i, y), x); x }
    /// the nodes that cover y and everything after it
    fn suffix(&mut self, y: u64) -> Tree { let d = self.d; let z = y.trailing_zeros().min(d as u32) as u64; let mut n = vec![(d - z, y >> z)]; n.extend((1..d - z + (z < d) as u64).map(|i| (i, y >> (d - i))).filter(|x| x.1 & 1 == 0).map(|x| (x.0, x.1 + 1))); Tree { name: self.name, d, node: n.into_iter().map(|x| (x, self.node(x.0, x.1))).collect() } }
    fn at(&mut self, y: u64) -> Dg { self.node(self.d, y & ((1 << self.d) - 1)) } }
fn fe(k: &Dg, p: u64, inv: bool) -> u64 { let m = (1 << 27) - 1; let r = |i: u64, x: u64| words(&fn_(k, "f", &[&i, &x], 4))[0] & m; let (mut a, mut b) = (p >> 27, p & m);
    for i in 0..4 { if inv { (a, b) = (b ^ r(3 - i, a), a) } else { (a, b) = (b, a ^ r(i, b)) } } a << 27 | b }
/// t, chk, w
pub fn parse(h: &Header) -> (u64, u64, u64) { let w = words(h); (w[0], w[1] >> 54, w[1] & ((1 << 54) - 1)) }
pub fn header(t: u64, w: u64) -> Header { bytes(&[t, w])[..].try_into().unwrap() }
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Note { pub a: u64, pub v: u64, pub rcm: Dg, pub pk: Dg }
impl Note { pub fn cm(&self) -> Dg { hk("cm", &[&[1, self.a, self.v][..], &self.rcm, &self.pk, &[0; 4]].concat()) }
    pub fn derive(k: &Dg, h: &Header, pk: &Dg, a: u64, v: u64) -> Note { Note { a, v, pk: *pk, rcm: f(k, "rcm", &[h, pk, &a, &v]) } } }
/// One stream record: e = epoch of the expiry; mode 0 proved, 1 mint.
#[derive(Clone, Copy, Debug, PartialEq)] pub struct Out { pub x: Dg, pub hdr: Header, pub e: u64, pub mode: u64, pub amt: u64 }
impl Out { pub fn stream_len(&self) -> usize { 48 + if self.mode == 1 { 7 } else if self.amt > 0 { 3 } else { 0 } } }
#[derive(Clone, Debug, PartialEq)] pub struct Made { pub note: Note, pub hdr: Header, pub k: Dg }
impl Made { pub fn new(k: Dg, tc: (u64, u64), pk: &Dg, a: u64, v: u64, mode: u64, cls: u64) -> Made { assert!(v < VMAX && cls < 4); let hdr = header(tc.0, tc.1 << 54 | fe(&k, v << 3 | mode << 2 | cls, false)); Made { note: Note::derive(&k, &hdr, pk, a, v), hdr, k } } }
/// Returns the note, its value and its memo class; also the check of a disclosure.
pub fn open_note(k: &Dg, pk: &Dg, o: &Out, assets: &[u64], own: bool) -> Option<(Note, u64, usize)> { let p = fe(k, parse(&o.hdr).2, true); let v = p >> 3; if !need("chan.recv.mode", p >> 2 & 1 == o.mode) || p & 3 == 3 { return None; }
    if !if o.mode == 1 { need("chan.recv.mint", v == 0) } else { need("chan.recv.full", own || o.amt == 0) && o.amt <= v } { return None; }
    let n = assets.iter().filter(|a| o.mode == 0 || need("chan.recv.mint.asset", **a == 0)).map(|a| Note::derive(k, &o.hdr, pk, *a, v)).find(|n| need("chan.recv.cm", n.cm() == o.x))?; Some((n, if o.mode == 1 { o.amt } else { v - o.amt }, p as usize & 3)) }
fn place(x: &Dg, w0: &Dg, j: usize) -> Vec<u8> { if on("chan.memo.place") { enc(&[x, w0, &(j as u64)]) } else { vec![] } }
pub fn seal_memo(k: &Dg, x: &Dg, w0: &Dg, j: usize, m: &[u8]) -> Vec<u8> { siv(k, "memo", &place(x, w0, j), m) }
pub fn open_memo(k: &Dg, x: &Dg, w0: &Dg, j: usize, c: &[u8]) -> Option<Vec<u8>> { unsiv("chan.memo.mac", k, "memo", &place(x, w0, j), c) }
pub const fn log_len(s: usize, o: usize) -> usize { 20 + 8 * s + 65 * (o - 1) }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub enum Mode { P = 80, C = 67, M = 77 }
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] pub struct Idx { pub i: u64, pub sl: u64, pub d: u64, pub cl: Mode, pub j: u64 }
impl Mode { fn of(b: u8) -> Option<Mode> { [Mode::P, Mode::C, Mode::M].into_iter().find(|m| *m as u8 == b) } pub fn lanes(self) -> u64 { if self == Mode::P { 1 } else { nd() } }
    pub fn count(self) -> u64 { if nd() == 4 { 2 } else if self == Mode::P { 4 } else { 64 } } }
impl Idx { pub fn ok(&self) -> bool { self.within(false) } pub fn within(&self, bulk: bool) -> bool { self.i < 1 << 16 && self.sl < 16 && self.d < nd() && self.j < self.cl.count() << 6 * (bulk && self.cl == Mode::C) as u32 }
    fn f(&self, k: &Dg, t: &str, n: usize) -> Vec<u8> { fn_(k, t, &[&self.i, &self.sl, &self.d, &&[self.cl as u8][..], &self.j], n) } }
pub fn deadline(i: u64) -> u64 { 16 * (i + 2) }
#[derive(Clone)] pub struct Issued { pub idx: Idx, pub eta: Dg, pub loc: Dg, pub entry: Vec<u8> }
pub fn unseal(eta: &Dg, entry: &[u8]) -> Vec<u8> { xor(entry, &g("dir", &[eta], entry.len())) }
pub fn boxes(s: &Dg, e: u64) -> Dg { dg(&g("box", &[s, &e], 32)) }
pub fn boxw(s: &Dg, e: u64, t: u64, x: &Dg) -> u64 { words(&g("boxw", &[s, &e, &t, x], 8))[0] }
pub struct Opened { pub k: Dg, pub pk: Dg, pub s: Dg, pub i: u64, pub cl: Mode, pub blob: Vec<u8> }
fn cap(net: u64, body: &[u8]) -> Dg { dg(&if net > 0 && on("chan.net") { g("cap", &[&body, &net], 32) } else { g("cap", &[&body], 32) }) }
pub fn open(eta: &Dg, body: &[u8], coins: &Dg, epoch: u64) -> Option<Opened> { open_on(0, eta, body, coins, epoch) }
pub fn open_on(net: u64, eta: &Dg, body: &[u8], coins: &Dg, epoch: u64) -> Option<Opened> { let cl = Mode::of(*body.first()?)?; if body.len() != 69 + 1568 * (cl != Mode::P) as usize || !need("chan.open.cap", cap(net, body) == *eta) { return None; }
    let (i, pk, s) = (words(&body[1..5])[0], dg(&body[5..]), dg(&body[37..])); if !need("chan.open.deadline", 16 * i <= epoch && epoch < deadline(i)) { return None; } if cl == Mode::P { return Some(Opened { k: dg(&g("keyP", &[&s], 32)), pk, s, i, cl, blob: vec![] }); }
    let coins = &f(coins, "coin", &[&(epoch * (cl == Mode::M) as u64)]); let (c, ss) = mk::EncapsulationKey::new(&body[69..].try_into().unwrap()).ok()?.encapsulate_deterministic(&fn_(coins, "kem", &[eta], 32)[..].try_into().unwrap()); let (nu, st) = (f(coins, "nu", &[eta]), epoch * (cl == Mode::M) as u64);
    let (k, conf) = handshake(&s, &nu, st, &c, &ss); Some(Opened { k, pk, s, i, cl, blob: [&bytes(&nu), &st.to_le_bytes()[..4 * (cl == Mode::M) as usize], &c, &conf].concat() }) }
/// The channel key comes from the encapsulated key; the tag under s lets only holders of the handle open a channel.
fn handshake(s: &Dg, nu: &Dg, st: u64, c: &[u8], ss: &[u8]) -> (Dg, Vec<u8>) { let k = dg(&g("key", &[nu, &st, &c, &ss], 32)); (k, g("conf", &[s, &k, nu, &st, &c], 16)) }
/// Plaintext of a device's token.
#[derive(Clone, Copy)] pub struct Tok { pub eta: Dg, pub k: Dg, pub pk: Dg, pub last: u64, pub d: u64, pub cl: Mode }
impl Tok { pub fn seal(&self, dev: &Dg, pol: &Dg) -> Vec<u8> { siv(dev, "tok", &bytes(pol), &bytes(&[&self.eta[..], &self.k, &self.pk, &[self.last | self.d << 32 | (self.cl as u64) << 40]].concat())) }
    pub fn open(dev: &Dg, pol: &Dg, c: &[u8]) -> Option<Tok> { if c.len() != TOK { return None; } let p = unsiv("dev.pay.token", dev, "tok", &bytes(pol), c)?; Some(Tok { eta: dg(&p), k: dg(&p[32..]), pk: dg(&p[64..]), last: words(&p[96..100])[0], d: p[100] as u64, cl: Mode::of(p[101])? }) } }
#[derive(Clone)] pub struct Chan { view: Tree, det: Tree }
impl Chan { pub fn new(k: &Dg) -> Chan { Chan { view: Tree::new(k, "view", 20), det: Tree::new(k, "cdet", 20) } }
    pub fn k(&mut self, e: u64, l: u64, m: u64) -> Dg { f(&self.view.at(e), "k", &[&l, &m]) } pub fn tc(&mut self, e: u64, l: u64, m: u64) -> (u64, u64) { let z = words(&fn_(&self.det.at(e), "t", &[&l, &m], 10)); (z[0], z[1] & 1023) }
    pub fn build(&mut self, pk: &Dg, (e, l, m): (u64, u64, u64), a: u64, v: u64, mode: u64, cls: u64) -> Made { Made::new(self.k(e, l, m), self.tc(e, l, m), pk, a, v, mode, cls) } }
/// The paying host's counters; it holds no channel key.
#[derive(Clone)] pub struct Payer { pub i: u64, pub cl: Mode, pub d: u64, nxt: HashMap<(u64, u64), i64>, fin: HashMap<(u64, u64), i64>, pub paid: bool }
impl Payer { pub fn new(i: u64, cl: Mode, d: u64) -> Payer { Payer { i, cl, d, nxt: HashMap::new(), fin: HashMap::new(), paid: false } }
    pub fn take(&mut self, e: u64, d: u64) -> Option<(u64, u64, u64)> { let l = if on("chan.send.lane") { (d + nd() - self.d) % nd() } else { 0 }; let m = self.nxt.entry((e, l)).or_default();
        (l < self.cl.lanes() && need("chan.send.deadline", self.paid || e < deadline(self.i)) && need("chan.send.last", e <= deadline(self.i) + 128) && need("chan.send.gap", *m <= self.fin.get(&(e, l)).unwrap_or(&-1) + GAP)).then(|| { *m += 1; (e, l, *m as u64 - 1) }) }
    pub fn settle(&mut self, t: (u64, u64, u64)) { let x = self.fin.entry((t.0, t.1)).or_insert(-1); *x = (*x).max(t.2 as i64); self.paid = true; } }
#[derive(Clone, Copy, Debug, PartialEq)] pub enum Rec { Pad, Payee { k: Dg, pk: Dg }, Chan { k: Dg, pk: Dg, cl: Mode, odd: u8 }, Accepted { idx: Idx, st: u64, k: Dg }, Ck { pos: u64, c: u64 } }
#[derive(Clone, Debug, PartialEq, Default)] pub struct Log { pub kc: u8, pub lo: u16, pub hi: u16, pub d: u8, pub claim: bool, pub sync: bool, pub pos: Vec<u64>, pub recs: Vec<Rec> }
impl Log { pub fn encode(&self) -> Vec<u8> { let mut m = (self.kc as u32 | (self.lo as u32) << 4 | (self.hi as u32) << 14 | (self.d as u32 & 15) << 24 | (self.claim as u32) << 28 | (self.sync as u32) << 29).to_le_bytes().to_vec(); m.extend(bytes(&self.pos));
        for r in &self.recs { let n = m.len(); match *r { Rec::Pad => {} Rec::Payee { k, pk } => { m.push(1); m.extend(bytes(&[k, pk].concat())) } Rec::Chan { k, pk, cl, odd } => { m.push(match cl { Mode::C => 2, Mode::P => 3 | 8, Mode::M => 3 | 16 } | odd << 7); m.extend(bytes(&[k, pk].concat())) }
            Rec::Accepted { idx: x, st, k } => { m.push(4); m.extend(&(x.i & 0xffff | (x.sl & 255) << 16 | (x.d & 255) << 24 | x.j << 32).to_le_bytes()[..6]); m.extend((st as u32).to_le_bytes()); m.extend(bytes(&k)) } Rec::Ck { pos, c } => { m.push(5); m.extend(bytes(&[pos, c])) } } m.resize(n + 65, 0); } m }
    fn decode(m: &[u8], s: usize) -> Log { let h = words(&m[..4])[0]; Log { kc: (h & 15) as u8, lo: (h >> 4 & 1023) as u16, hi: (h >> 14 & 1023) as u16, d: (h >> 24 & 15) as u8, claim: h >> 28 & 1 == 1, sync: h >> 29 & 1 == 1, pos: words(&m[4..4 + 8 * s]),
        recs: m[4 + 8 * s..].chunks(65).map(|c| { let (k, pk) = (dg(&c[1..]), dg(&c[33..])); match c[0] & 7 { 1 => Rec::Payee { k, pk }, 2 | 3 => Rec::Chan { k, pk, cl: [Mode::C, Mode::P, Mode::M, Mode::M][(c[0] >> 3 & 3) as usize], odd: c[0] >> 7 },
            4 => Rec::Accepted { idx: Idx { i: k[0] & 0xffff, sl: c[3] as u64, d: c[4] as u64, cl: Mode::M, j: k[0] >> 32 & 0xffff }, st: words(&c[7..11])[0], k: dg(&c[11..]) }, 5 => Rec::Ck { pos: k[0], c: k[1] }, _ => Rec::Pad } }).collect() } }
    pub fn seal(&self, kp: &Dg, w0: &Dg) -> Vec<u8> { siv(kp, "log", &bytes(w0), &self.encode()) }
    /// The caller believes it only after recomputing w0.
    pub fn open(kp: &Dg, w0: &Dg, memo: &[u8], s: usize, o: usize) -> Option<Log> { Some(Log::decode(&unsiv("chan.log.mac", kp, "log", &bytes(w0), memo.get(..log_len(s, o))?)?, s)) }
    pub fn theta(&self, kp: &Dg, class: u64, hdrs: &[Header], pins: &[Dg], lk: &Dg) -> Dg { let mut b = enc(&[&class, &(pins.len() as u64), &(hdrs.len() as u64)]);
        for (j, h) in hdrs.iter().enumerate() { b.extend(enc(&[&if j > 0 && matches!(self.recs.get(j - 1), Some(Rec::Chan { cl: Mode::C, .. })) { header(parse(h).0, 0) } else { *h }])); } for p in pins { b.extend(enc(&[p])); } b.extend(enc(&[lk, &&self.encode()[..]]));
        f(kp, "th", &[&blake2b_simd::Params::new().hash_length(32).hash(&b).as_bytes()]) } }
pub fn dummy(kp: &Dg, j: usize) -> (Header, Note) { let z = fn_(kp, "dum", &[&(j as u64)], 80); (z[..16].try_into().unwrap(), Note { a: 0, v: 0, rcm: dg(&z[16..]), pk: dg(&z[48..]) }) }
pub fn ctr(kp: &Dg, l: usize) -> u64 { f(kp, "ctr", &[&(l as u64)])[0] << 8 >> 8 }
#[derive(Clone)] pub struct Keys { pub pol: Dg, /** the upgrade word */ pub uw: Dg, pub net: u64, t: [Tree; 7] }
#[derive(Clone, Debug)] pub struct Found { pub note: Note, pub nk: Dg, pub val: u64, pub cls: usize, pub k: Dg, pub idx: Option<Idx> }
impl Keys { pub fn new(vs: &Dg, pol: Dg, uw: Dg) -> Keys { Keys { pol, uw, net: 0, t: ["own", "chg", "det", "log", "self", "ik", "nt"].map(|n| Tree::new(vs, n, if n.len() == 2 { 16 } else { 20 })) } }
    /// nodes from an epoch on, without the view seed
    pub fn export(&mut self, e: u64) -> Keys { Keys { t: std::array::from_fn(|i| self.t[i].suffix(if i < 5 { e } else { (e / 16).saturating_sub(10) })), ..*self } } pub fn holds(&self, x: &Dg) -> bool { self.t.iter().any(|t| t.node.values().any(|y| y == x)) }
    fn bind(&self, nks: &Dg) -> Dg { f(nks, "nk", &[&self.pol, &self.uw]) } pub fn pk_of(&self, nk: &Dg) -> Dg { hk("pk", &[*nk, self.pol].concat()) }
    pub fn nk(&mut self, x: &Idx) -> Dg { let k = dg(&x.f(&self.t[6].at(x.i), "nks", 32)); self.bind(&k) } pub fn s(&mut self, x: &Idx) -> Dg { dg(&x.f(&self.t[5].at(x.i), "s", 32)) }
    fn dk(&mut self, x: &Idx) -> mk::DecapsulationKey { mk::DecapsulationKey::from_seed(x.f(&self.t[5].at(x.i), "kg", 64)[..].try_into().unwrap()) }
    pub fn issue(&mut self, x: &Idx) -> Issued { let nk = self.nk(x); let mut b = [&[x.cl as u8][..], &(x.i as u32).to_le_bytes(), &bytes(&self.pk_of(&nk)), &bytes(&self.s(x))].concat(); if x.cl != Mode::P { b.extend(self.dk(x).encapsulation_key().to_bytes().as_slice()); }
        let eta = cap(self.net, &b); Issued { idx: *x, eta, loc: dg(&g("loc", &[&eta], 32)), entry: unseal(&eta, &b) } }
    /// channel key and, in mode M, the start epoch
    pub fn accept(&mut self, x: &Idx, b: &[u8]) -> Option<(Dg, u64)> { let n = 4 * (x.cl == Mode::M) as usize; if b.len() != BLOB + n { return None; } let (s, nu) = (self.s(x), dg(b)); let c = &b[32..b.len() - 16]; let st = if n > 0 { words(&c[..4])[0] } else { 0 };
        let ss = self.dk(x).decapsulate(&c[n..].try_into().unwrap()); let (k, conf) = handshake(&s, &nu, st, &c[n..], &ss); need("chan.accept.conf", conf == b[b.len() - 16..]).then_some((k, st)) }
    pub fn own_nk(&mut self, e: u64, t: u64) -> Dg { let k = f(&self.t[0].at(e), "nks", &[&t]); self.bind(&k) } fn chk(&mut self, e: u64, t: u64) -> u64 { f(&self.t[2].at(e), "chk", &[&t])[0] & 1023 }
    pub fn own_t(&mut self, e: u64, d: u64, m: u64) -> u64 { f(&self.t[4].at(e), "t", &[&d, &m])[0] } pub fn part(&mut self, e: u64, t0: u64) -> Dg { f(&self.t[3].at(e), "part", &[&t0]) }
    pub fn own_output(&mut self, e: u64, t: u64, a: u64, v: u64, mode: u64, cls: u64) -> Made { let (nk, c) = (self.own_nk(e, t), self.chk(e, t)); Made::new(f(&self.t[1].at(e), "k", &[&t]), (t, c), &self.pk_of(&nk), a, v, mode, cls) }
    pub fn open_own(&mut self, o: &Out, assets: &[u64]) -> Option<Found> { let (t, c, _) = parse(&o.hdr); if self.chk(o.e, t) != c { return None; } let (k, nk) = (f(&self.t[1].at(o.e), "k", &[&t]), self.own_nk(o.e, t)); let (note, val, cls) = open_note(&k, &self.pk_of(&nk), o, assets, true)?; Some(Found { note, nk, val, cls, k, idx: None }) } }
#[derive(Clone)] struct Rx { k: Dg, ch: Chan, idx: Idx, start: u64, paid: bool, top: HashMap<(u64, u64), (i64, i64)> }
/// Credits final blocks in chain order.
#[derive(Clone)] pub struct Receiver { pub keys: Keys, rx: Vec<Rx>, probe: HashMap<(u64, u64, u64), Vec<(usize, u64, u64)>>, open: HashSet<u64>, watch: Vec<(Idx, Dg)>, tags: HashMap<(u64, u64), usize>, used: HashSet<Idx>, pub assets: Vec<u64>, /** mailbox channels without a final checkpoint */ pub to_log: Vec<Rec>, pub fetched: usize }
impl Receiver { pub fn new(keys: Keys) -> Receiver { Receiver { keys, rx: vec![], probe: HashMap::new(), open: HashSet::new(), watch: vec![], tags: HashMap::new(), used: HashSet::new(), assets: vec![0], to_log: vec![], fetched: 0 } }
    pub fn issue(&mut self, epoch: u64, d: u64, cl: Mode) -> Option<Idx> { let x = (0..cl.count()).map(|j| Idx { i: epoch / 16, sl: epoch % 16, d, cl, j }).find(|x| !self.used.contains(x))?; self.used.insert(x); self.watch(x); Some(x) }
    pub fn watch(&mut self, x: Idx) { let s = self.keys.s(&x); if x.cl == Mode::P { self.add(dg(&g("keyP", &[&s], 32)), x, 16 * x.i); } else { self.watch.push((x, s)); for e in self.open.clone() { self.tag(self.watch.len() - 1, e); } } }
    pub fn watch_all(&mut self, now: u64) { for i in 0..=now / 16 { for sl in 0..16 { for d in 0..nd() { for cl in [Mode::C, Mode::P] { for j in 0..cl.count() { self.watch(Idx { i, sl, d, cl, j }); } } } } } }
    fn tag(&mut self, n: usize, e: u64) { let (x, s) = self.watch[n]; if x.cl == Mode::C && 16 * x.i <= e && e <= deadline(x.i) { for t in boxes(&s, e) { self.tags.insert((e, t), n); } } }
    /// true if new, or if it now starts earlier
    pub fn add(&mut self, k: Dg, idx: Idx, start: u64) -> bool { if let Some(r) = self.rx.iter_mut().find(|r| r.k == k && r.idx == idx) { let b = start < r.start; r.start = r.start.min(start); return b; }
        self.rx.push(Rx { k, ch: Chan::new(&k), idx, start, paid: false, top: HashMap::new() }); for e in self.open.clone() { self.fill(self.rx.len() - 1, e); } true }
    fn fill(&mut self, i: usize, e: u64) { let r = &mut self.rx[i]; let d = deadline(r.idx.i); if e < r.start || !need("chan.recv.deadline", r.paid || e < d) || !need("chan.recv.last", e <= d + 128) { return; }
        for l in 0..r.idx.cl.lanes() { let x = r.top.entry((e, l)).or_insert((-1, 0)); let b = x.0 + GAP + 9 * !on("chan.recv.gap") as i64; for m in x.1..=b { let t = r.ch.tc(e, l, m as u64); self.probe.entry((e, t.0, t.1)).or_default().push((i, l, m as u64)); } x.1 = b + 1; } }
    pub fn mailbox(&mut self, x: &Idx, b: &[u8], tip: u64) -> bool { let Some((k, st)) = self.keys.accept(x, b) else { return false }; if x.cl != Mode::M || !need("chan.mail.start", tip <= st + 2 && 16 * x.i <= st && st < deadline(x.i)) { return false; } let new = self.add(k, *x, st); if new { self.to_log.push(Rec::Accepted { idx: *x, st, k }); } new }
    /// One final block of epoch x; memo fetches the memo of the part that holds an output.
    pub fn scan(&mut self, x: u64, outs: &[Out], memo: &dyn Fn(usize) -> Vec<u8>) -> Vec<(usize, Found)> { let (mut f, mut up, mut new) = (vec![], vec![], vec![]);
        if self.open.iter().any(|e| *e < x) { self.open.retain(|e| *e >= x); self.probe.retain(|k, _| k.0 >= x); self.tags.retain(|k, _| k.0 >= x); for r in &mut self.rx { r.top.retain(|k, _| k.0 >= x); } }
        for e in x..=x + 1 { if self.open.insert(e) { for i in 0..self.rx.len() { self.fill(i, e); } for n in 0..self.watch.len() { self.tag(n, e); } } }
        for (n, o) in outs.iter().enumerate() { if let Some(y) = self.keys.open_own(o, &self.assets) { f.push((n, y)); continue; } let (t, c, _) = parse(&o.hdr);
            if let Some((idx, s)) = self.tags.get(&(o.e, t)).map(|i| self.watch[*i]) { if o.mode == 0 && need("chan.car.epoch", 16 * idx.i <= x && x < deadline(idx.i)) && need("chan.car.mac", words(&o.hdr)[1] == boxw(&s, o.e, t, &o.x)) { self.fetched += 1; let m = memo(n);
                if let Some(k) = m.len().checked_sub(BLOB + TOK).and_then(|a| self.keys.accept(&idx, &m[a..a + BLOB])) { if on("chan.car.next") { new.push((k.0, idx)) } else { self.add(k.0, idx, x); } } } }
            for (i, l, m) in self.probe.get(&(o.e, t, c)).cloned().unwrap_or_default() { let r = &mut self.rx[i]; let (k, nk) = (r.ch.k(o.e, l, m), self.keys.nk(&r.idx)); if !need("chan.recv.start", x + (r.idx.cl == Mode::P) as u64 >= r.start) { continue; }
                if let Some((note, val, cls)) = open_note(&k, &self.keys.pk_of(&nk), o, &self.assets, false) { up.push((i, o.e, l, m)); f.push((n, Found { note, nk, val, cls, k, idx: Some(r.idx) })); break; } } }
        for (i, e, l, m) in up { let r = &mut self.rx[i]; let t = r.top.get_mut(&(e, l)).unwrap(); t.0 = t.0.max(m as i64); r.paid = true; for e in x..=x + 1 { self.fill(i, e); } } for (k, i) in new { self.add(k, i, x); } f } }
