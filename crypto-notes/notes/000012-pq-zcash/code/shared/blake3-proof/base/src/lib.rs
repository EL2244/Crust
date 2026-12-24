//! Hash domains, counted native hashing, named (deletable) checks and small gadgets.
pub use prover::hash::Dg;
use prover::circuit::*;
use std::cell::{Cell, RefCell};
pub const Z: Dg = [0; 4];
/// Application tweak: tag 11 | domain (10 bits) | index (44 bits). Domains below 32 belong to the policy tree.
/// With the feature "tower", the ledger's trees, covers and key chains are in family 3: subtag (4) | zero (42) | level (8).
pub const fn app(dom: u64, idx: u64) -> u64 { let sub = match dom { D_FOREST => 0, D_TILE => 1 + (idx > 0) as u64, D_COV => 3, D_DIR => 4, D_STREAM => 5, _ => 16 };
    if prover::hash::TOWER && sub < 16 { assert!(idx < 256); 3 << 54 | sub << 50 | idx } else { 11 << 54 | dom << 44 | idx } }
/// Block i of a chain. With "tower", E, stmt and agg are in family 4: domain (4) | zero (33) | last (1) | i (16).
pub const fn chain_tweak(dom: u64, last: bool, i: u64) -> u64 { let d = match dom { D_E => 0, D_STMT => 1, D_AGG => 2, _ => 16 };
    if prover::hash::TOWER && d < 16 { assert!(i < 1 << 16); 4 << 54 | d << 50 | (last as u64) << 16 | i } else { app(dom, (last as u64) << 43 | i) } }
macro_rules! doms { ($($n:ident = $v:expr),*) => { $(pub const $n: u64 = $v;)* } }
doms!(D_TILE = 32, D_FOREST = 33, D_COV = 34, D_DIR = 35, D_E = 36, D_STMT = 37, D_STREAM = 38, D_AGG = 39, D_STAMP = 40, D_CERT = 41); // certificates use D_CERT and D_CERT + 1, key digests of signature rows D_CERT + 2, the one-call signer D_CERT + 3
thread_local!(static N: Cell<u64> = const { Cell::new(0) }; static OFF: RefCell<Vec<String>> = const { RefCell::new(vec![]) }; static SEEN: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) }; static BAD: RefCell<Vec<&'static str>> = const { RefCell::new(vec![]) });
pub fn count<T>(f: impl FnOnce() -> T) -> (T, u64) { let a = N.get(); let r = f(); (r, N.get() - a) }
/// One compression of up to 12 words (4 key, 8 message), zero padded.
pub fn hw(t: u64, w: &[u64]) -> Dg { assert!(w.len() <= 12); N.set(N.get() + 1); let g = |i: usize| *w.get(i).unwrap_or(&0); prover::hash::h(t, &std::array::from_fn(g), &std::array::from_fn(|i| g(4 + i))) }
pub fn h3(t: u64, a: &Dg, b: &Dg, c: &Dg) -> Dg { N.set(N.get() + 1); prover::hash::h3(t, a, b, c) }
/// Chain: 12 words, then 8 per call; the tweak index holds the total length and the call number.
pub fn chain(dom: u64, w: &[u64]) -> Dg { let n = w.len() as u64; assert!(n < 1 << 24); let mut s = hw(app(dom, n << 20), &w[..w.len().min(12)]);
    for (i, c) in w[w.len().min(12)..].chunks(8).enumerate() { s = hw(app(dom, n << 20 | i as u64 + 1), &[&s[..], c].concat()); } s }
pub fn chain_in(c: &mut Cx, dom: u64, w: &[Kv]) -> Dv { let n = w.len() as u64; let mut s = c.hw(app(dom, n << 20), &w[..w.len().min(12)]);
    for (i, ch) in w[w.len().min(12)..].chunks(8).enumerate() { s = c.hw(app(dom, n << 20 | i as u64 + 1), &[&s[..], ch].concat()); } s }
pub fn words(b: &[u8]) -> Vec<u64> { b.chunks(8).map(|c| { let mut x = [0; 8]; x[..c.len()].copy_from_slice(c); u64::from_le_bytes(x) }).collect() }
pub fn bytes(w: &[u64]) -> Vec<u8> { w.iter().flat_map(|x| x.to_le_bytes()).collect() }
/// Mutation testing: run f with the named checks deleted on this thread.
pub fn without<T>(names: &[&str], f: impl FnOnce() -> T) -> T { let old = OFF.replace(names.iter().map(|s| s.to_string()).collect()); let r = f(); OFF.set(old); r }
pub fn on(name: &'static str) -> bool { SEEN.with_borrow_mut(|s| if !s.contains(&name) { s.push(name) }); OFF.with_borrow(|o| !o.iter().any(|x| x == name)) }
pub fn seen() -> Vec<&'static str> { SEEN.with_borrow(|s| s.clone()) }
/// Names of the checks that failed since the last call (exact in native mode).
pub fn failed() -> Vec<&'static str> { BAD.take() }
/// Native named check: true if it holds or is deleted.
pub fn need(name: &'static str, ok: bool) -> bool { let r = ok || !on(name); on(name); if !r { BAD.with_borrow_mut(|b| if b.len() < 256 { b.push(name) }); } r }
/// Named group of circuit constraints.
pub fn chk(c: &mut Cx, name: &'static str, f: impl FnOnce(&mut Cx)) { if on(name) { let was = c.ok; c.ok = true; f(c); if !c.ok { BAD.with_borrow_mut(|b| b.push(name)); } c.ok &= was; } }
pub fn bit(c: &mut Cx, name: &'static str, v: u64) -> Kv { let b = c.word(v); chk(c, name, |c| c.enforce(b.f(), b.f(), b.f())); b }
pub fn not(c: &Cx, b: &Kv) -> Kv { b.xor(&c.ck(1)) }
fn pk3(w: &[Kv]) -> Fv { let mut v = w.to_vec(); v.resize(3, Kv::default()); Fv::pack(&v) }
/// g * (x - y) = 0 word by word
pub fn eq_if(c: &mut Cx, g: &Kv, x: &[Kv], y: &[Kv]) { let d: Vec<Kv> = x.iter().zip(y).map(|(a, b)| a.xor(b)).collect(); for ch in d.chunks(3) { c.enforce(g.f(), &pk3(ch), &Fv::default()); } }
/// if b { y } else { x }
pub fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> { let mut o = vec![];
    for (x, y) in x.chunks(3).zip(y.chunks(3)) { let d: Vec<Kv> = x.iter().zip(y).map(|(p, q)| p.xor(q)).collect(); let m: Vec<Kv> = d.iter().map(|e| c.word(prover::field::kmul(b.v(), e.v()))).collect();
        c.enforce(b.f(), &pk3(&d), &pk3(&m)); o.extend(m.iter().zip(x).map(|(p, q)| p.xor(q))); } o }
pub fn seld(c: &mut Cx, b: &Kv, x: &Dv, y: &Dv) -> Dv { let v = sel(c, b, x, y); std::array::from_fn(|i| v[i].clone()) }
pub fn and(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { c.alu(x, y, &Kv::default()).2 }
pub fn andc(c: &mut Cx, x: &Kv, m: u64) -> Kv { let m = c.ck(m); and(c, x, &m) }
/// bit [x <= y], one word
pub fn leq(c: &mut Cx, x: &Kv, y: &Kv) -> Kv { let l = c.less(&[y.clone()], &[x.clone()]); not(c, &l) }
pub fn val(d: &Dv) -> Dg { std::array::from_fn(|i| d[i].v()) }
/// A ternary path: (position, two siblings) per level, bottom first.
pub type Path = Vec<(u8, [Dg; 2])>;
pub fn climb(dom: u64, mut x: Dg, p: &Path) -> Dg { for (l, (i, s)) in p.iter().enumerate() { let t = app(dom, l as u64 + 1); x = match i { 0 => h3(t, &x, &s[0], &s[1]), 1 => h3(t, &s[0], &x, &s[1]), _ => h3(t, &s[0], &s[1], &x) }; } x }
pub fn climb_in(c: &mut Cx, dom: u64, x: &Dv, p: &Path, depth: usize) -> Dv { let mut x = x.clone();
    for l in 0..depth { let (i, s) = p.get(l).cloned().unwrap_or((0, [Z; 2])); let (e1, e2) = (bit(c, "path.bit", (i == 1) as u64), bit(c, "path.bit", (i == 2) as u64));
        chk(c, "path.onehot", |c| c.enforce(e1.f(), e2.f(), &Fv::default())); let t = c.ck(app(dom, l as u64 + 1)); x = c.node(&t, &x, &e1, &e2, [&s[0], &s[1]]); } x }
thread_local!(static HINT: RefCell<Vec<(&'static str, Vec<u64>)>> = const { RefCell::new(vec![]) });
/// Attack hook: replace witness words that the circuit code would derive itself.
pub fn set_hints(h: Vec<(&'static str, Vec<u64>)>) { HINT.set(h); }
pub fn hint(name: &str, v: &[u64]) -> Vec<u64> { HINT.with_borrow(|h| h.iter().find(|x| x.0 == name).map_or_else(|| v.to_vec(), |x| x.1.clone())) }
/// Cx::bits with named checks n = [bit, sum]; the digits can be hinted under the second name.
pub fn bits(c: &mut Cx, n: [&'static str; 2], w: &Kv, lo: u32, hi: u32) -> Vec<Kv> { let v = hint(n[1], &(lo..hi).map(|i| w.v() >> i & 1).collect::<Vec<_>>()); let mut s = Kv::default();
    let b: Vec<Kv> = (lo..hi).map(|i| { let b = bit(c, n[0], v[(i - lo) as usize]); s = s.xor(&b.scale(1 << i)); b }).collect(); chk(c, n[1], |c| c.eqk(&s, w)); b }
/// Deterministic test randomness.
pub struct Rng(pub Dg, pub u64);
impl Rng { pub fn new(s: u64) -> Rng { Rng([s, 1, 2, 3], 0) } pub fn dg(&mut self) -> Dg { self.1 += 1; prover::hash::h(0, &self.0, &[self.1, 0, 0, 0, 0, 0, 0, 0]) } pub fn below(&mut self, n: u64) -> u64 { self.dg()[0] % n } }
/// H_dom: standard keyed BLAKE3 on whole words (at most one chunk), key derived from the domain name.
/// The prefix "pq shielded test" separates this prototype's keys from those of other applications.
pub fn kdom(dom: &'static str) -> Dg { thread_local!(static M: RefCell<std::collections::HashMap<&'static str, Dg>> = RefCell::new(Default::default()));
    M.with_borrow_mut(|m| *m.entry(dom).or_insert_with(|| words(&blake3::derive_key(&format!("pq shielded test{dom}"), b"")).try_into().unwrap())) }
fn lf(i: usize, n: usize) -> u64 { let last = (n.max(1) - 1) / 8; (if i == last { 8 * (n - 8 * last) } else { 64 }) as u64 | (16 | (i == 0) as u64 | 10 * (i == last) as u64) << 32 }
pub fn keyed(k: &Dg, w: &[u64]) -> Dg { assert!(w.len() <= 128); let mut s = *k; for i in 0..(w.len().max(1) + 7) / 8 { N.set(N.get() + 1); s = prover::hash::compress(&s, &std::array::from_fn(|j| *w.get(8 * i + j).unwrap_or(&0)), 0, lf(i, w.len())); } s }
pub fn hk(dom: &'static str, w: &[u64]) -> Dg { keyed(&kdom(dom), w) }
pub fn prf(k: &Dg, a: u64, b: u64) -> Dg { keyed(k, &[a, b]) }
/// fresh, wired or zero message words
pub enum A<'a> { N(&'a [u64]), W(&'a [Kv]), Z(usize) }
pub fn ins<'a>(a: &[A<'a>]) -> Vec<In<'a>> { let mut v = vec![]; for x in a { match x { A::N(w) => v.extend(w.iter().map(|y| In::New(*y))), A::W(w) => v.extend(w.iter().map(In::Wire)), A::Z(n) => v.extend((0..*n).map(|_| In::Zero)) } } v }
/// keyed hash in circuit; returns the message wires and the digest
pub fn keyed_in(c: &mut Cx, k: &Dv, a: &[A]) -> (Vec<Kv>, Dv) { let v = ins(a); let n = v.len(); let mut it = v.into_iter(); let (mut s, mut o) = (k.clone(), vec![]);
    for i in 0..(n.max(1) + 7) / 8 { let l = c.ck(lf(i, n)); let k = s.clone(); let r = c.compress(&Kv::default(), &l, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } }), None); o.extend_from_slice(&r.0[4..]); s = r.1; } o.truncate(n); (o, s) }
pub fn hk_in(c: &mut Cx, dom: &'static str, a: &[A]) -> (Vec<Kv>, Dv) { let k = c.cd(&kdom(dom)); keyed_in(c, &k, a) }
/// Chain form for E and stmt: constant start key, 8 words per call, a "last" bit in the tweak.
pub fn hchain(dom: &'static str, tag: u64, w: &[u64]) -> Dg { let n = (w.len() + 7) / 8; w.chunks(8).enumerate().fold(kdom(dom), |s, (i, ch)| hw(chain_tweak(tag, i + 1 == n, i as u64), &[&s[..], ch].concat())) }
pub fn hchain_in(c: &mut Cx, dom: &'static str, tag: u64, a: &[A]) -> (Vec<Kv>, Dv) { let v = ins(a); let n = v.len(); let m = (n + 7) / 8; let mut it = v.into_iter(); let (mut s, mut o) = (c.cd(&kdom(dom)), vec![]);
    for i in 0..m { let t = c.ck(chain_tweak(tag, i + 1 == m, i as u64)); let k = s.clone(); let r = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { match it.next() { Some(In::New(x)) => In::New(x), Some(In::Wire(x)) => In::Wire(x), _ => In::Zero } })); o.extend_from_slice(&r.0[4..]); s = r.1; } o.truncate(n); (o, s) }
/// SHAKE256, native only
pub fn shake(tag: &str, x: &[u8], n: usize) -> Vec<u8> { use shake::digest::{ExtendableOutput, Update, XofReader}; let mut h = shake::Shake256::default(); h.update(&[tag.len() as u8]); h.update(tag.as_bytes()); h.update(x); let mut o = vec![0; n]; h.finalize_xof().read(&mut o); N.set(N.get() + 1 + (x.len() + tag.len() + 1) as u64 / 136); o }
pub fn h2(tag: &str, x: &[u8]) -> Dg { words(&shake(tag, x, 32)).try_into().unwrap() }
/// personalised BLAKE2b-256, native only
pub fn b2(pers: &str, x: &[u8]) -> Dg { N.set(N.get() + (x.len().max(1) as u64 + 127) / 128); words(blake2b_simd::Params::new().hash_length(32).personal(pers.as_bytes()).hash(x).as_bytes()).try_into().unwrap() }
/// The same hash on a long list of words, given in pieces.
pub struct B2(blake2b_simd::State, Vec<u8>);
impl B2 { pub fn new(pers: &str) -> B2 { B2(blake2b_simd::Params::new().hash_length(32).personal(pers.as_bytes()).to_state(), vec![]) }
    pub fn put(&mut self, w: &[u64]) { for x in w { self.1.extend_from_slice(&x.to_le_bytes()); } if self.1.len() >= 1 << 16 { self.0.update(&self.1); self.1.clear(); } }
    pub fn end(mut self) -> Dg { self.0.update(&self.1); words(self.0.finalize().as_bytes()).try_into().unwrap() } }
#[test] fn standard() { for n in [0usize, 2, 8, 9, 13, 16, 17] { let w: Vec<u64> = (0..n as u64).collect(); let k = kdom("x"); assert_eq!(bytes(&keyed(&k, &w)), blake3::keyed_hash(bytes(&k)[..].try_into().unwrap(), &bytes(&w)).as_bytes());
    let mut c = Cx::native(); assert_eq!(val(&hk_in(&mut c, "x", &[A::N(&w)]).1), keyed(&k, &w)); } }
