//! The PS slot: Rel, And, Cut, Seal, Verify. Ideal = the relation checked natively and logged.
use crate::{objects::*, relation::*, signature::*}; use base::*; use prover::circuit::*; use stamp::*; use std::collections::HashSet; use std::sync::Mutex;
/// An encoded stamp (map first) with its active digests in traversal order.
#[derive(Clone, Debug, Default, PartialEq)] pub struct St { pub bytes: Vec<u8>, pub active: Vec<Dg> }
pub trait Verifier: Sync { fn verify(&self, b: &[u8], active: &[Dg]) -> bool; fn level(&self, b: &[u8]) -> u32 { *b.get(1).unwrap_or(&255) as u32 }
    fn sealed(&self, b: &[u8]) -> bool { self.level(b) == 12 }
    /// bytes counted by the stamp byte cap, the map excluded; the ideal verifier charges a real seal's size
    fn size(&self, b: &[u8], map: usize) -> usize { if self.sealed(b) { if KEYED { 52_988 } else { 59_580 } } else { b.len() - map } }
    /// length of the durable map at the front
    fn map(&self, b: &[u8], active: &[Dg]) -> Option<usize>; }
pub trait Ps: Verifier { fn params(&self) -> &Params; fn sigs(&self) -> &Sigs; fn prove(&self, w: &Wit, fresh: &Dg) -> Result<St, Vec<&'static str>>;
    fn and(&self, v: &[St]) -> Option<St>; fn cut(&self, s: &St, keep: &mut dyn FnMut(&Dg) -> bool) -> Option<St>; fn seal(&self, s: &St) -> Option<St>; fn v(&self) -> &dyn Verifier; }
pub struct Ideal { pub p: Params, pub sg: Sigs, pub ok: Mutex<HashSet<Dg>> }
impl Ideal { pub fn new(p: &Params) -> Ideal { Ideal { p: p.clone(), sg: Sigs::Ideal, ok: Default::default() } }
    fn st(level: u8, a: Vec<Dg>) -> St { St { bytes: [&[0, level][..], &bytes(&a.concat())].concat(), active: a } } }
impl Verifier for Ideal { fn verify(&self, b: &[u8], a: &[Dg]) -> bool { let s = self.ok.lock().unwrap(); b.len() > 2 && b[2..] == bytes(&a.concat()) && a.iter().all(|d| s.contains(d)) } fn map(&self, b: &[u8], _: &[Dg]) -> Option<usize> { (b.len() >= 2).then_some(2) } }
impl Ps for Ideal { fn params(&self) -> &Params { &self.p } fn sigs(&self) -> &Sigs { &self.sg } fn v(&self) -> &dyn Verifier { self }
    fn prove(&self, w: &Wit, _: &Dg) -> Result<St, Vec<&'static str>> { let d = check(&self.p, &self.sg, w)?; self.ok.lock().unwrap().insert(d); Ok(Ideal::st(0, vec![d])) }
    fn and(&self, v: &[St]) -> Option<St> { if v.len() == 1 { return Some(v[0].clone()); } let l = v.iter().map(|s| s.bytes[1]).max()? + 1; (l <= 10 && v.iter().all(|s| self.verify(&s.bytes, &s.active))).then(|| Ideal::st(l, v.iter().flat_map(|s| s.active.clone()).collect())) }
    fn cut(&self, s: &St, keep: &mut dyn FnMut(&Dg) -> bool) -> Option<St> { let a: Vec<Dg> = s.active.iter().copied().filter(|d| keep(d)).collect(); (!a.is_empty()).then(|| Ideal::st(s.bytes[1], a)) }
    fn seal(&self, s: &St) -> Option<St> { (s.bytes[1] <= 10 && self.verify(&s.bytes, &s.active)).then(|| Ideal::st(12, s.active.clone())) } }
pub struct Real { pub p: Params, pub sg: Sigs, pub t: Tower, pub n: Count, /** tests only: prove unsatisfying witnesses too */ pub force: bool }
pub fn st(s: &Stamp) -> St { St { bytes: s.encode(), active: s.active() } }
impl Real { pub fn new(p: &Params, rows: &str, shape: &str, prof: Profile) -> Real { let sg = Sigs::new(rows); let (ci, n) = setup(p, &sg, &Shape::parse(shape)); Real { p: p.clone(), sg, t: Tower::new(vec![vec![ci]], prof), n, force: false } }
    pub fn dec(&self, s: &St) -> Option<Stamp> { self.t.decode(&s.bytes, &s.active) } }
/// The seed hashes 32 OS bytes, fresh, the key, the build and the attempt's number. prover::prove adds OS bytes of its own, the key, the shape and the whole witness (x included), and verifies before release.
pub fn prove_raw(p: &Params, sg: &Sigs, ci: &Circuit, w: &Wit, fresh: &Dg, force: bool) -> Result<([u64; 8], Vec<u64>), Vec<&'static str>> {
    let mut os = [0u8; 32]; std::fs::File::open("/dev/urandom").and_then(|mut f| std::io::Read::read_exact(&mut f, &mut os)).map_err(|_| vec!["os"])?; // both secrets meet in H2; the prover uses the result as a key
    for i in 0..8 { failed(); let mut c = Cx::new(Mode::Witness, &ci.sh); c.id = ci.id; cell(&mut c, p, sg, w); let f = failed(); if !c.ok && !force { return Err(f); } let (bad, wt) = (!c.ok, c.finish().0); let (x, s) = (wt.x, h2("ps.coin", &[&os[..], &bytes(&[*fresh, ci.vk, build(), [i, 0, 0, 0]].concat())].concat()));
        if let Some(q) = if bad { prover::prove::prove_dbg(ci, &ci.vk, wt, &s, false, &mut Default::default()) } else { prover::prove::prove(ci, &ci.vk, wt, &s, false) } { return Ok((x, q)); } } Err(vec!["prover"]) }
impl Verifier for Real { fn verify(&self, b: &[u8], a: &[Dg]) -> bool { self.t.verify_bytes(b, a) }
    fn size(&self, b: &[u8], map: usize) -> usize { b.len() - map }
    /** 12 in the wide tower, 10 in the pair tower */ fn sealed(&self, b: &[u8]) -> bool { self.level(b) as u64 >= self.t.r.node[self.t.ids.tm].as_ref().unwrap().0.lv.0 } fn map(&self, b: &[u8], a: &[Dg]) -> Option<usize> { Some(self.t.map(b, a)?.1) } }
impl Ps for Real { fn params(&self) -> &Params { &self.p } fn sigs(&self) -> &Sigs { &self.sg } fn v(&self) -> &dyn Verifier { self }
    fn prove(&self, w: &Wit, fresh: &Dg) -> Result<St, Vec<&'static str>> { let (x, q) = prove_raw(&self.p, &self.sg, self.t.circuit(0), w, fresh, self.force)?; Ok(st(&self.t.leaf(0, x[1..5].try_into().unwrap(), q))) }
    fn and(&self, v: &[St]) -> Option<St> { Some(st(&self.t.aggregate(v.iter().map(|s| self.dec(s)).collect::<Option<_>>()?)?)) }
    fn cut(&self, s: &St, keep: &mut dyn FnMut(&Dg) -> bool) -> Option<St> { let (t, n) = Tree::decode(s.bytes.get(2..)?, &mut |i| s.active.get(i).copied())?; let t = t.project(&mut |d| keep(d)); t.canonical().then(|| St { bytes: [&s.bytes[..2], &t.encode(), &s.bytes[2 + n..]].concat(), active: t.active() }) }
    fn seal(&self, s: &St) -> Option<St> { Some(st(&self.t.finalize(&self.dec(s)?, false)?)) } }
/// Tests: real level-0 proofs with no tower, so that a circuit with a deleted check is cheap to set up. A stamp is a bundle of raw proofs; unsatisfying witnesses are proved too.
pub struct Leaves { pub p: Params, pub sg: Sigs, pub ci: Circuit }
impl Leaves { pub fn new(p: &Params, rows: &str, shape: &str) -> Leaves { let sg = Sigs::new(rows); Leaves { p: p.clone(), ci: setup(p, &sg, &Shape::parse(shape)).0, sg } }
    fn split(b: &[u8]) -> Option<Vec<&[u8]>> { let (mut r, mut o) = (b.get(2..)?, vec![]); while !r.is_empty() { let n = 4 + words(r.get(..4)?)[0] as usize; o.push(r.get(..n)?); r = &r[n..]; } Some(o) } }
impl Verifier for Leaves { fn verify(&self, b: &[u8], a: &[Dg]) -> bool { Leaves::split(b).is_some_and(|v| v.len() == a.len() && v.iter().zip(a).all(|(q, d)| prover::verify::verify(&self.ci, &[1, d[0], d[1], d[2], d[3], 1, 0, 0], &words(&q[4..])).0)) } fn map(&self, b: &[u8], _: &[Dg]) -> Option<usize> { (b.len() >= 2).then_some(2) } }
impl Ps for Leaves { fn params(&self) -> &Params { &self.p } fn sigs(&self) -> &Sigs { &self.sg } fn v(&self) -> &dyn Verifier { self }
    fn prove(&self, w: &Wit, z: &Dg) -> Result<St, Vec<&'static str>> { let (x, q) = prove_raw(&self.p, &self.sg, &self.ci, w, z, true)?; Ok(St { bytes: [&[1, 0][..], &(8 * q.len() as u32).to_le_bytes(), &bytes(&q)].concat(), active: vec![x[1..5].try_into().unwrap()] }) }
    fn and(&self, v: &[St]) -> Option<St> { Some(St { bytes: [1, 1].into_iter().chain(v.iter().flat_map(|s| s.bytes[2..].to_vec())).collect(), active: v.iter().flat_map(|s| s.active.clone()).collect() }) }
    fn cut(&self, s: &St, keep: &mut dyn FnMut(&Dg) -> bool) -> Option<St> { let (a, b): (Vec<Dg>, Vec<&[u8]>) = s.active.iter().copied().zip(Leaves::split(&s.bytes)?).filter(|x| keep(&x.0)).unzip(); (!a.is_empty()).then(|| St { bytes: [&s.bytes[..2], &b.concat()].concat(), active: a }) }
    fn seal(&self, s: &St) -> Option<St> { let mut s = s.clone(); s.bytes[1] = 12; Some(s) } }
