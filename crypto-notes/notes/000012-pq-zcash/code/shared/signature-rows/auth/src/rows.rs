//! ML-DSA with stock or shared-matrix keys: keys, device, host witness, circuit rows.
use crate::*; use prover::{circuit::*, region::Region}; use mldsa::{native, stock, Gad, ctx, ctx_lane, RHO0}; use std::sync::Arc;
pub const D_AK: u64 = D_CERT + 2;
pub struct Ml { pub g: Gad, pub r: Arc<Region>, pub rows: usize, lay: u64 }
impl std::fmt::Debug for Ml { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "ml") } }
impl Ml { pub fn new(set: usize, var: usize, rows: usize, par: bool, sh: &Shape) -> &'static Ml { let mut g = Gad::rows(if set == 65 { native::S65 } else { native::S87 }, var, par, rows); g.r.place(sh); let probe = native::keygen(&g.s, &[0; 32], Some(if g.shared() { &RHO0 } else { &[0; 32] })).0; let lay = h2("ml.lay", &bytes(&[&g.key_words(&native::key(&g.s, &probe))[..], &[ctx_lane(0)]].concat()))[0]; let r = Arc::new(std::mem::take(&mut g.r)); Box::leak(Box::new(Ml { lay, g, r, rows })) }
    /// scheme, set, class, and 40 bits naming rho0, context and the key layout (export of a fixed key)
    pub fn alg(&self) -> u64 { 1 | (self.g.s.k as u64) << 8 | (self.g.var as u64) << 16 | self.lay << 24 }
    pub fn ak(&self, ty: u64, pk: &[u8]) -> Desc { assert!(!self.g.shared() || pk[..32] == RHO0, "key outside the class"); hchain("ak", D_AK, &[&[self.alg(), ty][..], &self.g.key_words(&native::key(&self.g.s, pk))].concat()) }
    /// call first
    pub fn open(&self, c: &mut Cx, w: &AuthWit) -> Vec<Kv> { let mut v = vec![!0]; for i in 0..self.rows { v.extend(&w.ml.get(i).and_then(|(k, m, s)| self.g.wit(&k.1, &k.0, m, &native::sig_decode(&self.g.s, s)?)).unwrap_or_else(|| self.g.blank())[1..]); }
        for i in 0..self.rows { v[self.g.usew() as usize + i * self.g.span] = ctx_lane((i == 0 && w.chain == 1) as u8); } for &(i, x) in &w.mlx { v[i] ^= x; } let mut o = vec![]; chk(c, "ml.region", |c| o = c.region(&self.r, &v)); o }
    pub fn verify_in(&self, c: &mut Cx, kv: &[Kv], row: usize, ty: &Kv, ak: &[Kv], m: &Dv) { let at = |i: u32| kv[i as usize + row * self.g.span].clone();
        let w: Vec<Kv> = [c.ck(self.alg()), ty.clone()].into_iter().chain(self.g.hashed().into_iter().map(at)).collect(); let d = hchain_in(c, "ak", D_AK, &[A::W(&w)]).1;
        chk(c, "ml.ak", |c| for i in 0..4 { c.eqk(&d[i], &ak[i]); }); chk(c, "ml.use", |c| { let u = ty.xor(&c.ck(TY_DIRECT)).scale(prover::field::kmul(1 << 56, prover::field::kinv(TY_DIRECT ^ TY_CHAIN))).xor(&c.ck(ctx_lane(0))); c.eqk(&at(self.g.usew()), &u) }); chk(c, "ml.msg", |c| for i in 0..4 { c.eqk(&at(self.g.msg + i as u32), &m[i]); }); } }
/// host data of one key: expanded key and the witness template
pub type MlKey = Arc<(native::Key, Vec<u64>)>;
pub struct MlSigner { sk: Vec<u8>, pub pk: Vec<u8>, pub ak: Desc, pub key: MlKey, pub ml: &'static Ml }
impl MlSigner { pub fn new(ml: &'static Ml, seed: &Dg, ty: u64) -> MlSigner { Self::at(ml, seed, 0, 0, ty) }
    /// kdom carries the network; alg carries set, class and layout
    pub fn at(ml: &'static Ml, seed: &Dg, branch: u64, index: u64, ty: u64) -> MlSigner { let xi = bytes(&h2("ml.xi", &[&bytes(&[&seed[..], &kdom("ak"), &[branch, index, ty, ml.alg(), ctx_lane(0)]].concat())[..], if ml.g.shared() { &RHO0 } else { &[0; 32] }].concat())).try_into().unwrap(); let (pk, sk) = if ml.g.shared() { native::keygen(&ml.g.s, &xi, Some(&RHO0)) } else { stock::keygen(&ml.g.s, &xi) };
        let k = native::key(&ml.g.s, &pk); let mut w = ml.g.blank(); ml.g.put_key(&mut w, &k); MlSigner { ak: ml.ak(ty, &pk), sk, pk, key: Arc::new((k, w)), ml } }
    pub fn raw(&self, m: &Dg) -> (MlKey, Dg, Vec<u8>) { self.sign(0, m) }
    pub fn secret(&self) -> &[u8] { &self.sk[128..] }
    /// valid signatures the circuit has no witness for (for variants 3 and 4 a superset: any weight omega)
    pub fn out(&self, b: &[u8]) -> bool { let (s, g) = (&self.ml.g.s, native::sig_decode(&self.ml.g.s, b).unwrap()); native::ball(s.tau, &native::h(&g.ct, hint("xof", &[136])[0] as usize)).is_none() || (3..5).contains(&self.ml.g.var) && g.h.iter().flatten().filter(|x| **x).count() == s.om }
    pub fn sign(&self, u: u8, m: &Dg) -> (MlKey, Dg, Vec<u8>) { let mut os = [0u8; 32]; std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut os).unwrap(); let r = hint("rnd", &words(&os));
        let s = (0..).map(|j| stock::sign(&self.ml.g.s, &self.sk, &bytes(&h2("ml.rnd", &bytes(&[&r[..], &[j]].concat()))).try_into().unwrap(), &ctx(u), &bytes(m))).find(|s| !self.out(s)).unwrap(); assert!(stock::verify(&self.ml.g.s, &self.pk, &ctx(u), &bytes(m), &s)); (self.key.clone(), *m, s) }
    pub fn policy(&self) -> Policy { Policy::new(vec![Leaf { alg: self.ml.alg(), ..Leaf::always(self.ak) }], Z) }
    pub fn wit(&self, m: &Dg) -> AuthWit { let s = self.raw(m); AuthWit { ml: vec![s.clone(), s], ..AuthWit::direct(&self.policy(), 0) } }
    /// self is a chain key, d the delegate
    pub fn chained(&self, d: &MlSigner, until: u64, m: &Dg) -> AuthWit { let p = self.policy(); AuthWit { chain: 1, sub: d.ak, until2: until, ml: vec![self.sign(1, &chain_msg(&d.ak, &p.root(), until)), d.raw(m)], ..AuthWit::direct(&p, 0) } } }
