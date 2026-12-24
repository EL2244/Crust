//! The SIG slot: real rows (crate sigrows) or an ideal signature (a process-wide log; native checks only).
use base::*; use prover::circuit::*; use std::collections::HashMap; use std::sync::{Mutex, OnceLock};
pub enum Sigs { Ideal, Real(sigrows::Rows, OnceLock<(Dg, Sig)>) }
pub struct Key { pub ak: Dg, sk: Dg, r: Option<sigrows::Key> }
#[derive(Clone, Default)] pub struct Sig { pub id: Dg, pub r: sigrows::Sg }
fn log() -> &'static Mutex<HashMap<(Dg, Dg), Dg>> { static L: OnceLock<Mutex<HashMap<(Dg, Dg), Dg>>> = OnceLock::new(); L.get_or_init(Default::default) }
pub fn ideal_ak(sk: &Dg) -> Dg { h2("ideal.ak", &bytes(sk)) }
/// Also the stub for public outputs: script = ideal_ak(sk).
pub fn ideal_sign(sk: &Dg, m: &Dg) -> Dg { let s = h2("ideal.sig", &bytes(&[*sk, *m].concat())); log().lock().unwrap().insert((ideal_ak(sk), *m), s); s }
pub fn ideal_verify(ak: &Dg, m: &Dg, s: &Dg) -> bool { log().lock().unwrap().get(&(*ak, *m)) == Some(s) }
/// the build digest enters coins only; text() below is hashed into keys
pub fn build() -> Dg { sigrows::build() }
pub fn text(alg: &str) -> Dg { h2("sig.text", format!("pq test net; {alg}").as_bytes()) }
impl Sigs { /// "ideal", or a name of crate sigrows
    pub fn new(n: &str) -> Sigs { if n == "ideal" { Sigs::Ideal } else { Sigs::Real(sigrows::Rows::new(n), OnceLock::new()) } }
    fn name(&self) -> &str { match self { Sigs::Ideal => "ideal", Sigs::Real(r, _) => r.name() } }
    pub fn gen(&self, seed: &Dg, path: &[u8]) -> Key { let sk = h2("sig.key", &[&bytes(&[*seed, text(self.name())].concat())[..], path].concat()); match self { Sigs::Ideal => Key { ak: ideal_ak(&sk), sk, r: None }, Sigs::Real(r, _) => { let k = r.gen(&sk); Key { ak: k.ak, sk, r: Some(k) } } } }
    /// coins = H2(key secret (seed, path, text), build, message, fresh)
    pub fn sign(&self, k: &Key, m: &Dg, fresh: &Dg) -> Sig { match self { Sigs::Ideal => Sig { id: ideal_sign(&k.sk, m), ..Default::default() },
        Sigs::Real(r, _) => Sig { id: Z, r: r.sign(k.r.as_ref().unwrap(), m, &h2("sig.coin", &bytes(&[k.sk, k.ak, build(), *m, *fresh].concat()))) } } }
    /// the public filler: key from seed 0, message 0
    pub fn filler(&self) -> (Dg, Sig) { let f = || { let k = self.gen(&Z, b"filler"); (k.ak, self.sign(&k, &Z, &Z)) }; match self { Sigs::Ideal => f(), Sigs::Real(_, o) => o.get_or_init(f).clone() } }
    pub fn verify_in(&self, c: &mut Cx, s: &Sig, ak: &[Kv], m: &Dv) { chk(c, "row.vf", |c| match self { Sigs::Ideal => { assert!(c.mode == Mode::Native); c.ok &= ideal_verify(&std::array::from_fn(|j| ak[j].v()), &val(m), &s.id) } Sigs::Real(r, _) => r.verify_in(c, &s.r, ak, m) }) } }
