//! The capped construction: a step verifies its children, relates its root to theirs by the application constraints, and publishes it.
pub mod base;
pub mod host;
pub mod recursion;
pub mod registry;
pub mod witness;
pub use recursion::Registry;
pub use witness::Wit;
#[path = "../../../../../shared/recursive-proof/circuits/src/advice.rs"]
pub mod advice;
#[path = "../../../../../shared/recursive-proof/circuits/src/compile.rs"]
pub mod compile;
#[path = "../../../../../shared/recursive-proof/circuits/src/fill.rs"]
pub mod fill;
#[path = "../../../../../shared/recursive-proof/circuits/src/program.rs"]
pub mod program;
use crate::base::*;
use prover::circuit::*;
use std::sync::Arc;
pub type E = Vec<&'static str>;
/// The application constraints, on the own root and the children's. With none, the root is the child's.
pub type App = Arc<Vec<program::Part>>;
/// ch: per child slot the names it accepts (one shape and one accumulator format a slot). ib: the accumulator covers ids below 2^ib. par: blocks kept outside the parallel copies (equal slots only).
#[derive(Clone)]
pub struct Spec {
    pub name: &'static str,
    pub id: usize,
    pub shape: String,
    pub ch: Vec<Vec<&'static str>>,
    pub ib: usize,
    pub rank: (u64, u64),
    pub par: Option<(usize, usize)>,
    pub app: App,
}
#[derive(Clone)]
pub struct Cfg {
    pub specs: Vec<Spec>,
    /// names the net: input of tau
    pub td: Dg,
}
impl Cfg {
    pub fn get(&self, n: &str) -> &Spec {
        self.specs.iter().find(|s| s.name == n).expect("spec name")
    }
    pub fn by_id(&self, i: usize) -> Option<&Spec> {
        self.specs.iter().find(|s| s.id == i)
    }
}
#[derive(Clone, Default, PartialEq, Debug)]
pub struct Obj {
    pub id: usize,
    pub rank: u64,
    pub root: Dg,
    pub acc: Vec<u64>,
    pub proof: Vec<u64>,
}
impl Obj {
    /// what is sent: the accumulator and the proof
    pub fn encode(&self) -> Vec<u8> {
        bytes(&[&self.acc[..], &self.proof].concat())
    }
}
#[derive(Clone, Default)]
pub struct Opt {
    /// the caller's secret share of the coins
    pub fresh: Dg,
    /// trapdoor preimage and the root to publish (hiding shapes)
    pub sim: Option<(Dg, Dg)>,
    /// hook: prove unsatisfied witnesses, skip the native checks
    pub force: bool,
    /// hook: a root to publish without the trapdoor
    pub root: Option<Dg>,
}
pub fn hb(t: &str, x: &[u8]) -> Dg {
    words(&bx(b'H', t, &[], &[x], 32)).try_into().unwrap()
}
#[test]
fn stream() {
    let k = [3u64, 1, 4, 1, 5, 9, 2, 6];
    for n in [1, 64, 999] {
        assert_eq!(prover::blake2::stream(&k, "salt", n), words(&bx(b'F', "salt", &bytes(&k), &[], 8 * n)))
    }
}
pub fn os() -> Dg {
    let mut b = [0; 32];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut b).unwrap();
    hb("node.os", &b)
}
/// release rules: on unless the hooks are
pub fn strict() -> bool {
    !prover::HOOKS
}
/// The published root is the application's, or is free given a preimage of the public constant tau (the simulation trapdoor).
pub fn td_in(c: &mut Cx, td: &Dg, d: &Dv, ov: &Dv, sim: Option<(Dg, Dg)>) {
    let b = bit(c, "td.bit", sim.is_some() as u64);
    let n = not(c, &b);
    chk(c, "td.public", |c| eq_if(c, &n, ov, d));
    let p = sim.unwrap_or_default().0;
    let (y, t) = (tf(c, &p), tau(td));
    for h in 0..2 {
        let (u, v): (Dv, Dv) = (std::array::from_fn(|i| y[4 * h + i].clone()), c.cd(t[4 * h..][..4].try_into().unwrap()));
        chk(c, ["td.preimage", "td.upper"][h], |c| eq_if(c, &b, &u, &v));
    }
}
/// Simulation trapdoor. F(s) is both halves of one keyed call. tau is 64 bytes of SHAKE256 on td, which names the network, so nobody generates a preimage. For tests, the hook PLANT sets tau = F([5; 4]).
fn tf(c: &mut Cx, s: &Dg) -> Vec<Kv> {
    let (k, x, z) = (c.digest(s), c.cd(&kdom("td")), Kv::default());
    let w = [&k[..], &x[..], &[c.ck(255), z.clone(), z.clone(), z.clone()]].concat();
    c.xofl(&z, 33 | 27 << 32, &w)
}
pub fn tau(td: &Dg) -> Vec<u64> {
    if prover::HOOKS && std::env::var("PLANT").is_ok() {
        tf(&mut Cx::native(), &[5; 4]).iter().map(|x| x.v()).collect()
    } else {
        words(&shake("td", &bytes(td), 64))
    }
}
