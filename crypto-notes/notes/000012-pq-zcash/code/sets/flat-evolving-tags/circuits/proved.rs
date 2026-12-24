// The interface of gates.rs on the circuit builder of ../../../shared/blake3-proof, so that the same circuits can be
// proved.
// That prover reads 32 bytes from a call, so here every tag and each half of a dummy entry takes a call of its own.
pub use prover::{
    circuit::{Dv, Fv, Kv},
    hash::{h, h3, Dg},
};
use prover::circuit::In;
/// tags below 8 belong to the proof system
pub const fn tweak(tag: u64, dom: u64, step: u64, idx: u64) -> u64 {
    prover::hash::tweak(tag + 8, dom, step, idx)
}
pub const WIDE: bool = false;
pub fn block(k: &Dg, m: &[u64; 8], t: u64) -> [u64; 8] {
    let (a, b) = (h(t, k, m), h(t ^ 1, k, m));
    std::array::from_fn(|i| if i < 4 { a[i] } else { b[i - 4] })
}
pub struct R(pub u64);
impl R {
    pub fn d(&mut self) -> Dg {
        self.0 += 1;
        h(tweak(3, 0, 0, 0), &[self.0, 0, 0, 0], &[0; 8])
    }
}
#[repr(transparent)]
pub struct Cx(prover::circuit::Cx);
impl std::ops::Deref for Cx {
    type Target = prover::circuit::Cx;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for Cx {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl Cx {
    pub fn new() -> Cx {
        Cx(prover::circuit::Cx::native())
    }
    pub fn wrap(c: &mut prover::circuit::Cx, f: &dyn Fn(&mut Cx)) {
        let mut x = Cx(std::mem::replace(c, prover::circuit::Cx::native()));
        f(&mut x);
        *c = x.0
    }
    pub fn pick(&mut self, e: &[Kv], x: &[&[Kv]]) -> [Kv; 3] {
        let o: [Kv; 3] =
            std::array::from_fn(|j| self.0.word(e.iter().zip(x).fold(0, |s, (e, x)| s ^ e.v() * x[j].v())));
        let p: Vec<Fv> = x.iter().map(|x| Fv::pack(x)).collect();
        self.0.dot_eq(&e.iter().map(|e| e.f()).zip(&p).collect::<Vec<_>>(), &Fv::pack(&o));
        o
    }
    pub fn h(&mut self, t: &Kv, x: &[u64; 12]) -> ([Kv; 12], Dv) {
        self.0.h(t, &x.map(In::New))
    }
    pub fn xof(&mut self, t: u64, w: &[Kv]) -> Vec<Kv> {
        [self.0.hw(t, w), self.0.hw(t ^ 1, w)].concat()
    }
}
