//! Words, test randomness and small gadgets.
pub use crate::hash::Dg;
use crate::{checks::*, circuit::*};
pub const Z: Dg = [0; 4];
pub fn words(b: &[u8]) -> Vec<u64> {
    b.chunks(8)
        .map(|c| {
            let mut x = [0; 8];
            x[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(x)
        })
        .collect()
}
pub fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}
pub fn not(c: &Cx, b: &Kv) -> Kv {
    b.xor(&c.ck(1))
}
fn pk3(w: &[Kv]) -> Fv {
    let mut v = w.to_vec();
    v.resize(3, Kv::default());
    Fv::pack(&v)
}
/// if b { y } else { x }
#[track_caller]
pub fn sel(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Vec<Kv> {
    let mut o = vec![];
    for (x, y) in x.chunks(3).zip(y.chunks(3)) {
        let d: Vec<Kv> = x.iter().zip(y).map(|(p, q)| p.xor(q)).collect();
        let at = place();
        let m: Vec<Kv> = d.iter().map(|e| c.word(lie_at(at, crate::field::kmul(b.v(), e.v())))).collect();
        c.must(b.f(), &pk3(&d), &pk3(&m));
        o.extend(m.iter().zip(x).map(|(p, q)| p.xor(q)));
    }
    o
}
pub fn val(d: &Dv) -> Dg {
    std::array::from_fn(|i| d[i].v())
}
/// Deterministic test randomness.
pub struct Rng(pub Dg, pub u64);
impl Rng {
    pub fn new(s: u64) -> Rng {
        Rng([s, 1, 2, 3], 0)
    }
    pub fn dg(&mut self) -> Dg {
        self.1 += 1;
        crate::hash::compress(&self.0, &[self.1, 0, 0, 0, 0, 0, 0, 0], 0, 64 | 27 << 32)
    }
}
/// fresh, wired or zero message words
pub enum A<'a> {
    N(&'a [u64]),
    W(&'a [Kv]),
    Z(usize),
}
pub fn ins<'a>(a: &[A<'a>]) -> Vec<In<'a>> {
    let mut v = vec![];
    for x in a {
        match x {
            A::N(w) => v.extend(w.iter().map(|y| In::New(*y))),
            A::W(w) => v.extend(w.iter().map(In::Wire)),
            A::Z(n) => v.extend((0..*n).map(|_| In::Zero)),
        }
    }
    v
}
