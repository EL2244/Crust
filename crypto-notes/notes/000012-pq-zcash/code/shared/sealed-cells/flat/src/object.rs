//! A as a row of the registry: rank 0, no child and no accumulator.
use crate::*;
use base::{failed, val, Dg};
use prover::circuit::{Cx, Dv, Kdf, Shape};
use std::any::Any;
use std::sync::Arc;
use step::{Entry, Params, Registry, System};
use values::value;

pub const ID: usize = 9;

/// A shape by name, such as A16f or A4m-unpinned.
pub fn shape(name: &str) -> &'static str {
    let list = include_str!("../../../../signing/flat-authority-proof/shapes.txt");
    list.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')).expect("a listed shape")
}
/// Blocks outside the copies: the masks, the public block and the shared calls, rounded up to a multiple of r.
pub fn shared_blocks(f: &Form, shape: &Shape) -> usize {
    (shape.zb() + 1 + f.shared_calls()).next_multiple_of(f.r)
}
pub fn entry<S: SignatureCheck + Send + 'static>(id: usize, shape: &str, f: Form, s: Arc<S>) -> Entry
where
    S::Witness: 'static,
{
    let copies = if f.copies && s.copies() && f.r.is_power_of_two() { f.r } else { 1 };
    let app = move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| match w {
        Some(w) => authority(c, &f, &*s, w.downcast_ref().expect("a witness of A")),
        None => authority(c, &f, &*s, &Witness::empty(f.r)),
    };
    let mut e = Entry::new(id, "A", shape, (0, 0), &[], copies, 0, app);
    (e.ib, e.padded, e.trapdoor, e.shared) = (None, false, f.trapdoor, shared_blocks(&f, &e.shape));
    e
}
/// The table of the flat pair: P with id 8 and A with id 9.
pub fn pair<S: SignatureCheck + Send + 'static>(shape_a: &str, shape_p: &str, f: Form, s: Arc<S>) -> Registry
where
    S::Witness: 'static,
{
    let vp = value::Params { suite: f.suite, d: 15, trapdoor: None };
    let app = move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| match w {
        Some(w) => value::relation_with(c, &vp, w.downcast_ref().expect("a witness of P"), f.two).digest,
        None => value::relation_with(c, &vp, &value::Witness::default(), f.two).digest,
    };
    let mut p = Entry::new(value::ID as usize, "P", shape_p, (0, 0), &[], 1, 0, app);
    (p.ib, p.padded, p.trapdoor) = (None, false, f.trapdoor);
    let params = Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCflat" };
    let mut r = Registry::new(params, vec![p, entry(ID, shape_a, f, s)]);
    r.hashes = (f.suite == values::Suite::Standard).then_some(proving::coins::STANDARD);
    r
}
/// Evaluates every constraint without proving. Err names the checks that fail.
pub fn holds<S: SignatureCheck>(f: &Form, s: &S, w: &Witness<S::Witness>) -> Result<Dg, Vec<&'static str>> {
    failed();
    let mut c = Cx::native();
    let root = val(&authority(&mut c, f, s, w));
    let bad = failed();
    if c.ok { Ok(root) } else { Err(bad) }
}
