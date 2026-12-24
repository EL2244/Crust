//! Placeholder wallet circuits with the ids, shapes, ranks and slots of the real ones. They prove any root, and serve tests of the tower alone.
use crate::Layout;
use base::{Dg, Z};
use prover::circuit::*;
use std::any::Any;
use step::{Coins, Entry, Object, Registry};

pub const AU: &str = "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4@71";
pub const J: &str = "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4@72";
pub const P_PINNED: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3@70";
pub const P_UNPINNED: &str = "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19@70";

fn any(c: &mut Cx, _: &[Dv], w: Option<&dyn Any>) -> Dv { c.digest(w.map_or(&Z, |w| w.downcast_ref::<Dg>().unwrap())) }
fn flat(id: usize, name: &'static str, shape: &str, trapdoor: bool) -> Entry {
    let mut e = Entry::new(id, name, shape, (0, 0), &[], 1, 0, any);
    (e.ib, e.padded, e.trapdoor) = (None, false, trapdoor); e
}
/// Au0, Au, Arr, J and P.
pub fn sealed() -> Vec<Entry> {
    let mut au0 = Entry::new(1, "Au0", AU, (0, 0), &[], 1, 3, any); au0.padded = false;
    vec![au0, Entry::new(2, "Au", AU, (1, 21), &[1, 2, 3], 1, 3, any), Entry::new(3, "Arr", AU, (14, 20), &[4], 1, 3, any),
        Entry::new(4, "J", J, (13, 19), &[2, 3], 2, 3, any), flat(8, "P", P_PINNED, true)]
}
/// P and a flat authority proof of the given shape.
pub fn standard(p: &str, a: &str) -> Vec<Entry> { vec![flat(8, "P", p, false), flat(9, "A", a, false)] }

pub fn value(r: &Registry, l: &Layout, fact: &Dg) -> Object { r.step(l.p, 0, &[], fact, &Coins::default()).unwrap() }
/// null: the childless proof under an Au, if the layout has one.
pub fn authority(r: &Registry, l: &Layout, null: Option<&Object>, root: &Dg) -> Object {
    r.step(l.a, l.a_rank, null.as_slice(), root, &Coins::default()).unwrap()
}
pub fn null(r: &Registry, l: &Layout) -> Option<Object> { (l.a_rank > 0).then(|| r.step(1, 0, &[], &Z, &Coins::default()).unwrap()) }
