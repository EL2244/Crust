//! A reader of wide wires.
use large_engine::base::{Held, Planes, Wide};
use large_engine::points::{self, Terms};
use large_engine::program::Wire;
use large_engine::run::Run;

/// The traces of z^i times the slots of whole wires, modulo 2^64, after a test that the points fit in the whole ring.
pub fn traces<B: Held>(t: &Terms, runs: &[Run], w: Wire) -> impl Fn(usize, usize, usize) -> u64 {
    let d = t.degree() + 1;
    let all: Vec<_> = runs.iter().map(|r| B::view(r.output(w).unwrap()).unwrap().clone()).collect();
    let mut known = Planes::<B>::new(8 * d, all[0].count);
    known.data = all[..d].iter().flat_map(|x| x.data.clone()).collect();
    let nodes: Vec<_> = (0..d).map(|j| t.point::<B>(j)).collect();
    let at: Vec<_> = (0..t.slots).map(|s| t.slot::<B>(s)).chain((d..t.n).map(|j| t.point::<B>(j))).collect();
    let rest = points::map::<B>(&nodes, &at).times(&known);
    for j in d..t.n {
        let (mut a, mut b) = (Vec::new(), Vec::new());
        all[j].encode(&mut a, B::RING.bits());
        rest.rows(8 * (t.slots + j - d), 8).encode(&mut b, B::RING.bits());
        assert_eq!(a, b);
    }
    let by = points::traces::<Wide>();
    move |s, i, wire| {
        (0..8).fold(0u64, |x, c| x.wrapping_add(by[i + c].wrapping_mul(B::get(rest.plane(8 * s + c), wire))))
    }
}
