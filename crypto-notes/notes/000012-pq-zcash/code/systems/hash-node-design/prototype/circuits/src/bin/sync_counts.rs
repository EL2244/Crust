//! Hash calls of the sync operations and steps, as lines of key and number.
use circuits::{registry::*, sync::*}; use facts::*; use prover::circuit::*; use step::System;
fn main() {
    let calls = |f: &dyn Fn(&mut Cx)| { let mut c = Cx::native(); f(&mut c); c.n.hash }; let z = [Dv::default(), Dv::default()]; let w = SyncWit::default();
    for (name, p, shapes) in [("small", Params::SMALL, Shapes::SMALL), ("large", Params::LARGE, Shapes::LARGE)] {
        let more = Params { un: p.un + 1, ..p }; let read = (calls(&|c| { flat(c, &more, &w); }) - calls(&|c| { flat(c, &p, &w); })) / PAGE; println!("{name}.read\t{read}");
        for sx in [0, 6] { let p = Params { sx, ..p }; let lane = (calls(&|c| { tail(c, &p, &z, &w); }) - TAIL_NOTES) / TAIL_NOTES;
            println!("{name}.sx{sx}.init\t{}", lane - (p.un - 1) * read - (3 + TAIL_DEPTH) - 3);
            let cf = Config { p, shapes, system: System::Real, cyclic: false, tower: false }; let r = from_table(&cf, entries(&cf));
            for e in r.e.iter().flatten() { let (n, app) = &r.n[e.id]; let k = format!("{name}.sx{sx}.{}", e.name);
                println!("{k}.calls\t{}\n{k}.application\t{app}\n{k}.room\t{}\n{k}.bytes\t{}", n.hash, e.shape.cap() - e.shape.zb() - 1, r.size(e.id)); } } }
}
