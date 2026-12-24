//! bench_p REPS: the value proof P of the standard-parts design, without the seeded pin and with it.
use base::Rng;
use prover::circuit::{Cx, Dv, Kdf};
use std::{any::Any, time::Instant};
use step::*;
use values::value;

fn main() {
    let reps: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let (vp, id) = (value::Params::standard(15), value::ID as usize);
    for shape in [value::SHAPE_UNPINNED, value::SHAPE_15] {
        let app = move |c: &mut Cx, _: &[Dv], w: Option<&dyn Any>| match w {
            Some(w) => value::application(c, &vp, w.downcast_ref().unwrap()),
            None => value::application(c, &vp, &Default::default()),
        };
        let mut e = Entry::new(id, "P", shape, (0, 0), &[], 1, 0, app);
        (e.ib, e.padded, e.trapdoor) = (None, false, false);
        let mut reg = Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCbench" }, vec![e]);
        reg.hashes = Some(proving::coins::STANDARD);
        let ci = reg.c[id].as_ref().unwrap();
        println!("P shape {shape} bits {:.2}", ci.sh.bits());
        println!("calls {}, object {} bytes, verifier's calls {}", reg.n[id].0.hash, reg.size(id), verifier_of(ci).hash + 2);
        let (mut prove, mut check, mut r) = (vec![], vec![], Rng::new(1));
        for _ in 0..reps {
            let pols = [[r.dg(), r.dg()]];
            let w = values::sample::cells(&vp, &mut r, &pols, 0).pop().unwrap();
            let t = Instant::now();
            let o = reg.step(id, 0, &[], &w, &Coins::default()).unwrap();
            prove.push(t.elapsed().as_secs_f64() * 1e3);
            let t = Instant::now();
            assert!(reg.check(&o));
            check.push(t.elapsed().as_secs_f64() * 1e3);
        }
        for (name, v) in [("prove", &mut prove), ("check", &mut check)] {
            v.sort_by(f64::total_cmp);
            println!("time {name}: least {:.1} ms, median {:.1} ms", v[0], v[reps / 2]);
        }
    }
}
