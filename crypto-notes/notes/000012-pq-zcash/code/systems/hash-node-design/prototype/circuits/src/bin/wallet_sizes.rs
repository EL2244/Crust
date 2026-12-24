//! wallet_sizes: gates of the wallet's applications alone, then hash calls and bytes of their steps, as key, tab, number.
use circuits::{registry::*, wallet::{apps::*, gadgets::zero, sig::Scheme}}; use facts::Params; use prover::circuit::*;
fn main() { let s = Scheme::Real;
    for (set, p) in [("small", Params::SMALL), ("large", Params::LARGE)] {
        let apps: [(&str, &dyn Fn(&mut Cx) -> Dv); 9] = [("pay", &|c| pay(c, &p, s, &zero(), &Default::default())), ("cell2", &|c| cell2(c, &p, &zero(), &Default::default())), ("co", &|c| co(c, s, &zero(), &Default::default())),
            ("fin", &|c| fin(c, &zero(), &Default::default())), ("close", &|c| close(c, &zero(), &Default::default())), ("asm", &|c| asm(c, 4, &zero(), &Default::default())),
            ("sigf", &|c| sigf(c, s, &Default::default())), ("pick", &|c| pick8(c, &p, &zero(), &Default::default())), ("check", &|c| { s.verify_in(c, &Default::default(), &zero(), &zero()); zero() })];
        for (name, f) in apps { let mut c = Cx::native(); f(&mut c); for (k, v) in [("hash", c.n.hash), ("mul", c.n.mul), ("dot", c.n.dot), ("aux", c.n.aux), ("adders", c.n.alu)] { println!("{set}.{name}.{k}\t{v}"); } }
        let r = build(&Config { p, shapes: if p == Params::LARGE { Shapes::LARGE } else { Shapes::SMALL }, system: step::System::StandIn, cyclic: false, tower: false });
        for id in [PAY, CELL2, CO, SIGF, ARR, J] { println!("{set}.step.{}.hash\t{}\n{set}.step.{0}.bytes\t{}", r.entry(id).name, r.n[id].0.hash, r.size(id)); } } }
