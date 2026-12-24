//! flat_mldsa [RUNS]: the flat authority proof on 4 and 16 checks of ML-DSA-87, each with its own mask and class.
use flat::{sample::*, Form, ID};
use sc_mldsa::{MlDsa, Ring};
use prover::circuit::Kdf;
use std::sync::Arc;
use std::time::Instant;
use step::*;

fn main() {
    let runs = std::env::args().nth(1).map_or(5, |x| x.parse().unwrap());
    println!("{:8} {:>6} {:>6} {:>7} {:>7} {:>6} {:>8} {:>6}", "proof", "calls", "region", "bits", "bytes", "verif.", "prove ms", "check");
    for (name, ring, r) in [("S4", Ring::Shared, 4), ("S16", Ring::Shared, 16), ("F4", Ring::Product, 4), ("F16", Ring::Product, 16)] {
        let (f, shape) = (Form::flat(r), flat::shape(name));
        let s = Arc::new(MlDsa::new(ring, r, shape));
        let mut e = flat::entry(ID, shape, f, s.clone());
        e.region = Some(s.region.clone());
        let reg = Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCflat" }, vec![e]);
        let (p, given) = quorum(&f, &*s, 1, 1, 1, 1);
        let (mut prove, mut check) = (vec![], vec![]);
        for _ in 0..runs {
            let t = Instant::now();
            let o = reg.step(ID, 0, &[], &p.assemble(&f, &*s, &given).unwrap(), &Coins::default()).unwrap();
            prove.push(t.elapsed().as_secs_f64() * 1e3);
            let t = Instant::now();
            assert!(reg.check_bytes(&o.encode(), &p.root()));
            check.push(t.elapsed().as_secs_f64() * 1e3);
        }
        let [prove, check] = [prove, check].map(|mut v| {
            v.sort_by(f64::total_cmp);
            v.get(runs / 2).copied().unwrap_or(0.)
        });
        let ci = reg.c[ID].as_ref().unwrap();
        let (calls, bytes, verifier) = (reg.n[ID].0.hash, reg.size(ID), verifier_of(ci).hash + 2);
        println!("{name:8} {calls:6} {:6} {:7.2} {bytes:7} {verifier:6} {prove:8.1} {check:6.2}", s.region.nblk, ci.sh.bits());
    }
}
