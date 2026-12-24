//! keys: all proof, fold and class keys of the registry with every optional circuit, at ranks 0 to 281, and the keys of the applications and signatures, are distinct (Theorem R(a)).
use circuits::{ml::Class, registry::*}; use facts::*; use prover::{circuit::*, hash::*, verify::Tr}; use step::System;
fn main() { let cf = Config { p: Params::SMALL, shapes: Shapes::SMALL, system: System::StandIn, cyclic: false, tower: true }; let r = Class::F.registry(&cf, Class::F.shape());
    let mut shapes: Vec<u64> = r.e.iter().flatten().map(|e| e.shape.dom).collect(); shapes.sort(); shapes.dedup(); let mut v: Vec<Dg> = vec![];
    let derive = |tag, name, rank| { let mut c = Cx::native(); let (s, k) = (c.cd(&Z), c.ck(rank)); Tr::derive(&mut c, r.p.kdf, s, tag, name, &k).keys() };
    for rank in 0..=281 { for s in &shapes { let [m, t] = derive(T_TR, *s, rank); v.extend((0..32).map(|i| kx(&m, i))); v.extend((1..1024).map(|i| kx(&t, i))); }
        for e in r.e.iter().flatten() { let t = derive(T_ACC, e.id as u64, rank)[1]; v.extend((1..1024).map(|i| kx(&t, i))); } }
    v.extend(["st", "agg", "fp", "fc", "td", "cm", "pl", "pn0", "pn1", "pn2", "pn3", "pol", "ow", "pk", "id", "fo", "D", "msg", "sc", "tt", "ed", "row", "nt", "gl", "gn", "gx", "ec", "ep", "wn", "mlk"].map(base::kdom));
    v.extend((0..512).map(|i| base::kdom(format!("ap.{}.{}.{}", 23 + i / 256, i / 64 % 4, i % 64).leak())));
    let n = v.len(); v.sort_unstable(); v.dedup(); println!("keys\t{n}\ndistinct\t{}", v.len()); assert_eq!(n, v.len()); }
