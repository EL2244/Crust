//! bench_behind REPS: the ML-DSA option of the sealed-cell design, beside the default registry.
use authority::chain::*;
use authority::relation::Start;
use authority::*;
use base::{Dg, Rng, Z};
use sc_mldsa::{behind::*, device::Keys, Ring};
use std::time::Instant;
use step::{Coins, System};
use values::signature::Scheme;
use values::*;

fn time<T>(name: &str, reps: usize, mut f: impl FnMut() -> T) -> T {
    let mut v = vec![];
    loop {
        let t = Instant::now();
        let o = f();
        v.push(t.elapsed().as_secs_f64() * 1e3);
        if v.len() == reps {
            v.sort_by(f64::total_cmp);
            println!("time {name}: least {:.1} ms, median {:.1} ms", v[0], v[reps / 2]);
            return o;
        }
    }
}

fn main() {
    let reps = std::env::args().nth(1).unwrap().parse().unwrap();
    let w = Wallet::new(15, Scheme::Ap);
    let (plain, with, co) = (w.registry(System::Real), registry(&w, System::Real), Coins::default());
    for (name, id) in [("P", P), ("Au", AU), ("Ml", ML), ("wrap", WRAP)] {
        let was = plain.e[id].as_ref().map_or(String::new(), |_| format!(", without the option {} and {}", plain.n[id].0.hash, plain.size(id)));
        println!("{name}: {} hash calls, {} bytes, {:.2} bits{was}", with.n[id].0.hash, with.size(id), with.entry(id).shape.bits());
    }
    let mut r = Rng::new(1);
    for (name, reg) in [("default registry", &plain), ("with the option", &with)] {
        let a = authority::sample::Account::new(&w.auth, &mut r, 1, 1);
        let cells = values::sample::cells(&w.value, &mut r, &[[a.pol(); 2]], 0);
        let s = authority::sample::subject(&mut r, &cells);
        let mk = [authority::sample::masked(&w.auth, &s, &cells, &[0], 0, &[(&a, &[0])])];
        let pv = Prover::new(reg, w.auth);
        let o = time(&format!("Au with AP, {name}, prove"), reps, || pv.prove(&s, &mk, &co).unwrap());
        time(&format!("Au with AP, {name}, check"), 5 * reps, || assert!(reg.check(&o)));
    }
    let null = with.step(AU0, 0, &[], &Start::null(&w.auth), &co).unwrap();
    for (t, n) in [(1, 1), (2, 3), (10, 15)] {
        let mut keys: Vec<Keys> = (0..n).map(|_| Keys::new(Ring::Product, &r.dg(), b"", &Z)).collect();
        keys.sort_by_key(|k| bytes(&k.kd));
        let members: Vec<(Dg, Dg)> = keys.iter().map(|k| (k.kd, k.uw)).collect();
        let policy = Policy::new(Suite::Sealed, sc_mldsa::ALG, t, &members, &r.dg());
        let cell = CellOpening { cell: 0, pol: [policy.pol; 2], mask: values::sample::mask(&mut r), pad: [0; 15] };
        let s = Subject { m: [r.dg(), r.dg(), r.dg()], rk: vec![policy_commitment(Suite::Sealed, &policy.pol, &policy.pol, &cell.mask)], ..Default::default() };
        let signed = (0..t as usize).map(|i| (i, Default::default())).collect();
        let mk = Masked { class: 0, quorums: vec![Quorum { policy, signed }], cells: vec![cell] };
        let msg = mk.message(&s);
        let sigs: Vec<Vec<u8>> = keys[..t as usize].iter().map(|k| k.sign(&Z, &msg, &Z).unwrap()).collect();
        let run = |sigs: &[Vec<u8>], msg: &Dg| {
            let checks: Option<Vec<_>> = sigs.iter().zip(&keys).map(|(g, k)| Ring::Product.witness(&k.vk, msg, g)).collect();
            prove_from(&with, &w.auth, &null, &s, &mk, &checks?, &co)
        };
        let o = time(&format!("{t}-of-{n} with ML-DSA, prove"), if t > 2 { 1 } else { reps }, || run(&sigs, &msg).unwrap());
        assert!(o.root == s.root(1) && o.rank == RELEASE && with.check(&o));
        let other: Vec<Vec<u8>> = keys[..t as usize].iter().map(|k| k.sign(&Z, &s.m[0], &Z).unwrap()).collect();
        assert!(run(&other, &s.m[0]).is_none());
        println!("{t}-of-{n}: accepted at rank {}; signatures on another message give no proof; signature and key {} bytes", o.rank, sigs[0].len() + keys[0].vk.len());
    }
}
