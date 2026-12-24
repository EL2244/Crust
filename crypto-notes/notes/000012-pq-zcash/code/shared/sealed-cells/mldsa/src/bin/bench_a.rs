//! bench_a product|shared|adder R SHAPE REPS: sizes and times of A with R checks. SHAPE may be "page", "pinned" or "adder".
//! Proving counts verifying R signatures, building the witness and proving; checking is timed apart.
use base::Z;
use flat::{sample::*, Form, ID};
use prover::circuit::Kdf;
use sc_mldsa::*;
use std::time::Instant;
use step::*;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ring = match &a[1][..] { "product" => Ring::Product, "shared" => Ring::Shared, _ => Ring::Adder };
    let (r, reps): (usize, usize) = (a[2].parse().unwrap(), a[4].parse().unwrap());
    let shape = match &a[3][..] { "page" => SHAPES[r - 1], "pinned" => PINNED[r - 1], "adder" => ADDER, s => s };
    let (e, s) = entry(ID, ring, r, shape);
    let mut reg = Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCbench" }, vec![e]);
    reg.hashes = Some(proving::coins::STANDARD);
    let (q, ci) = (&s.region, reg.c[ID].as_ref().unwrap());
    let lane = q.x.as_ref().map_or((0, 0), |x| (x.rows.len() - 1, x.e()));
    println!("{ring:?} r {r} shape {shape} bits {:.2}", ci.sh.bits());
    println!("calls {} region: blocks {}..{} s {} words {} bit rows {} product rows {}x64 e {}; blocks in all {}",
        reg.n[ID].0.hash, q.base, q.base + q.nblk, q.s, q.io.len() - 1, q.rows.len(), lane.0, lane.1, reg.n[ID].0.hash + q.nblk);
    println!("object {} bytes, verifier's calls {} with the statement, variables of M2 {}", reg.size(ID), verifier_of(ci).hash + 2, prover::second::vars(q));
    let f = Form::standard(r);
    let (mut prove, mut check, mut phases) = (vec![], vec![], vec![]);
    for i in 0..reps as u64 {
        let (p, mut given) = quorum(&f, &*s, i, 1, 1, 1);
        let seed = Account::new(f.suite, &*s, &mut base::Rng::new(i), 1, 1).seeds[0];
        let (k, msg) = (device::Keys::new(ring, &seed, b"", &Z), values::message(&p.m[0], p.all()));
        let sig = k.sign(&Z, &msg, &Z).unwrap();
        prover::tuned::laps();
        let t = Instant::now();
        for _ in 0..r {
            given[0].sig = ring.witness(&k.vk, &msg, &sig).unwrap();
        }
        let w = p.assemble(&f, &*s, &given).unwrap();
        let layout = t.elapsed().as_secs_f64() * 1e3;
        let o = reg.step(ID, 0, &[], &w, &Coins::default()).unwrap();
        prove.push(t.elapsed().as_secs_f64() * 1e3);
        if prove[i as usize] <= prove.iter().copied().fold(f64::MAX, f64::min) {
            phases = prover::tuned::laps();
            phases.insert(0, ("signatures".into(), layout));
        }
        let b = o.encode();
        let t = Instant::now();
        assert!(reg.check_bytes(&b, &p.root()));
        check.push(t.elapsed().as_secs_f64() * 1e3);
    }
    println!("time phases of the fastest proof, ms: {}", phases.iter().map(|p| format!("{} {:.1}", p.0, p.1)).collect::<Vec<_>>().join(", "));
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    println!("peak memory, set-up included: {}", status.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap().trim());
    for (name, v) in [("prove", &mut prove), ("check", &mut check)] {
        v.sort_by(f64::total_cmp);
        if !v.is_empty() { println!("time {name}: least {:.1} ms, median {:.1} ms", v[0], v[v.len() / 2]); }
    }
}
