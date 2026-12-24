//! merge: merges class-0 proofs with the hypertree signature by sixteens, then by eights, and wraps the result twice.
use prover::{circuit::*, recursion::*};
use segment::{ledger::*, run::*};
use std::time::Instant;
fn main() {
    let s = Signer::named("hypertree");
    let ws: Vec<_> = (0..16)
        .map(|i| {
            let (l, a, notes) = example(0, s.pk(), i);
            a.spend(&l, &s, 0, 3, &notes, &[10], 5)
        })
        .collect();
    let wide = "15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15";
    let nodes: Vec<(usize, Node)> = [
        (2, 1, false, 2, 16, wide),
        (3, 2, true, 2, 8, wide),
        (4, 2, true, 2, 1, "12,52,1,0,0,0,404,6,15,33,24,5,15,20,22"),
        (8, 4, false, 3, 1, "11,52,1,0,0,1,344,6,18,21,24,4,17,17,21"),
    ]
    .iter()
    .map(|&(id, child, two, ib, k, sh)| (id, Node { child, two, ib, k, sh: Shape::parse(sh) }))
    .collect();
    let r = registry(vec![(1, setup(&Shape::parse(&fit(&ws[0])), &ws[0]))], nodes.clone());
    let leaf = r.c[1].as_ref().unwrap();
    let mut have: Vec<Agg> = ws
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let (x, proof) = proof(leaf, w, i as u64).unwrap();
            Agg { stmt: x[1..5].try_into().unwrap(), proof, acc: vec![], id: 1, height: 0 }
        })
        .collect();
    for ((id, nd), name) in nodes.iter().zip(["16 segments", "8 merges", "wrap", "final wrap"]) {
        let ch: Vec<&Agg> = (0..nd.k).map(|i| &have[i % have.len()]).collect();
        let (mut tp, mut tv, mut o) = (1e9f64, 1e9f64, None);
        for _ in 0..3 {
            let t = Instant::now();
            o = aggregate(&r, *id, &ch, false);
            tp = tp.min(t.elapsed().as_secs_f64());
        }
        let o = o.unwrap();
        for _ in 0..5 {
            let t = Instant::now();
            assert!(verify_agg(&r, &o, 8));
            tv = tv.min(t.elapsed().as_secs_f64());
        }
        println!(
            "{name}: {} calls, {:.1} bits; prove {:.0} ms, {} bytes, verify {:.1} ms",
            r.n[*id].hash,
            nd.sh.bits(),
            tp * 1e3,
            8 * (o.proof.len() + o.acc.len()),
            tv * 1e3
        );
        have = vec![o];
    }
}
