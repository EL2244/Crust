//! counts: hash calls, room and proof lengths of the cell under both rules, and the calls of the circuits that merge cells.
//! counts time N: medians of N interleaved runs of the prover and the verifier (set RAYON_NUM_THREADS=1).
use cell::{kit::*, ledger::NfSet, objects::*, proofs::*, signature::Sigs, tx::X, Z};
use named_cell::{chain::*, relation};
use prover::circuit::{Circuit, Shape};
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn ms<T>(f: impl FnOnce() -> T) -> (f64, T) { let t = Instant::now(); let o = f(); (t.elapsed().as_secs_f64() * 1e3, o) }
fn nodes(ci: Circuit) -> (stamp::Tower, String) { let t = stamp::Tower::new(vec![vec![ci]], stamp::Profile::Throughput);
    let s = t.r.n.iter().enumerate().skip(2).filter_map(|(i, m)| t.r.c[i].as_ref().map(|c| format!("{}/{}", m.hash, c.sh.cap()))).collect::<Vec<_>>().join(" "); (t, s) }

fn main() {
    let runs: Option<usize> = std::env::args().nth(2).map(|x| x.parse().ok().filter(|n| *n > 0).expect("usage: counts [time RUNS]"));
    for (large, shape) in [(false, SHAPE_SMALL), (true, SHAPE_LARGE)] {
        let (p, sh) = (Params::new(1, large), Shape::parse(shape)); let mut id = Ideal::new(&p); id.sg = Sigs::new("ap"); let sg = &id.sg;
        let ((c0, n0), (c1, n1)) = (cell::relation::setup(&p, sg, &sh), relation::setup(&p, sg, &sh));
        // two payments, each with two real inputs, under each rule
        let mut w = World::new(&id, NfSet::default(), 1); let a = Acct::new(sg, 1, 1, 1); let n = w.mint(&[(&a, 1_000_000); 4]); w.skip(2 * P + 10 - w.c.tip());
        let mut w0 = vec![]; let mut w1 = vec![];
        for n in n.chunks(2) {
            let mut d = w.draft(X::default(), &[(&a, Some(n[0]), &a, 500_000), (&a, Some(n[1]), &a, 1_500_000)]); w0.push(w.make(&mut d, &[(0, 1, vec![(&a, vec![0])])]).pop().unwrap());
            let (h, sc) = (w.c.anchor().unwrap().h, scope(0, 1, w.phi(&d))); let ap = approve(sg, &a.keys[0], &d.sh, &sc, 0, h, &w.c.hash(h));
            w1.push(witnesses(&mut w, &mut d, h, &[(sc, 1, Some(ap)), (sc, 0, None)], &|_, _| ()).pop().unwrap());
        }
        let f0 = |k: usize, i: u64| prove_raw(&p, sg, &c0, &w0[k], &[i; 4], false).unwrap(); let f1 = |k: usize, i: u64| relation::prove(&p, sg, &c1, &w1[k], &[i; 4]).unwrap();
        if let Some(r) = runs {
            let (mut t, _) = ([vec![], vec![], vec![], vec![]], (f0(0, 0), f1(0, 0)));
            for i in 1..=r as u64 { let (a, q0) = ms(|| f0(0, i)); let (b, q1) = ms(|| f1(0, i)); t[0].push(a); t[1].push(b);
                t[2].push(ms(|| assert!(prover::verify::verify(&c0, &q0.0, &q0.1).0)).0); t[3].push(ms(|| assert!(prover::verify::verify(&c1, &q1.0, &q1.1).0)).0); }
            let [a, b, c, d] = t.map(median);
            println!("depth {}: prove {a:.1} ms (deadline) {b:.1} ms (named block); verify {c:.2} ms {d:.2} ms; medians of {r}", p.depth()); continue;
        }
        let room = sh.cap() - sh.zb() - 1;
        let (q0, q1) = (f0(0, 1), f1(0, 1));
        for (name, n, ci, q, words) in [("deadline", &n0, &c0, &q0, w0[0].x.words().len()), ("named block", &n1, &c1, &q1, w1[0].x.words().len())] {
            let v = prover::verify::verify(ci, &q.0, &q.1);
            println!("depth {} {name}: statement {} B, calls {} of {room}, products {}, additions {}, further words {}; proof {} B, verifies {}, verifier calls {}", p.depth(), 8 * words, n.hash, n.mul, n.alu, n.aux, 8 * q.1.len(), v.0, v.1.hash);
        }
        for (name, ci) in [("deadline", c0.clone()), ("named block", c1.clone())] {
            let (t, s) = nodes(ci); let ci = t.circuit(0);
            let q = [0, 1].map(|k| if name == "deadline" { prove_raw(&p, sg, ci, &w0[k], &Z, false).unwrap() } else { relation::prove(&p, sg, ci, &w1[k], &Z).unwrap() });
            let g = t.aggregate(q.map(|q| t.leaf(0, q.0[1..5].try_into().unwrap(), q.1)).to_vec()).unwrap(); let f = t.finalize(&g, false).unwrap();
            println!("depth {} {name}: merging circuits, calls used/room {s}; two cells merged {} B, final {} B, verifies {}", p.depth(), g.encode().len(), f.encode().len(), t.verify_bytes(&f.encode(), &f.active()));
        }
    }
}
