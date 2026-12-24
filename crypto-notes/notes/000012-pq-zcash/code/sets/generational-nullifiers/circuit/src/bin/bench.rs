//! bench: proves and verifies one segment in each class. Proving time is the mean of 20 runs after a warm-up,
//! with making the witness and the prover's own check. Verifying time is the least, and size the largest.
use prover::{circuit::*, prove::tape_len, verify::verify};
use segment::{ledger::*, run::*};
use std::time::Instant;
fn main() {
    for name in ["hypertree", "few"] {
        let s = Signer::named(name);
        for k in 0..4 {
            let (l, a, notes) = example(k, s.pk(), 1);
            let w = a.spend(&l, &s, k, 3, &notes, &[10], 5);
            let shape = fit(&w);
            let sh = Shape::parse(&shape);
            let ci = setup(&sh, &w);
            let (_, x, _, n) = native(&w);
            let (mut tp, mut tv, mut size, mut calls) = (0., 1e9f64, 0, 0);
            for i in 0..21 {
                let t = Instant::now();
                let (p, pr) = proof(&ci, &w, i).unwrap();
                let a = t.elapsed().as_secs_f64();
                let t = Instant::now();
                let (ok, c) = verify(&ci, &p, &pr);
                let b = t.elapsed().as_secs_f64();
                assert!(ok && p[1..5] == statement(&x));
                if i > 0 {
                    (tp, tv) = (tp + a / 20., tv.min(b));
                }
                (size, calls) = (size.max(8 * pr.len()), c.hash);
            }
            let leaves = (sh.lv[0].t << sh.lv[0].d) as f64;
            println!(
                "{name} class {k}: {} calls, shape {shape}, {:.1} bits; prove {:.0} ms, {size} bytes, verify {:.1} ms, {calls} verifier calls; hiding: log2 advantage {:.1} for one attempt, {} random bytes",
                n.hash,
                sh.bits(),
                tp * 1e3,
                tv * 1e3,
                (1. + leaves.log2() - 256.) / 2.,
                8 * tape_len(&sh)
            );
        }
    }
}
