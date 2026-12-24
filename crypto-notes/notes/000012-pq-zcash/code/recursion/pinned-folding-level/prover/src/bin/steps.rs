//! steps TWO ONE MERGE FAST SHRINK DEEP: the recursive steps over wallet proofs of the shapes TWO and ONE (two signatures, one).
//! FAST=1 selects the faster transform, REPS the number of proofs of each step, LOG=1 prints laps.
use pinned::{circuit::*, commit::use_fast_transform, merge::*, prove::prove, shape::Shape, wallet::Payment};
use std::time::Instant;

fn main() {
    let a: Vec<Shape> = std::env::args().skip(1).map(|s| Shape::parse(&s)).collect();
    if a.len() != 6 {
        eprintln!("usage: steps TWO ONE MERGE FAST SHRINK DEEP");
        std::process::exit(2)
    }
    let env = |k: &str, d: usize| std::env::var(k).map_or(d, |v| v.parse().unwrap());
    use_fast_transform(env("FAST", 0) == 1);
    let pay = [Payment::new(2), Payment::new(1)];
    let leaves = (0..2).map(|i| setup(&a[i], i as u64 + 1, |c| pay[i].build(c, false)).0).collect();
    let r = tower(leaves, std::array::from_fn(|i| a[2 + i].clone()));
    let leaf = |i: usize| {
        let w = witness(r.circuit(i + 1), |c| pay[i].build(c, true)).0;
        Registry::leaf(i + 1, w.x[1..5].try_into().unwrap(), prove(r.circuit(i + 1), &r.key, w, &[0; 4], false).unwrap())
    };
    // every run starts from fresh wallet proofs, so that lengths and nonces vary
    let names = ["pair, two signatures", "pair, one signature", "merge", "fast final", "shrink", "deep final"];
    let ids = [PAIR_OF[0], PAIR_OF[1], MERGE, FAST_FINAL, SHRINK, DEEP_FINAL];
    let (reps, mut times, mut checks, mut bytes) = (env("REPS", 5), vec![vec![]; 6], vec![vec![]; 6], [0; 6]);
    for i in 0..reps {
        let mut step = |k: usize, children: &[&Stamp]| {
            let t = Instant::now();
            let s = r.step(ids[k], children, env("LOG", 0) == 1 && i == 0).unwrap();
            times[k].push(t.elapsed().as_secs_f64());
            let t = Instant::now();
            assert!(r.verify(&s));
            checks[k].push(t.elapsed().as_secs_f64());
            bytes[k] += s.encode().len();
            s
        };
        let (p, q) = (step(0, &[&leaf(0), &leaf(0)]), step(1, &[&leaf(1), &leaf(1)]));
        let m = step(2, &[&p, &q]);
        step(3, &[&m]);
        let s = step(4, &[&m]);
        step(5, &[&s]);
    }
    let median = |v: &mut Vec<f64>| {
        v.sort_by(f64::total_cmp);
        1e3 * v.get(v.len() / 2).unwrap_or(&0.)
    };
    for k in 0..6 {
        let (sh, n) = (&r.circuit(ids[k]).sh, &r.counts[ids[k]]);
        let tail = 3 * 8 * r.steps[ids[k]].as_ref().unwrap().1.len();
        println!("{}: calls {} of {}, other words {}, products {}, dot products {}, bits {:.2}, mean of runs {} B, expected proof {:.0} B + accumulator {tail} B, verifier's calls {}", names[k], n.hash, sh.cap() - 1, n.aux, n.mul, n.dot, sh.bits(), bytes[k] / reps.max(1), sh.mean_bytes(), sh.verifier_calls());
        println!("  prove {:.0} ms, verify {:.1} ms (medians of {reps})", median(&mut times[k]), median(&mut checks[k]));
    }
}
