//! wallet SIGNATURES SHAPE...: proves the payment under each shape. FAST=1 selects the faster transform, REPS the number of proofs, LOG=1 prints laps.
use pinned::{circuit::*, commit::use_fast_transform, prove::prove, shape::Shape, verify::verify, wallet::Payment};
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 2 {
        eprintln!("usage: wallet SIGNATURES SHAPE...");
        std::process::exit(2)
    }
    let env = |k: &str, d: usize| std::env::var(k).map_or(d, |v| v.parse().unwrap());
    use_fast_transform(env("FAST", 0) == 1);
    let pay = Payment::new(a[0].parse().unwrap());
    for s in &a[1..] {
        let sh = Shape::parse(s);
        let (ci, n) = setup(&sh, 0, |c| pay.build(c, false));
        let (mut times, mut checks, mut bytes, mut calls) = (vec![], vec![], 0, 0);
        let mut other = 0;
        for i in 0..=env("REPS", 20) {
            let t = Instant::now();
            let w = witness(&ci, |c| pay.build(c, true)).0;
            let x = w.x;
            let p = prove(&ci, &ci.vk, w, &[i as u64, 1, 1, 1], env("LOG", 0) == 1 && i == 1).unwrap();
            let (tp, t) = (t.elapsed().as_secs_f64(), Instant::now());
            let (ok, count) = verify(&ci, &x, &p);
            assert!(ok);
            if i > 0 {
                times.push(tp);
                checks.push(t.elapsed().as_secs_f64());
                (bytes, calls, other) = (bytes + 8 * p.len(), count.hash, count.aux);
            }
        }
        let median = |mut v: Vec<f64>| {
            v.sort_by(f64::total_cmp);
            1e3 * v[v.len() / 2]
        };
        let reps = times.len();
        assert_eq!(calls, sh.verifier_calls());
        // words that a circuit commits to in order to verify the proof: a block for each call, and the other words that find no room in cur
        let words = if sh.opt.layered { 71 } else { 193 } * calls + other - 4 * (calls - sh.calls_with_cur());
        println!(
            "{s}: calls {} of {}, bits {:.2}, mean of runs {} B, expected {:.0} B, verifier's calls {calls}, verifier's words {words}",
            n.hash,
            sh.cap() - sh.zb() - 1,
            sh.bits(),
            bytes / reps,
            sh.mean_bytes()
        );
        println!("  prove {:.0} ms, verify {:.1} ms (medians of {reps})", median(times), median(checks));
    }
}
