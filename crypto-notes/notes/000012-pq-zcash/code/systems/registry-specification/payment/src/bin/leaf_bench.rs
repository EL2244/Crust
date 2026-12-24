//! Times one wallet proof at full tree depths.
//! [PLAIN=1: uncoded ladders] [ONE=1: one signature check] [REPS=n] leaf_bench S|L INPUTS OUTPUTS [SHAPE]
use base::*;
use payment::{leaf::*, sample::*, witness::*};
use prover::{circuit::Shape, prove::prove, verify::verify};
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let env = |k: &str| std::env::var(k).ok();
    let (scale, ni, no) = (Scale::parse(&a[1]), a[2].parse::<usize>().unwrap(), a[3].parse::<usize>().unwrap());
    let shape = a.get(4).map_or(scale.geometries()[ni.trailing_zeros() as usize - 1], |s| s);
    let reps: u64 = env("REPS").map_or(21, |s| s.parse().unwrap());
    let s = Sample::new(scale, Signing { plain: env("PLAIN").is_some(), one: env("ONE").is_some() }, ni, no, 1);
    let (cl, sh) = (Class { ins: ni, outs: no, bus: false }, Shape::parse(shape));
    let (ci, c, _) = setup(&s.p, &cl, &sh);
    let (mut tp, mut tv, mut len, mut calls) = (vec![], vec![], (usize::MAX, 0), 0);
    for i in 0..=reps {
        let t = Instant::now();
        let (x, pr) = (0..).find_map(|j| { let w = witness(&s.p, &cl, &ci, &s.jobs[0].1).0; let x = w.x; prove(&ci, &ci.vk, w, &[i, j, 1, 1], false).map(|p| (x, p)) }).unwrap();
        let tprove = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let (ok, vc) = verify(&ci, &x, &pr);
        assert!(ok);
        if i > 0 { tv.push(t.elapsed().as_secs_f64() * 1e3); tp.push(tprove * 1e3); } // the first run warms up
        len = (len.0.min(8 * pr.len()), len.1.max(8 * pr.len()));
        calls = vc.hash;
    }
    let tx = &s.jobs[0].0;
    let (_, h) = count(|| s.chain.check_tx(&Ideal, tx, false).unwrap());
    println!("{scale:?} ({ni},{no}) shape {shape}: age {} epochs, lookups {}, calls {} of {} (products {}, adders {}, aux {}), bits {:.2}, verifier calls {calls}, part {} B, validator hashes {h}",
        s.chain.tip() / 2, s.lookups, c.hash, sh.cap() - sh.zb() - 1, c.mul, c.alu, c.aux, sh.bits(), tx.part_bytes(&s.p, &tx.parts[0]).len());
    println!("  proof {} to {} B; medians of {reps}: prove {:.0} ms, verify {:.1} ms", len.0, len.1, median(tp), median(tv));
}
