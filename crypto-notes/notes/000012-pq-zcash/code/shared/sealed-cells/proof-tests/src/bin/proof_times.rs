//! Times on one core: proving with and without the seeded pin, drawing masks, and the second verifier. Medians of RUNS.
use prover::{circuit::*, prove::*};
use proving::{bridge::Second, coins};
use reference::verify::{Hints, Options};
use sc_proof_tests::{copy, objects::*};
use std::time::Instant;

fn median(runs: usize, mut f: impl FnMut()) -> f64 {
    f();
    let mut t: Vec<f64> = (0..runs).map(|_| { let s = Instant::now(); f(); s.elapsed().as_secs_f64() * 1e3 }).collect();
    t.sort_by(f64::total_cmp);
    t[runs / 2]
}
fn main() {
    let runs = std::env::args().nth(1).map_or(21, |x| x.parse().unwrap());
    let pinned = Chain::new(15);
    let baseline = Chain::with(values::value::SHAPE_UNPINNED, "11,52,1,0,0,1,448,6,14,36,18,4,13,26,18@63");
    let tables: Vec<_> = [(&pinned, 0), (&baseline, 0), (&pinned, 7), (&baseline, 7)].iter().map(|(c, j)| c.alone(*j)).collect();
    println!("proving from a table, in ms, with the release check of a hiding proof");
    for pair in tables.chunks(2) {
        let mut t = [vec![], vec![]];
        // a shape that does not hide has no randomness, so each run starts its search for nonces elsewhere
        let one = |c: &Circuit, w: &Witness, run: usize| if c.sh.zk { prove(c, &c.vk, copy(w), &[1; 4], false) }
            else { prove_dbg(c, &c.vk, copy(w), &[1; 4], false, &mut Dbg { nonce0: (run as u64) << 40, ..Default::default() }) };
        for run in 0..runs { for (t, (c, w)) in t.iter_mut().zip(pair) { t.push(median(1, || { one(c, w, run).unwrap(); })); } }
        let m = t.map(|mut t| { t.sort_by(f64::total_cmp); t[runs / 2] });
        let size = |c: &Circuit| 8 * step::proof_len(&c.sh);
        println!("  {} bytes {:.1}, baseline {} bytes {:.1}, {:+.0}%", size(&pair[0].0), m[0], size(&pair[1].0), m[1], 100. * (m[1] / m[0] - 1.));
    }
    println!("random words of one proof: MB; ms from BLAKE2b eight at a time, from the blake2b_simd crate, from BLAKE3");
    for (name, s) in [("P", values::value::SHAPE_UNPINNED), ("A, r = 3", "12,52,1,1,8,1,401,6,13,46,21,5,13,25,20@71")] {
        let n = tape_len(&Shape::parse(s));
        let one_by_one = |s: &base::Dg, n: usize| base::words(&values::Suite::Standard.fnn(&base::bytes(s), "mask", &[], 8 * n));
        let t = [coins::blake2b, one_by_one, coins::blake3].map(|f| median(runs, || { std::hint::black_box(f(&[1; 4], n)); }));
        println!("  {name}: {:.1}; {:.1}, {:.1}, {:.1}", 8e-6 * n as f64, t[0], t[1], t[2]);
    }
    println!("checking, in ms: the verifier, the second with hints given, the second with hints summed");
    for (c, w) in &tables {
        let (second, p) = (Second::of(c), prove(c, &c.vk, copy(w), &[1; 4], false).unwrap());
        let hints = second.summed(&w.x, &p, &Options::default()).hints;
        println!("  {} bytes: {:.2}, {:.1}, {:.0}", 8 * p.len(), median(runs, || assert!(prover::verify::verify(c, &w.x, &p).0)),
            median(runs, || assert!(second.run(&w.x, &p, Hints::Given(hints), &Options::default()).accepts())), median(3, || assert!(second.accepts(&w.x, &p))));
    }
}
