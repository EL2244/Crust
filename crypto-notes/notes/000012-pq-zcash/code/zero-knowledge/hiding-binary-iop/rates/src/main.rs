//! Rates outside the circuit, on one core: hash calls made one at a time and sixteen at a time, and the two sources of
//! the prover's randomness.
use prover::{
    circuit::Shape,
    hash::*,
    pcs::{commit, Fmt},
    prove::tape_len,
};
use std::{hint::black_box, time::Instant};

fn best(runs: usize, mut f: impl FnMut()) -> f64 {
    (0..runs)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_secs_f64()
        })
        .fold(f64::MAX, f64::min)
}

fn main() {
    let n = 1u64 << 22;
    let t = best(5, || {
        let mut k = [1, 2, 3, 4];
        for i in 0..n {
            k = h(i, &k, &[i; 8]);
        }
        black_box(k);
    });
    println!("hash call, one at a time: {:.1} ns", t / n as f64 * 1e9);
    // Grinding hashes sixteen nonces at a time.
    let mut calls = 0;
    let t = best(5, || calls = (0..16).map(|i| (grind(i, &[i; 4], &[0; 8], 20).unwrap() >> 4) + 1 << 4).sum::<u64>());
    println!("hash call, in grinding: {:.1} ns", t / calls as f64 * 1e9);
    // Committing 64 strata of 2^12 leaves of 76 words, all equal, so that nothing is encoded: 9 calls a leaf and 2,340
    // a tree.
    let f = Fmt { level: 1, w: 76, salt: false, ns: 0, bin: false, zero: 0, sid: 0 };
    let msg = prg(&[2; 4], 0, 76 + 8);
    let t = best(5, || {
        black_box(commit(&msg, f, 0, 12, 64, &[], &[0; 4], &[]).root);
    });
    println!("hash call, in Merkle leaves and nodes: {:.1} ns", t / (64. * (9. * 4096. + 2340.)) * 1e9);
    for s in ["11,49,1,1,8,0,512,6,12,48,18,4,12,28,19", "10,49,1,1,8,0,224,6,13,35,18,4,12,25,18"] {
        let w = tape_len(&Shape::parse(s));
        let seeded = best(5, || {
            black_box(prg(&[1; 4], 0, w));
        });
        let hardware = best(3, || {
            black_box(true_words(w));
        });
        println!(
            "randomness of {s}: {} bytes, generator {:.1} ms, RDSEED {:.0} ms ({:.1} MB/s)",
            8 * w,
            seeded * 1e3,
            hardware * 1e3,
            8e-6 * w as f64 / hardware
        );
    }
}
