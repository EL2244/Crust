//! timings merge [runs] : a merge of 16 wallet proofs, one line of phases (ms) a run on stderr, and the native check of one wallet proof.
//! timings fft : nanoseconds a 64-bit butterfly of the prover's additive FFT, by size of the table.
use inputs::*;
use prover::{circuit::*, pcs::ntt, recursion::*, verify::verify};
use std::time::Instant;

const MERGE: &str = "15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15";

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn merge(runs: usize) {
    let sh = Shape::parse(MAIN);
    let mut c = Cx::new(Mode::Setup, &sh);
    sample(&mut c, &sh, 1, 0);
    let node = Node { sh: Shape::parse(MERGE), k: 16, child: 1, two: false, ib: 2 };
    let r = registry(vec![(1, c.finish().1.unwrap())], vec![(2, node.clone())]);
    let ci = r.c[1].as_ref().unwrap();
    let proofs: Vec<_> = (0..16).map(|i| wallet_proof(ci, &ci.vk, 9 + i, 0)).collect();
    let leaves: Vec<Agg> = proofs.iter().map(|(x, p)| Agg { stmt: x[1..5].try_into().unwrap(), proof: p.clone(), acc: vec![], id: 1, height: 0 }).collect();
    let check = (0..5).flat_map(|_| &proofs).map(|(x, p)| {
        let t = Instant::now();
        assert!(verify(ci, x, p).0);
        t.elapsed().as_secs_f64() * 1e3
    });
    let check = median(check.collect());
    let calls = verify(ci, &proofs[0].0, &proofs[0].1).1.hash;
    println!("verifier calls {} merge calls {} committed words a call {} check {:.2} ms", calls, r.n[2].hash, node.sh.words(), check);
    for _ in 0..runs + 1 {
        let o = aggregate(&r, 2, &leaves.iter().collect::<Vec<_>>(), true).unwrap();
        assert!(verify_agg(&r, &o, 8));
    }
}

fn fft() {
    for (w, m) in [(64, 6), (64, 9), (64, 11), (64, 14), (64, 18)] {
        let src: Vec<u64> = (0..(w << m) + 16).map(|i| (i as u64).wrapping_mul(0x9E3779B97F4A7C15)).collect();
        let mut dst = src.clone();
        let reps = (1 << 24 >> m) / w + 1;
        let t = (0..7).map(|_| {
            let t = Instant::now();
            for i in 0..reps {
                unsafe { ntt(dst.as_mut_ptr(), src.as_ptr(), w, m, (i as u64 % 64 + 1) << m, !0, 0) };
            }
            t.elapsed().as_secs_f64() * 1e9 / (reps * (w << m) / 2 * m) as f64
        });
        println!("table of {} kB: {:.3} ns a butterfly", (8 * w << m) / 1024, median(t.collect()));
        std::hint::black_box(&dst);
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|x| x.as_str()) {
        Some("fft") => fft(),
        Some("merge") => merge(a.get(2).map_or(5, |x| x.parse().unwrap())),
        _ => {
            eprintln!("usage: timings fft | merge [runs]");
            std::process::exit(2)
        }
    }
}
