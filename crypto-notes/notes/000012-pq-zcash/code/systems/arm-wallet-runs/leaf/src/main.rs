//! leaf SHAPE [RUNS]: proves the sample circuit of shared/blake3-proof on one thread. Prints a digest of the proof, and the best times.
use prover::{circuit::*, hash::region_digest, prove::*, verify::*};
use std::time::Instant;
#[path = "../../../../shared/blake3-proof/prover/src/bin/leaf.rs"]
#[allow(dead_code)]
mod sample;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 2 {
        eprintln!("usage: leaf SHAPE [RUNS]");
        std::process::exit(2);
    }
    rayon::ThreadPoolBuilder::new().num_threads(1).use_current_thread().build_global().unwrap();
    let (t, shape) = (Instant::now(), Shape::parse(&a[1]));
    let (n, mut c) = (shape.cap() - shape.zb() - 2, Cx::new(Mode::Setup, &shape));
    sample::demo(&mut c, n, 1);
    let circuit = c.finish().1.unwrap();
    build_id(); // a real prover hashes its own binary once
    let (start, mut best, mut proof) = (t.elapsed().as_secs_f64(), [f64::MAX; 2], vec![]);
    for _ in 0..a.get(2).map_or(1, |x| x.parse().unwrap()) {
        let (t, mut c) = (Instant::now(), Cx::new(Mode::Witness, &shape));
        sample::demo(&mut c, n, 7);
        let w = c.finish().0;
        let x = w.x;
        proof = prove(&circuit, &circuit.vk, w, &[1, 2, 3, 4], false).unwrap();
        best[0] = best[0].min(t.elapsed().as_secs_f64());
        let t = Instant::now();
        assert!(verify(&circuit, &x, &proof).0);
        best[1] = best[1].min(t.elapsed().as_secs_f64());
    }
    println!("{} bytes, digest {:016x}\nstart\t{start:.4}\nproof\t{:.4}\ncheck\t{:.4}", 8 * proof.len(), region_digest(&proof)[0], best[0], best[1]);
}
