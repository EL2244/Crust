//! times [RUNS]: medians in milliseconds. Proving includes the witness and the prover's check of its own proof.
use ladder::bench::*;
use std::time::Instant;

fn main() {
    let runs = std::env::args().nth(1).map_or(41, |x| x.parse().unwrap_or(0));
    if runs == 0 {
        eprintln!("usage: times [RUNS]");
        std::process::exit(2)
    }
    let (all, mut r) = (cases(), base::Rng::new(3));
    let mut t = vec![[vec![], vec![]]; all.len()];
    // the proofs take turns, so that a slow spell of the machine falls on all of them
    for _ in 0..runs {
        for (x, t) in all.iter().zip(&mut t) {
            let a = Instant::now();
            let (d, p) = x.prove(&mut r);
            let b = Instant::now();
            assert!(x.format.verify(&d, &p));
            t[0].push((b - a).as_secs_f64() * 1e3);
            t[1].push(b.elapsed().as_secs_f64() * 1e3);
        }
    }
    println!("proof          proving: quartile  median  quartile   verifying");
    for (x, t) in all.iter().zip(&mut t) {
        t.iter_mut().for_each(|v| v.sort_by(f64::total_cmp));
        println!("{:14} {:17.1} {:7.1} {:9.1} {:11.2}", x.name, t[0][runs / 4], t[0][runs / 2], t[0][3 * runs / 4], t[1][runs / 2]);
    }
}
