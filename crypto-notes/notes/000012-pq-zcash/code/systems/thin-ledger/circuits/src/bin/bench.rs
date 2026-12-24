//! Proving and checking times and proof sizes. Set RAYON_NUM_THREADS=1 for one core.
use circuits::{relation::*, sample::*, seal, shapes::*, *};
use prover::{circuit::*, prove::prove, verify::verify};
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn time(name: &str, build: impl Fn(&mut Cx)) {
    let (size, circuit) = smallest(&build).unwrap();
    let (mut proving, mut checking, mut bytes, mut calls, mut seed) = (vec![], vec![], vec![], 0, 0);
    for _ in 0..15 {
        let t = Instant::now();
        let (x, proof) = loop {
            let mut c = Cx::new(Mode::Witness, &circuit.sh);
            build(&mut c);
            assert!(c.ok);
            let w = c.finish().0;
            let x = w.x;
            seed += 1;
            if let Some(p) = prove(&circuit, &circuit.vk, w, &[seed, 1, 1, 1], false) {
                break (x, p);
            }
        };
        proving.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        let (ok, n) = verify(&circuit, &x, &proof);
        checking.push(t.elapsed().as_secs_f64());
        assert!(ok);
        bytes.push(8. * proof.len() as f64);
        calls = n.hash;
    }
    println!(
        "{name}: shape {size} ({:.1} bits a round), prove {:.2} s, check {:.1} ms, {:.1} kB, {calls} calls to verify",
        circuit.sh.bits(),
        median(proving),
        1e3 * median(checking),
        median(bytes) / 1e3
    );
}
fn main() {
    for p in [LOW, HIGH] {
        let cases = payments(p, work_steps(&p));
        for (label, i) in [("pay, one output", 2), ("pay, two outputs", 3), ("work", 7), ("fund, two outputs", 0)] {
            let (_, s, w) = &cases[i];
            time(&format!("{} {label}", p.name), |c| {
                relation(c, &p, *s, w);
            });
        }
        let q = p.with_swap();
        let (_, s, w) = &swaps(q)[2];
        time(&format!("{} pay with the swap's branches", p.name), |c| {
            relation(c, &q, *s, w);
        });
    }
    let w = sealing(&payments(LOW, 20)[6..].iter().map(|c| c.2.x.clone()).collect::<Vec<_>>());
    time("seal, 54 slots", |c| {
        seal::seal(c, &w);
    });
}
