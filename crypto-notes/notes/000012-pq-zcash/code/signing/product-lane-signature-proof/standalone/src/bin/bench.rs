//! Sizes and hash calls, or median times, of the six shapes. Usage: bench [proofs for each shape] [times]
//! Proving covers building and testing the witness, but not the prover's check of the finished proof.
use standalone::{oracle::*, prover::Faults, setup::*, wallet::*, *};
use std::time::Instant;
fn main() {
    let arg: Vec<String> = std::env::args().collect();
    let (n, times) = (arg.get(1).map_or(20, |s| s.parse().unwrap()), arg.len() > 2);
    let median = |v: &mut Vec<f64>| { v.sort_by(f64::total_cmp); v[v.len() / 2] };
    for shape in SHAPES {
        let st = Setup::new(shape, *b"spend1", [7; 32]);
        let (rel, device) = (&st.instance.relation, Device::new(&st, &[1; 32]));
        let (mut total, mut calls, mut t) = (0, 0, [vec![], vec![]]);
        for i in 0..n {
            let m = [i as u8; 32];
            let signature = device.sign(&st.instance.ctx, &m, &m);
            let t0 = Instant::now();
            let (mu, witness) = st.instance.witness(&device.pk, &m, &signature).unwrap();
            assert_eq!(rel.clauses(&witness, &mu), [true; 3]);
            let proof = prove_with(&st, &mu, &witness, &mut coins(&[2; 32], &[0; 32], &st, &mu, &witness, &[3; 32], &m, 0), Faults { unchecked: true, ..Faults::default() }).unwrap();
            let (t1, oracle) = (Instant::now(), Oracle::default());
            verify_with(&st, &mu, &proof, &oracle).unwrap();
            for (t, d) in t.iter_mut().zip([t1 - t0, t1.elapsed()]) { t.push(d.as_secs_f64() * 1e3); }
            (total, calls) = (total + 64 + proof.len(), oracle.calls.get());
        }
        let name = if shape.set.k == 6 { 65 } else { 87 };
        if times { println!("{name} t, d {} {} | prove {:.1} verify {:.1} ms", shape.t, shape.d, median(&mut t[0]), median(&mut t[1])); continue; }
        println!("{name} t, d {} {} | n_w {} n_l {} R {} masks {} segments {} sampler constraints {} kappa {} | mean bytes {:.0} | verifier's hash calls {calls}",
            shape.t, shape.d, rel.words, rel.linear_words, st.rows, 128 * st.rows - rel.words, rel.segments.len(), rel.row_count(), st.kappa, total as f64 / n as f64);
    }
}
