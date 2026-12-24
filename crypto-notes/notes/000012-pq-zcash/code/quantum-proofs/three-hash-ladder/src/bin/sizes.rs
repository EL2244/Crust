//! Makes and verifies each proof, and prints its size and counts.
use ladder::{bench::*, format::*};

fn main() {
    let (all, mut r) = (cases(), base::Rng::new(2));
    println!("proof          blocks  of room   bytes  verifier calls  without L5  bits    w  log2 N  log2 of tree calls");
    for x in &all {
        let (f, s) = (&x.format, x.format.shape());
        let (d, p) = x.prove(&mut r);
        assert!(f.verify(&d, &p) && p.len() == f.verifier().read);
        let mut plain = Format { circuit: f.circuit.clone(), reg: f.reg, gates: f.gates.clone() };
        plain.circuit.sh.half = false;
        let region = f.circuit.reg.as_ref().map_or(0, |r| r.nblk);
        let calls = if s.sponge() { "-".into() } else { format!("{:.2}", (tree_compressions(s) as f64).log2()) };
        println!(
            "{:14} {:6} {:8} {:7} {:15} {:11} {:7.2} {:2} {:7.2} {:>10}",
            x.name, f.gates.hash + region, s.cap() - s.zb() - 1, 8 * p.len(), f.verifier().hash, plain.verifier().hash,
            s.bits(), last_words(s), ((s.lv[0].t << s.lv[0].d) as f64).log2(), calls
        );
    }
    let ladder: Vec<&Format> = all.iter().map(|x| &x.format).filter(|f| f.shape().half).collect();
    println!("keys of the {} formats on Keccak blocks are distinct: {}", ladder.len(), keys_are_distinct(&ladder));
}
