//! program_test R JUNK_P JUNK_A STRIDE: the table of F.6 for the programs of P and of A with R checks.
//! Words of proofs, constraints and words of programs are taken with the given stride.
use program_test as pt;
use prover::field::F;
use rayon::prelude::*;
use sc_seal::{program::*, sample::*, seal::*};
use std::time::Instant;

fn hints(p: &Program, s: &Slot) -> [reference::field::F; 4] {
    std::array::from_fn(|i| {
        reference::field::F(if i < 2 || p.reads.region.is_some() { s.exports[p.reads.v + i].0 } else { [0; 3] })
    })
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let w = World::standard(a[1].parse().unwrap());
    let stride: usize = a[4].parse().unwrap();
    let (r, pay) = (Rules::new(w.reg.reg, 1, 1, w.lanes(), &[]), w.payments(16));
    let t = Instant::now();
    assert!(r.start());
    println!("time start-up test, 40 junk proofs a program: {:.2} s", t.elapsed().as_secs_f64());
    for (l, name) in ["P", "A"].iter().enumerate() {
        let (lane, junk): (_, u64) = (&r.lanes[l], a[2 + l].parse().unwrap());
        let (p, s, text) = (&lane.program, lane.subject().unwrap(), lane.program.encode());
        let q = pt::Program::parse(&text).unwrap();
        let j = s.junk(1);
        let trace = q.run(&j.0, &j.1, &j.2, pt::Shift::None).unwrap();
        println!("{name}: calls {} auxiliary words {} constraints {} sites' constraints {} others {} divisions {} exported elements {} words of the program {}",
            p.calls.len(), p.aux, p.linear.len(), p.linear.len() - trace.checks.len(), trace.checks.len(), trace.divisions.len(), p.exports.len(), text.len());
        println!("{name}: site test {}", if pt::sites(&q, &s, 5) { "passed" } else { "FAILED" });
        // the verdicts of the reference verifier, of the interpreter and of the verifier that fills the slot, with the true hints
        let verdicts = |x: &[u64; 8], proof: &[u64]| {
            let slot = witness(p, &lane.matrices.wallet, &r.reg, x[..4].try_into().unwrap(), proof, [F::ZERO; 4]);
            let h = hints(p, &slot);
            [
                s.expected(x, proof, &h).accepts,
                q.run(x, proof, &h, pt::Shift::None).unwrap().values.iter().all(|v| *v == 0),
                slot.ok,
            ]
        };
        println!(
            "{name}: honest proofs accepted by all three: {} of 16",
            pay[l].par_iter().filter(|x| verdicts(&r.public(l, &x.0), &x.1) == [true; 3]).count()
        );
        let (x, proof) = (r.public(l, &pay[l][0].0), &pay[l][0].1);
        let flips: Vec<usize> = (0..proof.len() + 4).step_by(stride).collect();
        let refused = flips
            .par_iter()
            .filter(|i| {
                let (mut x, mut y) = (x, proof.clone());
                *(if **i < 4 { &mut x[**i] } else { &mut y[**i - 4] }) ^= 1 << (**i * 7 % 64);
                verdicts(&x, &y) == [false; 3]
            })
            .count();
        println!("{name}: flipped bits refused by all three: {refused} of {}", flips.len());
        let equal = (0..junk)
            .into_par_iter()
            .filter(|i| {
                let j = s.junk(1000 + i);
                q.run(&j.0, &j.1, &j.2, pt::Shift::None)
                    .is_some_and(|t| pt::agrees(&q, &t, &s.expected(&j.0, &j.1, &j.2)))
            })
            .count();
        println!("{name}: junk proofs with equal values: {equal} of {junk}");
        let same = (0..40)
            .filter(|i| {
                let mut g = pt::stream(*i);
                let w: Vec<u64> = (0..p.words()).map(|_| g()).collect();
                let e: Vec<F> = q.exports(&w).iter().map(|x| F(x.0)).collect();
                sc_seal::glue::loads(p, &lane.plan, &w, &q.values(&w), &e, g)
            })
            .count();
        println!("{name}: false witnesses with equal values in checker and interpreter: {same} of 40");
        let (few, many) = (pt::Trials::new(&s, 7, 2), pt::Trials::new(&s, 77, 40));
        let caught = |text: &[u64]| !few.pass(text, &s, 3) || !many.pass(text, &s, 4);
        let groups = p.groups();
        println!(
            "{name}: blanked groups caught: {} of 4",
            groups.iter().filter(|g| caught(&p.blank(&g.1).encode())).count()
        );
        let single: Vec<u32> = (0..p.linear.len() as u32).step_by(stride).collect();
        println!(
            "{name}: single constraints blanked, caught: {} of {}",
            single.par_iter().filter(|c| caught(&p.blank(&[**c]).encode())).count(),
            single.len()
        );
        let words: Vec<usize> = (0..text.len()).step_by(stride).collect();
        let missed: Vec<usize> = words
            .par_iter()
            .copied()
            .filter(|i| {
                let mut t = text.clone();
                t[*i] ^= 1;
                !caught(&t)
            })
            .collect();
        println!("{name}: programs with one word changed, caught: {} of {}", words.len() - missed.len(), words.len());
        let mut kinds = std::collections::BTreeMap::new();
        for i in &missed {
            *kinds.entry(p.describe(*i)).or_insert(0) += 1;
        }
        println!("{name}: not caught: {kinds:?}");
        // a change that drops a term, or moves it to another word, is harmless if the values agree on every input
        let same = |i: usize| {
            let (old, new) = if text[i] == 1 { (text[i - 1], None) } else { (text[i], Some(text[i] ^ 1)) };
            many.0.iter().all(|(j, _)| {
                let w = q.run(&j.0, &j.1, &j.2, pt::Shift::None).unwrap().words;
                w[old as usize] == new.map_or(0, |x| w[x as usize])
            })
        };
        println!("{name}: of these, terms dropped from a word that is always 0, or moved to an equal word: {}", missed.iter().filter(|i| same(**i)).count());
    }
}
