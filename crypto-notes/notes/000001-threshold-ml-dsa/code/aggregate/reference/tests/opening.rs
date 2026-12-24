//! The opening of the outer proof on a small system, against the model in calc/security/recursion-open-late-outer.py: both
//! give the same verdict on the proof that the model wrote, on another claim and on changed words.
use aggregate_reference::constants::{Level, system};
use aggregate_reference::field::{E2, Field, K};
use aggregate_reference::oracle::Key;
use aggregate_reference::outer_hash::Rounds;
use aggregate_reference::{Refusal, code, constants, field, oracle, outer_hash};

#[path = "../src/outer/opening.rs"]
mod opening;

/// The weight of the model, in place of that of a constraint system.
struct W0;

impl W0 {
    fn at(&self, p: &[E2]) -> E2 {
        let mut w = E2::ONE;
        for (i, &z) in p.iter().enumerate() {
            w *= E2::ONE + z + E2([K(i as u64 + 2), K(0)]);
        }
        w
    }
}

/// The plain round of src/outer.rs.
fn plain(t: &mut Rounds, claim: &mut E2) -> Result<E2, Refusal> {
    let c = t.reads(2)?;
    t.pow(2)?;
    let r = t.chal();
    *claim = c[0] + r * (*claim + c[1] + r * c[1]);
    Ok(r)
}

fn verdict(proof: &[u64], block: usize, root: [u64; 4], claim: E2) -> &'static str {
    let mut sys = system(24).unwrap();
    (sys.mu, sys.cut) = (8, 64);
    sys.levels = [(1, 5, 3), (2, 69, 4), (3, 5, 3)].map(|(rate, gq, t)| Level { k: 2, rate, gq, t }).to_vec();
    let key = Key(std::array::from_fn(|i| i as u8));
    let mut t = Rounds::new(sys.byte, key, proof, block).unwrap();
    t.absorb(&[1, 2, 3]);
    let end = opening::points_and_halves(&mut t)
        .and_then(|s| opening::open(&mut t, &sys, &key, claim, &W0, root, s));
    match end {
        Ok(()) if t.proof.done() => "accept",
        Ok(()) => "words left",
        Err(Refusal::Proof(why)) => why,
        Err(other) => panic!("{other:?}"),
    }
}

#[test]
fn the_model_and_the_verifier_agree() {
    let file = include_str!("../../../calc/security/_recursion_opening.txt");
    let lines: Vec<(&str, &str)> = file.lines().filter_map(|line| line.split_once(" = ")).collect();
    let words = |name: &str| -> Vec<u64> {
        let value = lines.iter().find(|line| line.0 == name).unwrap().1;
        value.split(' ').map(|w| u64::from_str_radix(w, 16).unwrap()).collect()
    };
    let (block, proof, claim) = (words("block")[0] as usize, words("proof"), E2::from_words(&words("claim")));
    let root = words("root").try_into().unwrap();
    assert_eq!(verdict(&proof, block, root, claim), "accept");
    let mut compared = 0;
    for &(name, want) in &lines[4..] {
        let (mut proof, mut claim) = (proof.clone(), claim);
        match name.strip_prefix("turn ") {
            Some(i) => proof[i.parse::<usize>().unwrap()] ^= 1,
            None if name == "another claim" => claim += E2::ONE,
            None => {}
        }
        assert_eq!(verdict(&proof, block, root, claim), want, "{name}");
        compared += 1;
    }
    assert!(compared > 100);
}
