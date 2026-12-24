//! Compares keys, signatures and verdicts with those of the MQOM team's code on random and extreme
//! inputs, and prints a count of the agreeing cases for each kind. It fails if any case differs.
//!
//!     ROUNDS=2048 differential DIRECTORY      with mqom-SET.so for each set

#[path = "../../../../../000006-faest/potluck/rust/crates/tf-core/tests/support/differential.rs"]
mod differential;
#[path = "../tests/support/reference.rs"]
mod reference;
#[path = "../tests/support/signer.rs"]
mod signer;

use differential::{Counts, below, damage, edge, later, message, resized};
use mqom::{Params, PublicKey, SecretKey};
use reference::Reference;
use signer::{Part, Signer};
use std::ops::Range;
use tf_core::{Gf128, Prg, shake::Shake128};

/// The names and places of the fields of a signature, with those of repetition `e`.
fn fields(params: &Params, e: usize) -> [(&'static str, usize, usize); 7] {
    let (start, path) = (52 + e * 16 * (params.depth + 4), 16 * params.depth);
    [
        ("changed: sig_id", 0, 32),
        ("changed: salt", 32, 16),
        ("changed: counter", 48, 4),
        ("changed: nodes", start, path),
        ("changed: hidden commitment", start + path, 32),
        ("changed: correction", start + path + 32, 16),
        ("changed: alpha_1", start + path + 48, 16),
    ]
}

/// Signers that deviate from `honest`, with the verdict where the deviation determines it.
fn deviations(prg: &mut Prg, honest: &Signer, round: usize) -> Vec<(&'static str, Signer, Option<bool>)> {
    let params = honest.key.params;
    let with = |change: &mut dyn FnMut(&mut Signer)| {
        let mut signer = honest.clone();
        change(&mut signer);
        signer
    };
    let (e, bit) = (below(prg, params.tau), Gf128::new(1 << below(prg, 128)));
    let i = [0, params.leaves() - 1, below(prg, params.leaves())][round % 3];
    let wrong = |part, hide: Option<usize>| Signer {
        error: Some((e, part, bit)),
        hide: hide.map(|i| (e, i)),
        ..honest.clone()
    };
    let enough = params.grinding - 1;
    let mut all = vec![
        ("signer: any roots", honest.clone(), Some(true)),
        ("signer: a later counter", with(&mut |s| s.first_counter = later(prg)), Some(true)),
        ("signer: just enough zero bits", with(&mut |s| s.zero_bits = Some(enough)), Some(true)),
        ("signer: one zero bit too few", with(&mut |s| s.zero_bits = Some(enough - 1)), Some(false)),
        (
            "signer: too few zero bits",
            with(&mut |s| s.zero_bits = Some(below(prg, enough as usize) as u32)),
            Some(false),
        ),
        (
            "signer: a wrong bit of the solution",
            with(&mut |s| s.x[below(prg, 32)] ^= 1 << below(prg, 8)),
            Some(false),
        ),
        (
            "signer: a wrong bit of y",
            with(&mut |s| s.key.y[below(prg, 32)] ^= 1 << below(prg, 8)),
            Some(false),
        ),
        ("signer: a wrong alpha_0", wrong(Part::Answer(0), None), Some(false)),
        ("signer: a wrong node", wrong(Part::Level(below(prg, params.depth)), None), Some(false)),
        ("signer: a wrong alpha_1", wrong(Part::Answer(1), None), None),
        ("signer: a wrong correction", wrong(Part::Correction, None), None),
        ("signer: a wrong leaf commitment", wrong(Part::Leaf(i), None), None),
    ];
    // These need a longer search.
    if round.is_multiple_of(16) {
        all.push(("signer: a wrong alpha_1, leaf 0 hidden", wrong(Part::Answer(1), Some(0)), Some(true)));
        all.push(("signer: a wrong correction, leaf 0 hidden", wrong(Part::Correction, Some(0)), Some(true)));
        all.push((
            "signer: a wrong leaf commitment, that leaf hidden",
            wrong(Part::Leaf(i), Some(i)),
            Some(true),
        ));
    }
    all
}

fn compare(
    directory: &str,
    params: &'static Params,
    prg: &mut Prg,
    rounds: Range<usize>,
) -> (Counts, [u8; 4]) {
    let theirs = Reference::load(&format!("{directory}/mqom-{}.so", params.name()));
    let (mut counts, mut digest) = (Counts::default(), Shake128::new());
    let verify = |counts: &mut Counts, kind, key: &PublicKey, message: &[u8], signature: &[u8], expected| {
        let verdict = theirs.verify(&key.to_bytes(), message, signature);
        counts.add(kind, key.verify(message, signature), verdict, expected);
    };

    for round in rounds {
        let (x, seed, message) = (edge(prg), edge(prg), message(prg, round));
        let (key, (secret, their_public)) = (SecretKey::new(params, x, seed), theirs.keygen(&x, &seed));
        let public = *key.public_key();
        let same = their_public == public.to_bytes() && secret[..] == [&their_public[..], &x].concat();
        counts.add("key: equal", true, same, None);

        let (master, salt) = (edge(prg), edge(prg));
        let signature = key.sign_with(Gf128::from_bytes(master), Gf128::from_bytes(salt), &message);
        counts.add(
            "signature: equal",
            true,
            signature == theirs.sign(&secret, &master, &salt, &message),
            None,
        );
        verify(&mut counts, "signature: accepted", &public, &message, &signature, Some(true));
        digest.absorb(&signature);

        for (kind, start, length) in fields(params, round % params.tau) {
            let changed = damage(prg, &signature, start..start + length);
            verify(&mut counts, kind, &public, &message, &changed, Some(false));
        }
        for changed in resized(prg, &signature) {
            verify(&mut counts, "changed: length", &public, &message, &changed, Some(false));
        }
        let other =
            PublicKey::from_bytes(params, &damage(prg, &public.to_bytes(), 0..64).try_into().unwrap());
        verify(&mut counts, "changed: public key", &other, &message, &signature, Some(false));
        let other = if round.is_multiple_of(2) {
            [&message[..], &[0]].concat()
        } else {
            damage(prg, &message, 0..message.len())
        };
        verify(&mut counts, "changed: message", &public, &other, &signature, Some(false));

        let roots = (0..params.tau).map(|_| Gf128::from_bytes(edge(prg))).collect();
        for (kind, signer, expected) in
            deviations(prg, &Signer::honest(&key, roots, Gf128::from_bytes(salt)), round)
        {
            let signature = signer.sign(&message);
            verify(&mut counts, kind, &signer.key, &message, &signature, expected);
            digest.absorb(&signature);
        }
    }
    (counts, digest.finish().bytes())
}

fn main() {
    let directory = std::env::args().nth(1).expect("usage: differential DIRECTORY");
    differential::run(&Params::ALL.map(|params| (params.name(), params)), |params, prg, rounds| {
        compare(&directory, params, prg, rounds)
    });
}
