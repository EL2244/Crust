//! False signatures against the slot circuit, and larger classes from prover to verifier.
include!("kit/name.rs");
#[path = "../../flat-verify/tests/parts/classes.rs"]
mod classes;
mod kit;

use engine::boolean::circuit::{Circuit, Term};
use engine::boolean::slot;
use flat_prove::{Pool, Signature, SlotOracle};
use flat_verify::Refused;
use flat_verify::boolean::fixed;
use flat_verify::mldsa::Shake256;
use harness::seed::Seeds;
use kit::*;
use std::collections::BTreeSet;

/// Under a key with t1 = 0, z = 0 with any hints needs no secret. Gives the signature with at most 55 of the
/// hints 0, 1, ... of polynomial 0, and the challenge seed that all of them give.
fn signature(key: &Key, message: &[u8], hints: usize) -> (Signature, [u8; 48]) {
    let tr: [u8; 64] = Shake256::new(&[key]).bytes();
    let mu: [u8; 64] = Shake256::new(&[&tr, message]).bytes();
    let mut w1 = [0u8; 768];
    for i in 0..hints {
        w1[i / 2] |= 15 << (4 * (i % 2))
    }
    let seed: [u8; 48] = Shake256::new(&[&mu, &w1]).bytes();
    let mut s = [0u8; 3309];
    s[..48].copy_from_slice(&seed);
    for pair in s[48..3248].chunks_mut(5) {
        pair.copy_from_slice(&(1u64 << 19 | 1 << 39).to_le_bytes()[..5])
    }
    for i in 0..hints.min(55) {
        s[3248 + i] = i as u8
    }
    s[3303..].fill(hints.min(55) as u8);
    (s, seed)
}
/// SampleInBall of FIPS 204.
fn ball(seed: &[u8; 48]) -> [i32; 256] {
    let mut x = Shake256::new(&[seed]);
    let (signs, mut c) = (u64::from_le_bytes(x.bytes()), [0; 256]);
    for i in 207..256 {
        let j = std::iter::repeat_with(|| x.byte() as usize).find(|j| *j <= i).unwrap();
        c[i] = c[j];
        c[j] = 1 - 2 * (signs >> (i - 207) & 1) as i32
    }
    c
}
/// Gives slot 0 these hints and this challenge, and fills the circuit's words again.
fn refill(o: &mut SlotOracle, (circuit, layout): (&Circuit, &slot::Layout), hints: usize, c: [i32; 256]) {
    let n = o.words.n;
    for i in 0..256 {
        let at = 4 * (i % 16);
        let h = &mut o.block_mut()[(16 * 30 + i / 16) << n];
        *h = *h & !(4 << at) | u64::from(i < hints) << (at + 2);
        let w = &mut o.block_mut()[(16 * 62 + i / 16) << n];
        *w = *w & !(12 << at) | u64::from(c[i] == 1) << (at + 2) | u64::from(c[i] == -1) << (at + 3)
    }
    let two = slot::fill_first_units(circuit, layout, &mut o.words);
    assert!(slot::fill_last_units(layout, &mut o.words, &two).is_empty());
    slot::fill_masks(layout, &mut o.words)
}
fn list() -> Signed {
    let mut v = Signed::new(Seeds::Fixed("circuit"), 3, 4, b"a block");
    v.keys[0][32..].fill(0);
    v.signatures[0] = signature(&v.keys[0], &v.message, 55).0;
    harness::stock::assert_verifies(&v.keys[0], CONTEXT, b"a block", &v.signatures[0]);
    v
}
/// The twin with 55 hints passes. 56 hints, and a challenge that is not SampleInBall's, are refused.
fn verdicts(v: &Signed, verdict: impl Fn(usize, [i32; 256]) -> Result<Vec<usize>, Refused>) {
    let c = |hints| ball(&signature(&v.keys[0], &v.message, hints).1);
    assert_eq!(verdict(55, c(55)), Ok(v.indices.clone()));
    assert!(matches!(verdict(56, c(56)), Err(Refused::Proof(_))));
    let mut turned = c(55);
    turned.rotate_left(1);
    assert!(matches!(verdict(55, turned), Err(Refused::Proof(_))))
}
#[cfg(not(feature = "gf192"))]
#[test]
fn the_whole_form_refuses_false_signatures() {
    use flat_prove::held::Stage;
    let (v, (circuit, layout)) = (list(), flat_prove::boolean::slot_circuit());
    let setup = Setup::new(FORMS[0].0, &v.keys);
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Held(kind, held, prover) = &setup else { unreachable!() };
    let (signatures, messages) =
        (&v.signatures.iter().collect::<Vec<_>>(), flat_verify::Messages::One(&v.message));
    let votes = flat_prove::Votes { keys: &v.keys, held, indices: &v.indices, messages, signatures };
    let pin = flat_verify::pins::pin(*kind, 3).unwrap();
    verdicts(&v, |hints, c| {
        let tamper = |at: Stage| {
            if let Stage::Built(o, _) = at {
                refill(o, (&circuit, &layout), hints, c)
            }
        };
        setup.check(&v.message, &prover.attempt(&pin, votes, votes, 0, &tamper).unwrap(), &Pool)
    })
}
#[cfg(not(feature = "gf128"))]
#[test]
#[cfg_attr(
    not(any(feature = "gf192", target_feature = "avx512f")),
    ignore = "the registered build runs it with no flag"
)]
fn the_registered_form_refuses_false_signatures() {
    use flat_prove::registered::{Stage, Votes};
    let (v, layout) = (list(), flat_prove::boolean::registered_circuit().1);
    let setup = Setup::new(Form::Registered, &v.keys);
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Registered(key_table, prover) = &setup else { unreachable!() };
    let public = flat_verify::registered::statement::public_words(&v.message).unwrap();
    let circuit = prover.slot.with_public(&public).prepared.circuit;
    let signatures = &v.signatures.iter().collect::<Vec<_>>();
    let votes = Votes { keys: &v.keys, key_table, indices: &v.indices, message: &v.message, signatures };
    let pin = flat_verify::pins::registered(4, 3).unwrap();
    verdicts(&v, |hints, c| {
        let tamper = |at: Stage| {
            if let Stage::Built(o) = at {
                refill(o, (&circuit, &layout), hints, c)
            }
        };
        setup.check(&v.message, &prover.attempt(&pin, votes, votes, 0, &tamper).unwrap(), &Pool)
    })
}
/// 65 of 70 signers take the classes of 2^8 slots, and 64 of 64 leave no room for a rounded digest at 2^6.
#[test]
#[cfg_attr(not(target_feature = "avx512f"), ignore = "takes minutes without vector instructions")]
fn larger_classes_prove_and_check() {
    for (s, n) in [(65, 70), (64, 64)] {
        let v = Signed::new(Seeds::Fixed("circuit"), s, n, b"a block");
        for (form, ..) in FORMS {
            let setup = Setup::new(form, &v.keys);
            let object = setup.aggregate(&v).unwrap();
            assert_eq!(setup.check(&v.message, &object, &Pool), Ok(v.indices.clone()))
        }
    }
}
/// Fills each class, and writes its object for the test of the same name in the verifier's crate.
#[test]
#[ignore = "takes up to 18 GB, and FLAT_OBJECTS names a folder"]
fn each_class_has_an_object() {
    for (form, byte, s, n) in classes::classes() {
        let v = Signed::new(Seeds::Fixed("classes"), s, n, b"a block");
        let setup = Setup::new(form, &v.keys);
        let object = setup.aggregate(&v).unwrap();
        assert_eq!(setup.check(&v.message, &object, &Pool), Ok(v.indices));
        std::fs::write(classes::file(byte), object).unwrap()
    }
}
/// Under a key with t1 = 0 each z has a signature, which only the bound on z can refuse.
#[cfg(not(any(feature = "gf128", feature = "gf192")))]
#[test]
fn the_provers_refuse_a_long_z() {
    use mldsa::Set::MlDsa65;
    let with = |x: u32| {
        let (mut v, mut z, mut w1, hint) = (list(), [[0; 256]; 7], [[0; 256]; 8], [[false; 256]; 8]);
        z[4][255] = x;
        mldsa::PublicKey::expand(MlDsa65, &v.keys[0]).unwrap().recompute(&[0; 48], &z, &hint, &mut w1);
        let mu = mldsa::hash::mu_internal(&mldsa::hash::tr(&v.keys[0]), &v.message);
        let seed = mldsa::hash::commitment_hash(MlDsa65, &mu, &w1);
        assert!(mldsa::encode::sig_encode(MlDsa65, &seed, &z, &hint, &mut v.signatures[0]));
        v
    };
    for (most, long) in [(524_091, 524_092), (8_380_417 - 524_091, 8_380_417 - 524_092)] {
        let (v, w) = (with(most), with(long));
        harness::stock::assert_verifies(&v.keys[0], CONTEXT, b"a block", &v.signatures[0]);
        for (form, name, _) in FORMS {
            let setup = Setup::new(form, &v.keys);
            assert_eq!(setup.aggregate(&w), Err(flat_prove::Error::Signature(0)), "{name}");
            assert!(setup.aggregate(&v).is_ok(), "{name}")
        }
    }
}
#[cfg(not(feature = "gf192"))]
#[test]
#[cfg_attr(
    not(any(feature = "gf128", target_feature = "avx512f")),
    ignore = "the build for category 1 runs it with no flag"
)]
fn each_index_may_sign_its_own_message() {
    let (seeds, text) = (Seeds::Fixed("circuit"), |i: usize| vec![i as u8; 1 + 70 * i]);
    let mut v = Signed::new(seeds, 3, 4, b"");
    for (i, s) in v.indices.iter().zip(&mut v.signatures) {
        *s = signer(seeds, *i).sign(CONTEXT, &text(*i)).try_into().unwrap()
    }
    let all: Vec<_> = (0..4).map(|i| message(&text(i))).collect();
    let mut each: Vec<&[u8]> = all.iter().map(|m| &m[..]).collect();
    let setup = Setup::new(FORMS[0].0, &v.keys);
    #[allow(irrefutable_let_patterns, reason = "one build has no other form")]
    let Setup::Held(kind, held, prover) = &setup else { unreachable!() };
    let (signatures, messages) =
        (&v.signatures.iter().collect::<Vec<_>>(), flat_verify::Messages::ByIndex(&each));
    let votes = flat_prove::Votes { keys: &v.keys, held, indices: &v.indices, messages, signatures };
    let object = prover.aggregate(*kind, votes).unwrap();
    assert_eq!(flat_verify::verify(*kind, held, messages, &object, &Pool), Ok(v.indices.clone()));
    each.swap(v.indices[0], v.indices[1]);
    let swapped = flat_verify::Messages::ByIndex(&each);
    assert!(matches!(flat_verify::verify(*kind, held, swapped, &object, &Pool), Err(Refused::Proof(_))))
}
/// An expression by its place (a unit's input or not, unit or row, lane or expression), and one of its bits.
type Place = (bool, usize, usize, u64);
/// The ones of T, each with the word and the bit that it reads, and the ones of Kc.
fn ones(c: &Circuit) -> (BTreeSet<(Place, usize, u64)>, BTreeSet<Place>) {
    let rows = c.gen_rows.iter().map(|r| vec![&r.a1, &r.b1, &r.c1, &r.a2, &r.b2, &r.c2]).enumerate();
    let units = c.units.iter().map(|u| u.input.iter().collect::<Vec<_>>()).enumerate();
    let (mut terms, mut constants) = (BTreeSet::new(), BTreeSet::new());
    let bits = |m: u64| (0..64).filter(move |b| m >> b & 1 == 1);
    for (unit, (n, all)) in rows.map(|r| (false, r)).chain(units.map(|u| (true, u))) {
        for (l, x) in all.into_iter().enumerate() {
            constants.extend(bits(x.konst).map(|b| (unit, n, l, b)));
            for t in &x.terms {
                let (word, pairs): (_, Vec<_>) = match *t {
                    Term::Rot { word, mask, rot } => {
                        (word, bits(mask).map(|b| ((b + rot as u64) % 64, b)).collect())
                    }
                    Term::Spread { word, bit, mask } => (word, bits(mask).map(|b| (b, bit as u64)).collect()),
                };
                for entry in pairs.into_iter().map(|(to, from)| ((unit, n, l, to), word as usize, from)) {
                    if !terms.remove(&entry) {
                        terms.insert(entry);
                    }
                }
            }
        }
    }
    (terms, constants)
}
/// Rows, words and units fit the fields in which the tables pack them, and the steps that the verifier fixes.
#[test]
fn the_circuit_fits_the_tables() {
    let c = flat_prove::boolean::slot_circuit().0;
    let (terms, constants) = ones(&c);
    assert_eq!((terms.len(), constants.len()), (363_715, 33_690));
    assert!(
        c.gen_rows.len() <= 1 << (fixed::LOG_INDEX - 3) && terms.iter().all(|t| t.1 >> fixed::LOG_WORDS == 0)
    );
    let steps: Vec<_> = c.units.iter().map(|u| (u.t0, &u.rc[..])).collect();
    assert_eq!(steps, (0..fixed::UNITS).map(|u| (fixed::ROUNDS * u, &fixed::RC[..])).collect::<Vec<_>>())
}
/// The registered circuit differs by the 512 entries that the verifier moves, and by nothing else.
#[cfg(not(feature = "gf128"))]
#[test]
fn the_registered_circuit_moves_mu_alone() {
    let (whole, registered) =
        (ones(&flat_prove::boolean::slot_circuit().0), ones(&flat_prove::boolean::registered_circuit().0));
    let at = |word: usize| -> BTreeSet<_> {
        (0..512)
            .map(|i| ((true, fixed::MU_UNIT, i / 64, i as u64 % 64), word + i / 64, i as u64 % 64))
            .collect()
    };
    assert!(whole.0.difference(&registered.0).eq(&at(fixed::MU_AT)));
    assert!(registered.0.difference(&whole.0).eq(&at(fixed::COMPUTED_MU_AT)));
    assert!(whole.1 == registered.1)
}
