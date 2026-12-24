//! What stored states give, with all rules kept (proofs/stateless-four.md, section 8).
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
use attacks_stateless::algebra::{forges, polys, s1_from_s2, sum};
use attacks_stateless::{report, roomy};
use common::{CALM, World, four_triples};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::encode::{SecretParts, pk_decode, sk_encode};
use mldsa::ring::from_signed;
use mldsa::{MAX_K, MAX_L, Set};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::formatted;
use nunatak_stateless::reference::sign_in_clear;

/// s1 and s2 as the thief of these stored states adds them up. A piece that no state holds counts as zero.
fn read(states: &[&[u8]]) -> Vec<u32> {
    let keys: Vec<Keys> = states.iter().map(|s| Keys::decode(s).expect("stored keys")).collect();
    let zero = vec![0; 2816];
    let piece = |j: usize| keys.iter().find(|k| k.me != j).map_or(&zero[..], |k| &k.pieces[j][..]);
    sum(&[piece(0), piece(1), piece(2), piece(3)])
}

#[test]
fn two_stored_states_give_the_key_and_one_does_not() {
    roomy(|| {
        let w = World::generate(Seeds::Fixed("attacks-stateless/states"));
        let mut won = [0; 2];
        for i in 0..4 {
            won[0] += usize::from(forges(&w.pk, &polys(&read(&[&w.stored[i]]))[..5]));
            for l in i + 1..4 {
                won[1] += usize::from(forges(&w.pk, &polys(&read(&[&w.stored[i], &w.stored[l]]))[..5]));
            }
        }
        report("one stored state", &format!("forgeries {} of 4", won[0]), "forgeries 0 of 4");
        report("two stored states", &format!("forgeries {} of 6", won[1]), "forgeries 6 of 6");
    })
}

/// A party stores all of t, so s2 alone is as good as the key.
#[test]
fn s2_gives_s1_to_a_party() {
    roomy(|| {
        let w = World::generate(Seeds::Fixed("attacks-stateless/states"));
        let mut s = polys(&read(&[&w.stored[0], &w.stored[1]]));
        let t0 = &w.parties[0].keys().t0;
        let won = s1_from_s2(&w.pk, t0, &s[5..]).is_some_and(|s1| forges(&w.pk, &s1));
        report("s2 beside the stored t", &format!("forgery {won}"), "forgery true");
        s[5][0] += 1;
        let won = s1_from_s2(&w.pk, t0, &s[5..]).is_some_and(|s1| forges(&w.pk, &s1));
        report("the same with one value of s2 changed", &format!("forgery {won}"), "forgery false");
    })
}

/// The thief of the states of parties 0 and 1 forms the signature of each message before the parties do. With the
/// state of party 0 alone it puts zeros for piece 0 and a guess for its seed.
#[test]
fn two_stored_states_give_each_signature() {
    roomy(|| {
        let mut w = World::generate(Seeds::Fixed("attacks-stateless/states"));
        let mut equal = [0; 2];
        for message in [&b"one"[..], b"two", b"three"] {
            // The signer in the clear reads piece j at place j + 1.
            let ahead = [[0, 1, 0, 0], [0; 4]].map(|from: [usize; 4]| {
                let mut keys = from.map(|i| Keys::decode(&w.stored[i]).expect("stored keys"));
                if keys[1].me == 0 {
                    (keys[1].pieces[0], keys[1].seeds[0]) = (vec![0; 2816], [9; 32]);
                }
                sign_in_clear(&keys, &formatted(b"", message).unwrap()).map(|s| s.0)
            });
            let sig = w.sign(&mut Meter::new(4), b"", message, CALM, &four_triples()).expect("a signature").0;
            (0..2).for_each(|k| equal[k] += usize::from(ahead[k].as_ref() == Some(&sig)));
        }
        report("two states", &format!("signatures ahead {} of 3", equal[0]), "signatures ahead 3 of 3");
        report("one state", &format!("signatures ahead {} of 3", equal[1]), "signatures ahead 0 of 3");
    })
}

/// A stock secret key from the pieces in these states. The encoding cuts a long sum, as from one state, to a wrong
/// short key.
fn stock_key(w: &World, states: &[&[u8]]) -> Vec<u8> {
    let (set, s) = (Set::MlDsa65, polys(&read(states)));
    let t0: Vec<u32> = Keys::decode(states[0]).unwrap().t0.iter().map(|&v| from_signed(v)).collect();
    let mut parts = SecretParts {
        rho: pk_decode(set, &w.pk, &mut [[0; 256]; MAX_K]),
        key: [7; 32],
        tr: mldsa::hash::tr(&w.pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    parts.s1[..5].copy_from_slice(&s[..5]);
    parts.s2[..6].copy_from_slice(&s[5..]);
    parts.t0[..6].copy_from_slice(&polys(&t0));
    let mut sk = vec![0; set.sk_len()];
    sk_encode(set, &parts, &mut sk);
    sk
}

/// The thief signs an approved message with a stock signer until the hash of a signature starts with a zero byte,
/// which takes 256 values in the mean.
#[test]
fn two_stored_states_give_other_valid_values() {
    roomy(|| {
        let mut w = World::generate(Seeds::Fixed("attacks-stateless/states"));
        let own = w.sign(&mut Meter::new(4), b"", b"round", CALM, &four_triples()).expect("a signature").0;
        for (name, states, tries, as_built) in [
            ("two states", 2, 4000, "other valid values 432, first byte chosen true"),
            ("one state", 1, 16, "other valid values 0, first byte chosen false"),
        ] {
            let (sk, mut seen) =
                (stock_key(&w, &[&w.stored[0][..], &w.stored[1]][..states]), vec![own.clone()]);
            let chosen = (0..tries).any(|i| {
                let mut sig = vec![0; 3309];
                let made = mldsa::sign(
                    Set::MlDsa65,
                    &sk,
                    b"",
                    b"round",
                    &harness::seed::fixed("round", i),
                    &mut sig,
                );
                let new =
                    made && harness::stock::verifies(&w.pk, b"", b"round", &sig) && !seen.contains(&sig);
                seen.extend(new.then(|| sig.clone()));
                new && mldsa::hash::tr(&sig)[0] == 0
            });
            let outcome = format!("other valid values {}, first byte chosen {chosen}", seen.len() - 1);
            report(&format!("{name} on an approved message"), &outcome, as_built);
        }
    })
}
