//! Dealings of a stock key (section 4.3 of the specification, and proofs/stateless-four.md, sections 2 and 8).
mod signing;
use attacks_stateless::algebra::{forges, minus, polys, solve, sum};
use attacks_stateless::cheater::public;
use attacks_stateless::{report, roomy};
use mldsa::Poly;
use mldsa::ring::{add, intt, ntt};
use nunatak_stateless::keys::{Dealt, Keys, givers, import, no_key_tags};
use nunatak_stateless::link::formatted;
use nunatak_stateless::oracle::prf;
use nunatak_stateless::party::Party;
use signing::common::{coordinator, four_triples};
use signing::{Game, J, drive, from_seeds, parties, silent, stock};

const MESSAGE: &[u8] = b"message";

/// The signature that the parties of a dealing give.
fn signed(dealt: &Dealt) -> Vec<u8> {
    let (mut parties, m) = (parties(dealt), formatted(b"", MESSAGE).unwrap());
    let (pk, kd) = (parties[0].keys().pk.clone(), parties[0].keys().kd);
    let mut c = coordinator(&pk, kd, &m, 1, 1, 0, 2, four_triples()).unwrap();
    let sig = drive(&mut parties, &mut c, &m, |_, _, answer| answer).expect("a signature");
    assert!(harness::stock::verifies(&pk, b"", MESSAGE, &sig));
    sig
}

/// Whether two stored states give a forgery to a thief who adds up their pieces.
fn two_states(one: &[u8], two: &[u8]) -> bool {
    let keys = [Keys::decode(one).unwrap(), Keys::decode(two).unwrap()];
    let piece = |j: usize| &keys[usize::from(keys[0].me == j)].pieces[j][..];
    forges(&keys[0].pk, &polys(&sum(&[piece(0), piece(1), piece(2), piece(3)]))[..5])
}

#[test]
fn a_second_dealing_signs_again() {
    roomy(|| {
        let sk = stock(0).1;
        let old = import(&sk, &[1; 32]).unwrap();
        for (name, seed, as_built) in [
            (
                "another seed",
                2,
                "valid signatures 2, an old state and a new one forge false, two old ones true",
            ),
            (
                "the same seed",
                1,
                "valid signatures 1, an old state and a new one forge true, two old ones true",
            ),
        ] {
            let new = import(&sk, &[seed; 32]).unwrap();
            let count = 1 + usize::from(signed(&old) != signed(&new));
            let (mixed, both) = (two_states(&old[0], &new[1]), two_states(&old[0], &old[1]));
            let outcome = format!(
                "valid signatures {count}, an old state and a new one forge {mixed}, two old ones {both}"
            );
            report(&format!("a second dealing on {name}"), &outcome, as_built);
        }
    })
}

/// The thief of a dealer's seed holds the public key, kd and one signature, and draws the four seeds as step 5 of
/// Algorithm 2 does.
#[test]
fn a_kept_seed_and_one_signature_give_the_key() {
    roomy(|| {
        let (pk, sk) = stock(0);
        let dealt = import(&sk, &[1; 32]).unwrap();
        let (sig, kd) = (signed(&dealt), Keys::decode(&dealt[0]).unwrap().kd);
        for (name, seed, as_built) in
            [("the dealer's seed", 1, "forgery true"), ("the seed of another dealing", 2, "forgery false")]
        {
            let mut stream = prf(&[seed; 32], b"dealing", &mldsa::hash::tr(&pk));
            nunatak::draw::uniform(&mut stream, &mut [0; 3 * 2816]);
            let mut seeds = [[0; 32]; 4];
            stream.squeeze(seeds.as_flattened_mut());
            let won = from_seeds(&pk, &kd, &seeds, &formatted(b"", MESSAGE).unwrap(), &sig);
            report(&format!("{name} and one signature"), &format!("forgery {won}"), as_built);
        }
    })
}

/// One party of two dealings takes the difference d of its two copies of its last piece for s - s', and solves
/// (A - A') s1 = t - t' - A' d1 - d2. It gives the number of keys under which it forges. Party 3 lacks piece 3, the one
/// that depends on the key.
fn both_keys(one: &Keys, two: &Keys) -> usize {
    let last = if one.me == 3 { 2 } else { 3 };
    let d: Vec<Poly> =
        polys(&one.pieces[last]).iter().zip(polys(&two.pieces[last])).map(|(a, b)| minus(a, &b)).collect();
    let mut shift = [[0; 256]; 6];
    two.public.a.times(&d[..5], &mut shift);
    let ((t, a), (u, b)) = (public(one), public(two));
    let mut s1 = vec![[0; 256]; 5];
    let mut right: Vec<Poly> = (0..6).map(|i| minus(&minus(&[0; 256], &shift[i]), &d[5 + i])).collect();
    right.iter_mut().for_each(ntt);
    for slot in 0..256 {
        let left = |i: usize| (0..5).map(move |j| minus(&a[j][i], &b[j][i])[slot]);
        let row = |i: usize| left(i).chain([add(minus(&t[i], &u[i])[slot], right[i][slot])]).collect();
        let Some(x) = solve((0..6).map(row).collect(), 5) else { return 0 };
        (0..5).for_each(|j| s1[j][slot] = x[j]);
    }
    s1.iter_mut().for_each(intt);
    let other: Vec<Poly> = (0..5).map(|j| minus(&s1[j], &d[j])).collect();
    usize::from(forges(&one.pk, &s1)) + usize::from(forges(&two.pk, &other))
}

#[test]
fn one_seed_for_two_keys() {
    roomy(|| {
        let [one, two] = [0, 1].map(|i| import(&stock(i).1, &[1; 32]).unwrap());
        let won =
            [0, 1, 2, 3].map(|p| both_keys(&Keys::decode(&one[p]).unwrap(), &Keys::decode(&two[p]).unwrap()));
        let outcome = format!("keys forged by parties 0 to 3: {won:?}");
        report("one seed for two keys", &outcome, "keys forged by parties 0 to 3: [0, 0, 0, 0]");
    })
}

/// The cheater makes stored keys for party 2 from its own, under the true kd, and party 2 takes them first.
#[test]
fn false_keys_that_come_first() {
    roomy(|| {
        let mut game = Game::new();
        let mut keys = Keys::decode(&game.w.stored[J]).unwrap();
        keys.me = 2;
        keys.seeds.swap(J, 2);
        keys.pieces.swap(J, 2);
        keys.pair.swap(J, 2);
        keys.key_tags = no_key_tags();
        for (w, g) in [0, 1, 3].into_iter().flat_map(|w| givers(2, w).map(|g| (w, g))) {
            keys.key_tags[w][g] = vec![[0; 9]; 2816];
        }
        let loaded = Party::decode(&keys.encode());
        report(
            "false keys under the true kd",
            &format!("load passes {}", loaded.is_ok()),
            "load passes true",
        );
        let with_two = vec![[0, J, 2], [2, 3, 0], [J, 2, 3]];
        for (name, taken, quiet, order, as_built) in [
            ("true keys, the cheater withholds", false, J, four_triples(), "signed true, failed triples 2"),
            ("false keys, the cheater withholds", true, J, four_triples(), "signed false, failed triples 12"),
            ("false keys, the cheater serves", true, 4, four_triples(), "signed true, failed triples 1"),
            ("the same, on triples with party 2", true, 4, with_two, "signed false, failed triples 9"),
        ] {
            game.w.parties[2] = if taken { Party::decode(&keys.encode()).unwrap() } else { game.party(2) };
            let c = coordinator(&game.w.pk, game.w.kd, &game.m, 1, 1, 0, 2, order);
            let mut c = c.unwrap().with_passes(3);
            let sig = drive(&mut game.w.parties, &mut c, &game.m, silent(quiet));
            let outcome = format!("signed {}, failed triples {}", sig.is_some(), c.counts().failed_triples);
            report(name, &outcome, as_built);
        }
    })
}
