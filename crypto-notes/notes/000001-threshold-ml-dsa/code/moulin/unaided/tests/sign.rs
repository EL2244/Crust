//! Honest parties make keys, move them and sign, and stock verifiers accept.
mod common;

use common::lies::watch;
use common::view::{holds_the_key, secret, seen};
use common::{LOPSIDED, STANDARD, batch, counts, keygen, lucky, reshare, run, spend};
use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_core::params::{FIPS_SMALL, FIPS_SMALL_NARROW, WIDE_LARGE, WIDE_SMALL};
use moulin_unaided::Crs;
use moulin_unaided::engine::{Engine, Lattice, Plain};

#[test]
fn committees_of_several_sizes_and_each_key_set_sign_on_the_plain_engine() {
    for (t, n, sets) in [(2, 2, 4), (2, 3, 1), (3, 5, 4), (7, 10, 1)] {
        for set in 0..sets {
            let outcome = run::<Plain>(&mut Meter::new(n), t, n, set, 2, 4, Seeds::Fixed("sizes")).unwrap();
            assert!(outcome.signatures.len() >= 2);
            stock::assert_refused(&outcome.public_key, b"", b"another message", &outcome.signatures[0]);
        }
    }
}

#[test]
fn three_of_five_sign_on_the_lattice_engine() {
    let outcome =
        run::<Lattice>(&mut Meter::new(5), 3, 5, STANDARD, 1, 4, Seeds::Fixed("three of five")).unwrap();
    assert!(!outcome.signatures.is_empty());
}

#[test]
fn rows_count_keys_and_prepared_attempts() {
    counts::hold(32, [0, 1], |meter, seeds| run::<Plain>(meter, 2, 2, LOPSIDED, 1, 32, seeds).unwrap());
}

/// The key moves from 2 of 3 to 3 of 4, and the new committee signs under the old public key.
fn moved<E: Engine + Send>(set: u8) {
    let (mut meter, mut crs, seeds) = (Meter::new(7), Crs::new(), Seeds::Fixed("moved"));
    let old = lucky(|number| keygen::<E>(&mut meter, &mut crs, (2, 3), set, seeds, number)).unwrap();
    let new =
        lucky(|number| reshare::<E>(&mut meter, &mut crs, &old, &[1, 3], (3, 4), seeds, number)).unwrap();
    assert_eq!(old.key.public_key(), new.key.public_key());
    assert!(
        holds_the_key(&old, &[2, 3], 15)
            && holds_the_key(&new, &[1, 2, 4], 15)
            && holds_the_key(&new, &[2, 3, 4], 15)
    );
    assert!(!holds_the_key(&new, &[1, 2], 15), "two shares of the new committee give no key");
    assert!(new.shares.iter().all(|share| share.group_key().write() == new.key.write()));
    assert!(!spend::<E>(&mut meter, &mut crs, &new, 1, 4, seeds).unwrap().signatures.is_empty());
}

#[test]
fn a_resharing_keeps_the_key_on_the_plain_engine() {
    moved::<Plain>(STANDARD);
    moved::<Plain>(LOPSIDED);
}

#[test]
fn a_resharing_keeps_the_key_on_the_lattice_engine() {
    moved::<Lattice>(STANDARD);
}

/// At each attempt of a whole run the opened statistic is what the nonce, the key and the noise give, and the response
/// comes just if the test passes. So an error of 1 in a scale, a Gram value or a product shows.
#[test]
fn the_opened_statistic_is_exact() {
    let sets = [FIPS_SMALL, WIDE_SMALL, WIDE_LARGE, FIPS_SMALL_NARROW];
    for (set, params, other) in
        [(0, sets[0], sets[1]), (1, sets[1], sets[0]), (2, sets[2], sets[0]), (3, sets[3], sets[1])]
    {
        let (mut meter, mut crs, seeds) = (Meter::new(3), Crs::new(), Seeds::Fixed("exact"));
        let group =
            lucky(|number| keygen::<Plain>(&mut meter, &mut crs, (2, 3), set, seeds, number)).unwrap();
        let ready = batch::<Plain>(&mut meter, &mut crs, &group, &[1, 3], 8, seeds, 0).unwrap();
        let (log, s) = (watch(&mut meter, |_, _| {}), secret(&group, &[1, 2]));
        let all: Vec<_> = seen(&mut meter, &log, &group, &params, ready).into_iter().flatten().collect();
        assert!(all.len() >= 7 && all.iter().all(|seen| seen.exact(&params, &s)));
        // The control: another set's scales give another value.
        assert!(!all.iter().any(|seen| seen.exact(&other, &s)));
    }
}
