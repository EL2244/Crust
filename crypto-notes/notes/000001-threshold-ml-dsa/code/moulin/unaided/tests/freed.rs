//! A party frees no block that holds bytes of its own alone, in any kind of session.
mod common;
mod sought;

use common::{Group, STANDARD, batch, committee, consent, keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::engine::{Engine, Lattice, Plain};
use moulin_unaided::{Batch, Crs, Join, Keygen, Prepare, Prepared, Reshare, formatted};
use sought::{Run, carry, each_stop, own, seat};

const SEEDS: Seeds = Seeds::Fixed("freed");
const ALL: [u8; 3] = [1, 2, 3];

fn key(crs: &mut Crs) -> Group {
    lucky(|n| keygen::<Plain>(&mut Meter::new(3), crs, (2, 3), STANDARD, SEEDS, n)).unwrap()
}

#[test]
fn the_search_sees_a_plain_copy_of_a_share() {
    let key = key(&mut Crs::new());
    let copies = |run: Run| {
        for (place, share) in key.shares.iter().enumerate() {
            let secrets = (share.mod_p().to_vec(), share.mod_q().to_vec(), share.pair_keys().to_vec());
            let copies = (secrets, share.group_key().write());
            run.at(Some(place), || drop(copies));
        }
    };
    assert_eq!(own(1, copies), [3 * 32, 4 * 1_280, 8 * 5_895]);
}

fn generation<E: Engine>(watched: usize, step: usize) {
    let ((ids, on), mut crs) = (committee(2, 3, STANDARD, SEEDS, 0), Crs::new());
    crs.prepare_keygen(&on).unwrap();
    each_stop(watched, step, |run, rounds| {
        let (at, task) = Keygen::<E>::coordinator(&on).unwrap();
        let start = |i: usize| Keygen::<E>::party(&crs, &ids[i], &on, &task, [7 + i as u8; 64]);
        let seats = (0..3).map(|i| seat(&crs, run.at(Some(i), || start(i))));
        carry(run, at, &crs, seats.collect(), rounds)
    });
}

fn resharing<E: Engine>(watched: usize, step: usize) {
    let mut crs = Crs::new();
    let (old, (ids, new)) = (key(&mut crs), committee(2, 3, STANDARD, SEEDS, 1));
    crs.prepare_reshare(&old.committee, &old.key, &ALL).unwrap();
    each_stop(watched, step, |run, rounds| {
        let (at, task) = Reshare::<E>::coordinator(&old.committee, &old.key, &ALL, &new).unwrap();
        let give = |i: usize| {
            let (id, share, fresh) = (&old.identities[i], &old.shares[i], [7 + i as u8; 64]);
            Reshare::<E>::party(&crs, id, share, &new, &consent(share, &new), &task, fresh)
        };
        let take =
            |i: usize| Join::<E>::party(&ids[i], &old.committee, &old.key, &new, &task, [17 + i as u8; 64]);
        let olds = (0..3).map(|i| seat(&crs, run.at(Some(i), || give(i))));
        let news = (0..3).map(|i| seat(&(), run.at(Some(3 + i), || take(i))));
        carry(run, at, &crs, olds.chain(news).collect(), rounds)
    });
}

fn preparation<E: Engine>(step: usize) {
    let mut crs = Crs::new();
    let key = key(&mut crs);
    crs.prepare_batch(&key.committee, &key.key, &ALL, 4).unwrap();
    each_stop(1, step, |run, rounds| {
        let (at, task) = Batch::<E>::coordinator(&key.committee, &key.key, &ALL, 4).unwrap();
        let start =
            |i: usize| Batch::<E>::party(&crs, &key.identities[i], &key.shares[i], &task, [7 + i as u8; 64]);
        let seats = (0..3).map(|i| seat(&crs, run.at(Some(i), || start(i))));
        carry(run, at, &crs, seats.collect(), rounds)
    });
}

/// The plain engine sends its shares, so only the lattice engine shows a copy of them.
const WHOLE: usize = 99;

#[test]
fn key_generation_frees_no_secret() {
    generation::<Plain>(1, 3);
}

#[test]
fn nor_on_the_lattice_engine() {
    generation::<Lattice>(0, WHOLE);
}

#[test]
fn nor_does_a_resharing_at_an_old_party() {
    resharing::<Plain>(1, 3);
    resharing::<Lattice>(1, WHOLE);
}

#[test]
fn nor_at_a_new_party() {
    resharing::<Plain>(4, 3);
}

#[test]
fn nor_does_a_batch_that_stops() {
    preparation::<Plain>(3);
}

#[test]
fn nor_a_whole_batch() {
    preparation::<Lattice>(WHOLE);
}

#[test]
fn nor_does_a_request() {
    let (mut crs, text) = (Crs::new(), formatted(b"", b"message").unwrap());
    let key = key(&mut crs);
    each_stop(1, 2, |run, rounds| {
        let mut ready = batch::<Plain>(&mut Meter::new(3), &mut crs, &key, &ALL, 4, SEEDS, 0).unwrap();
        let (at, request) = ready.coordinator.request(&ready.coordinator.left(), &text).unwrap();
        let sign =
            |(i, p): (usize, &mut Prepared)| run.at(Some(i), || p.sign(&ready.sharing, &request, &text));
        let started = Vec::from_iter(ready.signers.iter_mut().enumerate().map(sign));
        let seats = started.into_iter().zip(&ready.signers).map(|(started, p)| seat(p, started));
        let ended = carry(run, at, &ready.coordinator, seats.collect(), rounds);
        ready.signers.into_iter().enumerate().for_each(|(i, p)| run.at(Some(i), || drop(p)));
        ended
    });
}
