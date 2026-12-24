//! The fields of a session that can be empty lie in the block of its state, and at a party this block holds zeros alone
//! when it is freed: after any round, at an abort and at the end. An attempt has a place of one word.
mod blocks;
mod common;

use blocks::{carry, each_stop, freed, gone, seat};
use common::{STANDARD, batch, committee, consent, keygen, lucky, sign};
use harness::Meter;
use harness::seed::Seeds;
use moulin_mpc::channel::Landed;
use moulin_unaided::engine::Plain;
use moulin_unaided::{Batch, Crs, Join, Keygen, Party, Prepare, Reshare, Signing, formatted};

const SEEDS: Seeds = Seeds::Fixed("leftover");
const WORD: usize = size_of::<usize>();

#[test]
fn the_watch_sees_a_plain_box() {
    let plain = || drop(std::hint::black_box(Box::new(None::<[u64; 99]>)));
    assert_eq!(gone::<Option<[u64; 99]>, (), _>(plain).1, [0, 1]);
}

#[test]
fn a_party_is_one_word() {
    let sizes =
        [size_of::<Party<Keygen<Plain>>>(), size_of::<Party<Batch<Plain>>>(), size_of::<Party<Signing>>()];
    assert_eq!(sizes, [WORD; 3]);
    assert_eq!([size_of::<Party<Reshare<Plain>>>(), size_of::<Party<Join<Plain>>>()], [WORD; 2]);
}

#[test]
fn key_generation_overwrites_its_state() {
    let ((ids, on), mut crs) = (committee(2, 2, STANDARD, SEEDS, 0), Crs::new());
    crs.prepare_keygen(&on).unwrap();
    let rounds = each_stop::<Keygen<Plain>, ()>(2, |rounds| {
        let (at, task) = Keygen::<Plain>::coordinator(&on).unwrap();
        let start = |i: usize| Keygen::<Plain>::party(&crs, &ids[i], &on, &task, [7 + i as u8; 64]);
        carry(at, &crs, Vec::from_iter((0..2).map(|i| seat(&crs, start(i)))), rounds)
    });
    assert!(rounds > 10);
}

#[test]
fn so_do_a_resharing_a_batch_and_a_request() {
    let (mut meter, mut crs) = (Meter::new(2), Crs::new());
    let old = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 2), STANDARD, SEEDS, n)).unwrap();
    let (ids, new) = committee(2, 2, STANDARD, SEEDS, 1);
    crs.prepare_batch(&old.committee, &old.key, &[1, 2], 8).unwrap();
    let moved = each_stop::<Reshare<Plain>, Join<Plain>>(4, |rounds| {
        let (at, task) = Reshare::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], &new).unwrap();
        let give = |i: usize| {
            let (share, fresh) = (&old.shares[i], [7 + i as u8; 64]);
            Reshare::<Plain>::party(
                &crs,
                &old.identities[i],
                share,
                &new,
                &consent(share, &new),
                &task,
                fresh,
            )
        };
        let take = |i: usize| {
            Join::<Plain>::party(&ids[i], &old.committee, &old.key, &new, &task, [9 + i as u8; 64])
        };
        let seats = (0..2).map(|i| seat(&crs, give(i))).chain((0..2).map(|i| seat(&(), take(i))));
        carry(at, &crs, seats.collect(), rounds)
    });
    let prepared = each_stop::<Batch<Plain>, ()>(2, |rounds| {
        let (at, task) = Batch::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], 4).unwrap();
        let start =
            |i: usize| Batch::<Plain>::party(&crs, &old.identities[i], &old.shares[i], &task, [i as u8; 64]);
        carry(at, &crs, Vec::from_iter((0..2).map(|i| seat(&crs, start(i)))), rounds)
    });
    let mut ready = batch::<Plain>(&mut meter, &mut crs, &old, &[1, 2], 8, SEEDS, 0).unwrap();
    let (text, left) = (formatted(b"", b"message").unwrap(), ready.coordinator.left());
    let signed = each_stop::<Signing, ()>(2, |rounds| {
        let (at, request) = ready.coordinator.request(&left[rounds..=rounds], &text).unwrap();
        let started =
            Vec::from_iter(ready.signers.iter_mut().map(|p| p.sign(&ready.sharing, &request, &text)));
        let seats = started.into_iter().zip(&ready.signers).map(|(started, p)| seat(p, started));
        carry(at, &ready.coordinator, seats.collect(), rounds)
    });
    assert!(moved > 10 && prepared > 10 && signed == 4, "{moved} {prepared} {signed}");
}

/// The boxes in which the engine's check and the MAC check keep replies are such blocks too, which rounds alone form.
#[test]
fn kept_replies_are_overwritten() {
    let mut crs = Crs::new();
    let key = lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut crs, (2, 2), STANDARD, SEEDS, n)).unwrap();
    crs.prepare_batch(&key.committee, &key.key, &[1, 2], 4).unwrap();
    let session = |rounds: usize| {
        let (at, task) = Batch::<Plain>::coordinator(&key.committee, &key.key, &[1, 2], 4).unwrap();
        let start =
            |i: usize| Batch::<Plain>::party(&crs, &key.identities[i], &key.shares[i], &task, [i as u8; 64]);
        carry(at, &crs, Vec::from_iter((0..2).map(|i| seat(&crs, start(i)))), rounds)
    };
    for rounds in 0.. {
        let (ended, [wiped, plain]) = gone::<Landed, (), _>(|| session(rounds));
        assert_eq!(plain, 0, "after {rounds} rounds");
        if ended {
            return assert_eq!(wiped, 5);
        }
    }
}

/// A batch whose attempts are all spent keeps one word for each.
#[test]
fn the_place_of_a_spent_attempt_is_one_word() {
    let (mut meter, mut crs) = (Meter::new(2), Crs::new());
    let key = lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 2), STANDARD, SEEDS, n)).unwrap();
    let [four, eight] = [4, 8].map(|size| {
        let mut ready = batch::<Plain>(&mut meter, &mut crs, &key, &[1, 2], size, SEEDS, 0).unwrap();
        let left = ready.coordinator.left();
        sign(&mut meter, &mut ready, &left, b"message").unwrap();
        freed(ready.signers.remove(0))
    });
    assert_eq!(eight - four, 4 * WORD);
}
