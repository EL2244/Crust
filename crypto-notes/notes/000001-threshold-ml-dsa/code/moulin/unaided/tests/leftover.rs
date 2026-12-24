//! A party frees no block with a run of 8 painted bytes of the stack, in one session of each kind or at the drop of
//! its results. Shares lie on the stack here, and ready batches go into a box, so that the search sees them in the
//! release profile. The paint lasts only through the first steps of a call. A party waits at each reply while its
//! reference string has forgotten the parties.
mod common;
mod painted;

use std::hint::black_box;

use common::{STANDARD, committee, consent, keygen, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::engine::Plain;
use moulin_unaided::{Batch, Crs, Join, Keygen, Prepare, Reshare, formatted};
use painted::{MOST, carry, longest, painted, seat};

const SEEDS: Seeds = Seeds::Fixed("leftover");

#[test]
fn key_generation_frees_no_old_bytes() {
    let (ids, on) = committee(2, 2, STANDARD, SEEDS, 0);
    let [crs, mut forgot] = [(); 2].map(|_| {
        let mut crs = Crs::new();
        painted(|| crs.prepare_keygen(&on).unwrap());
        crs
    });
    forgot.forget_parties();
    let ((at, task), mut shares) = (Keygen::<Plain>::coordinator(&on).unwrap(), [None, None]);
    let start = |i: usize| Keygen::<Plain>::party(&crs, &ids[i], &on, &task, [7 + i as u8; 64]);
    carry(
        at,
        &crs,
        shares.iter_mut().enumerate().map(|(i, done)| seat(&crs, Some(&forgot), || start(i), done)).collect(),
    );
    painted(|| drop(shares));
    assert_eq!(longest().max(MOST), MOST, "in the session");
    painted(|| drop(crs));
    assert_eq!(longest().max(MOST), MOST, "in the reference string");
}

#[test]
fn nor_do_a_resharing_a_batch_and_a_request() {
    let mut crs = Crs::new();
    let old = lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut crs, (2, 2), STANDARD, SEEDS, n)).unwrap();
    let (ids, new) = committee(2, 2, STANDARD, SEEDS, 1);
    let mut forgot = Crs::new();
    for crs in [&mut crs, &mut forgot] {
        crs.prepare_batch(&old.committee, &old.key, &[1, 2], 8).unwrap();
    }
    forgot.forget_parties();
    let (at, task) = Reshare::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], &new).unwrap();
    let (mut left, mut shares) = ([None, None], [None, None]);
    let give = |i: usize| {
        let (share, fresh) = (&old.shares[i], [7 + i as u8; 64]);
        Reshare::<Plain>::party(&crs, &old.identities[i], share, &new, &consent(share, &new), &task, fresh)
    };
    let take =
        |i: usize| Join::<Plain>::party(&ids[i], &old.committee, &old.key, &new, &task, [9 + i as u8; 64]);
    let olds = left.iter_mut().enumerate().map(|(i, done)| seat(&crs, Some(&forgot), || give(i), done));
    let news = shares.iter_mut().enumerate().map(|(i, done)| seat(&(), None, || take(i), done));
    carry(at, &crs, olds.chain(news).collect());
    painted(|| drop(shares));
    assert_eq!(longest().max(MOST), MOST, "a resharing");
    let ((at, task), mut ready) =
        (Batch::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], 8).unwrap(), [None, None]);
    let start =
        |i: usize| Batch::<Plain>::party(&crs, &old.identities[i], &old.shares[i], &task, [i as u8; 64]);
    let mut at = carry(
        at,
        &crs,
        ready.iter_mut().enumerate().map(|(i, done)| seat(&crs, Some(&forgot), || start(i), done)).collect(),
    );
    assert_eq!(longest().max(MOST), MOST, "a batch");
    let (mut signers, message) = (ready.map(Option::unwrap), formatted(b"", b"message").unwrap());
    assert_eq!(size_of_val(&signers[0].attempts()[0]), size_of::<usize>(), "the place of an attempt");
    let (request, bytes) = at.request(&at.left()[..6], &message).unwrap();
    let on = old.shares[0].key_file();
    let started = signers.each_mut().map(|p| painted(|| p.sign(&on, &bytes, &message)));
    let mut ended = [None, None];
    let seats =
        started.into_iter().zip(&signers).zip(&mut ended).map(|((x, p), done)| seat(p, None, || x, done));
    carry(request, &at, seats.collect());
    assert_eq!(longest().max(MOST), MOST, "a request");
    painted(|| drop(black_box(Box::new(signers))));
    assert_eq!(longest().max(MOST), MOST, "the end of the batch");
}
