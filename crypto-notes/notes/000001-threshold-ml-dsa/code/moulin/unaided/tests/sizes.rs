//! The rows on storage count the values that the code keeps, and the rows on time hold all work of a run.
mod common;
#[path = "common/held.rs"]
mod held;

use common::counts::{before_messages, late_batches, row, tables_count};
use common::pool::{ATTEMPT, BESIDE_SHARE, KEY_FILE, LOADED, batch_bytes, bits};
use common::{STANDARD, batch, batch_on, key, keygen, reshare, run, sign_key_file, string};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::field::{Fp, Fq};
use moulin_core::pack::write_values;
use moulin_mpc::channel::PAIR_KEY;
use moulin_unaided::Crs;
use moulin_unaided::engine::Plain;

#[test]
fn a_ready_batch_holds_the_counted_values() {
    let (mut meter, seeds) = (Meter::new(3), Seeds::Fixed("sizes"));
    let group = key::<Plain>(&mut meter, (2, 3), STANDARD, seeds).unwrap();
    assert_eq!(row(meter, "store").0 as usize, group.shares[0].write().len() + BESIDE_SHARE);
    let mut ready =
        batch::<Plain>(&mut Meter::new(3), &mut Crs::new(), &group, &[1, 3], 4, seeds, 0).unwrap();
    let (signer, number) = (&mut ready.signers[0], ready.coordinator.left()[0] as usize);
    assert_eq!([signer.loaded().slots.len() + signer.loaded().gram.len(), signer.key_share().len()], LOADED);
    let unboxed = signer.attempts_mut()[number].take().map(|attempt| *attempt);
    assert_eq!(held::freed(unboxed), 8 * ATTEMPT[0] + 4 * ATTEMPT[1]);
    let packed = [write_values(&[Fp::ZERO; 8]).len(), write_values(&[Fq::ZERO; 8]).len()];
    assert_eq!([bits([1, 0]), bits([0, 1])], packed);
    // Four attempts and the loading take 626,194 bytes, beside one pair key, sid and the digest.
    assert_eq!(batch_bytes(4, 2), 626_194 + PAIR_KEY + size_of_val(signer.sid()) + 64);
    assert_eq!(batch_bytes(32, 17) - batch_bytes(4, 2), 28 * bits(ATTEMPT) / 8 + 15 * PAIR_KEY);
    // One more signer adds its escrow matrix of 32 by 6 elements, in degree 1,024 and mod two primes, and a small box.
    let strings = [&[1, 3][..], &[1, 2, 3]]
        .map(|signers| held::by(|| string(&group.committee, &group.key, signers, 4)));
    assert_eq!((strings[1] - strings[0]) / 1_024, 32 * 6 * 2 * 8);
}

#[test]
fn the_records_beside_a_share_have_the_counted_lengths() {
    let (mut meter, seeds) = (Meter::new(2), Seeds::Fixed("records"));
    let group = key::<Plain>(&mut meter, (2, 2), STANDARD, seeds).unwrap();
    let mut ready = batch::<Plain>(&mut meter, &mut Crs::new(), &group, &[1, 2], 32, seeds, 0).unwrap();
    let left = ready.coordinator.left();
    let signature =
        left.iter().find_map(|&a| sign_key_file(&mut meter, &mut ready, &group, &[a]).unwrap().pop());
    let (hash, order, signature) = (group.committee.hash(), group.committee.order(), signature.unwrap());
    assert!(group.key.accepts_key_file(&hash, order, &group.key.name, &signature));
    let (hash, order, mark) =
        (hash.len(), size_of_val(&order), group.marks[0].write(&group.identities[0]).len());
    assert_eq!(KEY_FILE, hash + order + group.key.name.len() + signature.len());
    assert_eq!(BESIDE_SHARE, 64 + 2 * hash + order + mark + KEY_FILE + order + hash);
}

/// The rows on time hold the reference string, the opening of each session and the forming of replies.
#[test]
fn the_meter_holds_the_string_the_openings_and_the_replies() {
    let seeds = Seeds::Fixed("sizes");
    tables_count(|meter| run::<Plain>(meter, 2, 2, STANDARD, 1, 4, seeds));
    let (group, mut crs) = (key::<Plain>(&mut Meter::new(2), (2, 2), STANDARD, seeds).unwrap(), Crs::new());
    let opened = [
        before_messages(Phase::Keygen, |m| keygen::<Plain>(m, &mut crs, (2, 2), STANDARD, seeds, 0)),
        before_messages(Phase::Offline, |m| batch::<Plain>(m, &mut crs, &group, &[1, 2], 4, seeds, 0)),
        before_messages(Phase::Reshare, |m| reshare::<Plain>(m, &mut crs, &group, &[1, 2], (2, 2), seeds, 0)),
    ];
    assert!(opened.iter().all(|spent| spent.coordinator_cpu > 0.0));
    // Parties run on other threads. Of the bytes that this thread takes, only the driver's lists lie off the meter.
    let mut meter = Meter::new(2);
    let taken =
        held::priced(|| drop(batch_on::<Plain>(&mut meter, &crs, &group, &[1, 2], 4, seeds, 0).unwrap()));
    let apart = taken - meter.of(Phase::Offline).coordinator_cpu;
    assert!(apart < 32e3, "{apart} of {taken}");
}

/// Later batches count ahead of the message, but a batch of four for which a message of 33 signers waits. On this seed
/// a message waits for one of two later batches.
#[test]
fn a_batch_counts_as_online_only_where_a_spare_does_not_serve() {
    for (signers, signatures, late) in [(2, 12, 0), (33, 5, 1)] {
        let mut meter = Meter::new(signers);
        let outcome =
            run::<Plain>(&mut meter, signers, signers, STANDARD, signatures, 4, Seeds::Run(8)).unwrap();
        assert!(outcome.batches > 2);
        assert_eq!(late_batches(&meter, &outcome, 4), late);
    }
}
