//! A new committee signs its key file, and parties sign no other report.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::{Meter, Vectors};
use moulin_majority::Abort;
use moulin_majority::committee::Task;
use moulin_majority::key_file::{message, read, report, sign, spend, write};

#[test]
fn a_new_committee_signs_its_key_file() {
    let ((mut world, old), meter) = (keyed("key file", 3, 3), &mut Meter::new(6));
    let next = world.committee(3, 3, 3);
    let new = world.reshare(meter, &old, 0, &[1, 2, 3], &next, 3).ok().unwrap();
    let task = Task::batch(&new, &[1, 2, 3], 8, 0, 0).unwrap();
    let mut batch = world.prepare(meter, &new, 3, task.clone()).ok().unwrap();
    let signatures = world.sign_key_file(meter, &mut batch, 3, &task, (&new, &old.name)).ok().unwrap();
    let file = write(&new, &old.name, &signatures[0]);
    let (named, before) = read(&file).unwrap();
    assert!(named.name == new.name && named.key.bytes() == old.key.bytes() && before == old.name);
    assert!(named.committee.bytes() == next.bytes());
    assert!(!world.retire(3..6, &file) && !world.retire(0..3, &file[1..]) && world.retire(0..3, &file));
    assert!(world.nodes[..3].iter().all(|node| node.share.is_none()) && world.nodes[3].share.is_some());
    for at in (0..file.len()).step_by(211) {
        let mut changed = file.clone();
        changed[at] ^= 1;
        assert!(read(&changed).is_none(), "byte {at}");
    }
    assert!(
        read(&write(&new, &[], &signatures[0])).is_none()
            && read(&write(&old, &old.name, &signatures[0])).is_none()
    );
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/key-file.txt");
    let mut vectors = Vectors::open(
        path,
        "A key at 3 of 3 moves to another committee of 3 of 3, which signs its key file.",
    );
    vectors.digest("report", &report(&new, &old.name));
    vectors.bytes("message", &message(&report(&new, &old.name)));
    vectors.digest("key file", &file);
    vectors.finish();
}

#[test]
fn a_party_signs_its_own_report_alone() {
    let ((mut world, on), (others, other)) = (keyed("key file", 3, 3), keyed("another key", 3, 3));
    let desk = world.prepare(&mut Meter::new(6), &on, 0, plain(&on, &[1, 2, 3])).ok().unwrap();
    let node = &mut world.nodes[0];
    let (batch, share) = (node.batch.as_mut().unwrap(), node.share.as_ref().unwrap());
    let ask = |numbers: &[u8], report: Vec<u8>| desk.request(numbers, &message(&report), &[]);
    let mut renamed = on.clone();
    renamed.name[0] ^= 1;
    for false_report in [report(&renamed, &[]), report(&other, &[]), report(&on, &[7; 64])] {
        assert_eq!(sign(batch, share, &[], &ask(&[0], false_report)).err(), Some(Abort::Task));
    }
    for numbers in [&[][..], &[1, 1], &[2, 1], &[4]] {
        assert_eq!(sign(batch, share, &[], &ask(numbers, report(&on, &[]))).err(), Some(Abort::Task));
    }
    let foreign = others.nodes[0].share.as_ref().unwrap();
    assert_eq!(
        sign(batch, foreign, &[], &ask(&[0], report(&other, &[]))).err(),
        Some(Abort::Task),
        "another share"
    );
    assert_eq!(batch.left(), [0, 1, 2, 3]);
    assert!(sign(batch, share, &[], &ask(&[0, 2], report(&on, &[]))).is_ok());
    assert_eq!(batch.left(), [1, 3]);
    assert_eq!(
        sign(batch, share, &[], &ask(&[2], report(&on, &[]))).err(),
        Some(Abort::Task),
        "a spent attempt"
    );
    // A batch of a crate above may have places that no byte names. It signs no key file, and its twin has 256 places.
    batch.attempts.resize_with(257, || None);
    assert_eq!(sign(batch, share, &[], &ask(&[3], report(&on, &[]))).err(), Some(Abort::Task), "257 places");
    batch.attempts.truncate(256);
    assert!(sign(batch, share, &[], &ask(&[3], report(&on, &[]))).is_ok());
}

#[test]
fn each_attempt_of_a_list_must_rise_and_be_left() {
    let (mut world, on) = keyed("key file", 3, 3);
    world.prepare(&mut Meter::new(6), &on, 0, plain(&on, &[1, 2, 3])).ok().unwrap();
    let batch = world.nodes[0].batch.as_mut().unwrap();
    assert!(spend(batch, &[1], b"m", &[]).is_ok());
    // A repeat, a fall, a spent attempt or a place outside the batch stands before a last number with no fault.
    for numbers in [&[0, 0, 3][..], &[2, 0, 3], &[1, 3], &[0, 1, 2], &[4, 0, 2]] {
        assert_eq!(spend(batch, numbers, b"m", &[]).err(), Some(Abort::Task), "{numbers:?}");
        assert_eq!(batch.left(), [0, 2, 3], "{numbers:?}");
    }
    assert!(spend(batch, &[0, 2, 3], b"m", &[]).is_ok() && batch.left().is_empty());
}

#[test]
fn a_batch_of_a_larger_old_committee_is_refused() {
    // A key at 3 of 4 with a ready batch on 1, 2 and 4 moves to 3 of 3. One host plays old party 1 and new party 1.
    let ((mut world, old), meter) = (keyed("key file", 3, 4), &mut Meter::new(8));
    let desk = world.prepare(meter, &old, 0, plain(&old, &[1, 2, 4])).ok().unwrap();
    let next = world.committee(3, 4, 3);
    let new = world.reshare(meter, &old, 0, &[1, 2, 3], &next, 4).ok().unwrap();
    let request = desk.request(&[0], &message(&report(&new, &old.name)), &[]);
    let (olds, news) = world.nodes.split_at_mut(4);
    let (batch, share) = (olds[0].batch.as_mut().unwrap(), news[0].share.as_ref().unwrap());
    assert_eq!(sign(batch, share, &old.name, &request).err(), Some(Abort::Task));
}

#[test]
fn a_false_old_name_retires_nobody() {
    let ((mut world, on), meter) = (keyed("key file", 3, 3), &mut Meter::new(6));
    let task = Task::batch(&on, &[1, 2, 3], 8, 0, 0).unwrap();
    let mut batch = world.prepare(meter, &on, 0, task.clone()).ok().unwrap();
    let signatures = world.sign_key_file(meter, &mut batch, 0, &task, (&on, &on.name)).ok().unwrap();
    let file = write(&on, &on.name, &signatures[0]);
    assert!(read(&file).is_some() && !world.retire(0..3, &file));
}

#[test]
fn a_failed_target_retires_too() {
    let mut world = run::World::unsealed(9, harness::seed::Seeds::Fixed("key file"));
    let [first, failed, last] = [0, 3, 6].map(|at| world.committee(3, at, 3));
    let (on, mut stopped) = (world.keygen(&mut Meter::new(9), &first, 0).ok().unwrap(), Meter::new(9));
    stopped.tamper(|hop, message| (hop.step < 4).then_some(message));
    assert!(world.reshare(&mut stopped, &on, 0, &[1, 2, 3], &failed, 3).is_err());
    let meter = &mut Meter::new(9);
    let new = world.reshare(meter, &on, 0, &[1, 2, 3], &last, 6).ok().unwrap();
    let task = Task::batch(&new, &[1, 2, 3], 8, 0, 0).unwrap();
    let mut batch = world.prepare(meter, &new, 6, task.clone()).ok().unwrap();
    let signatures = world.sign_key_file(meter, &mut batch, 6, &task, (&new, &on.name)).ok().unwrap();
    assert!(world.retire(3..6, &write(&new, &on.name, &signatures[0])));
    assert!(world.nodes[3..6].iter().all(|node| node.reshare.is_none() && node.kem == [0; 64]));
}
