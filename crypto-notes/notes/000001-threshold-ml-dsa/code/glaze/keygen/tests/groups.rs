//! Keys of version 3, on small groups: signatures, refusals beside twins that pass, altered messages and vectors.
#[allow(dead_code)]
mod common;
#[path = "common/groups.rs"]
mod run;

use glaze_groups::store::{Record, Store};
use glaze_joined::form::Form;
use glaze_keygen::run::groups::{self, KeyGen, Relay};
use glaze_keygen::{Abort, Alone, store};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::vectors::Vectors;
use run::steps::{SMALL, class};

#[global_allocator]
static WATCH: Watch = Watch;

const SEEDS: Seeds = Seeds::Fixed("groups");
const SET: [usize; 7] = [1, 2, 4, 5, 7, 8, 9];

#[test]
fn sets_sign_under_generated_keys() {
    for (row, sets) in [(SMALL, &[][..]), (140, &[]), (SMALL, &[0b1111111, 0b1110110110])] {
        let made = run::passing(&mut Meter::new(10), &class(&[row], sets), SEEDS, &common::Threads(2));
        for set in [[0, 1, 2, 3, 4, 5, 6], SET] {
            run::sign(&made.stores, row, &set, 12, SEEDS).expect("signed");
        }
    }
}

#[test]
fn keys_of_the_tossed_form_sign_in_that_form() {
    let tossed = run::steps::class_in(Form::TOSSED, &[SMALL], &[0b1110110110]);
    let made = run::passing(&mut Meter::new(10), &tossed, SEEDS, &Alone);
    assert!(made.record.class().list().form() == Form::TOSSED);
    run::sign(&made.stores, SMALL, &SET, 12, SEEDS).expect("signed");
    // The plain description of the same list and keys has another cd, and verifies no record of this key.
    let plain = run::enrolled(&class(&[SMALL], &[0b1110110110]), SEEDS).1;
    let verify =
        |d: &[u8]| groups::verify(d, &store::kid(&made.strings[0]), &made.strings[0], &made.strings[1]);
    assert!(plain[12..76] != made.description[12..76] && plain[76..] == made.description[76..]);
    assert!(verify(&made.description).is_ok() && verify(&plain).is_err());
}

/// The calls for a deal read no store of a run, under either name of its record.
#[test]
fn a_store_of_a_run_loads_with_its_certificate_alone() {
    let made = run::passing(&mut Meter::new(10), &class(&[SMALL], &[127]), SEEDS, &Alone);
    let (bytes, did) = (made.record.bytes(), made.strings[0][..64].try_into().unwrap());
    let (inner, mut name) = (made.stores[1].write(), [0; 64]);
    glaze::draw::Draw::new("glaze-groups/id", &[bytes]).fill(&mut name);
    assert!(Store::read(&made.record, 1, &inner).is_ok());
    assert!(Record::read(bytes, &did, &made.record.kid()).is_none());
    let (dealt, mut renamed) = (Record::read(bytes, &did, &name).unwrap(), inner.to_vec());
    assert!(Store::read(&dealt, 1, &inner).is_err());
    let at = renamed.len() - 16;
    renamed[at..at + 14].copy_from_slice(&name[..14]);
    assert!(Store::read(&dealt, 1, &renamed).is_err());
}

#[test]
fn a_description_has_one_form() {
    let (own, good) = run::enrolled(&class(&[SMALL], &[]), SEEDS);
    let start = |d: &[u8], i: usize| KeyGen::start(&own[i], i, d, 1, &[1; 64]).err();
    let changed = |at: usize, to: u8| {
        let mut d = good.clone();
        d[at] = to;
        (start(&d, 2), Relay::new(&d).err())
    };
    assert_eq!(changed(0, 3), (None, None));
    // The version, the level, a row of another kind or class, and cd.
    for (at, to) in [(0, 2), (1, 228), (3, 223), (3, 140), (8, !good[8]), (71, !good[71])] {
        assert_eq!(changed(at, to), (Some(Abort::Refused), Some(Abort::Refused)), "byte {at}");
    }
    for (at, to) in [(2, 2), (4, 1), (7, 255)] {
        assert!(changed(at, to).0.is_some());
    }
    for len in [0, 71, 72, good.len() - 1, good.len() + 1] {
        let mut d = good.clone();
        d.resize(len, 0);
        assert_eq!(start(&d, 2), Some(Abort::Malformed));
    }
    // A repeated identity key or encapsulation key, a key that fails its check, and another key at the own place.
    for (from, len) in [(72, 2592), (72 + 2592, 1568)] {
        let mut d = good.clone();
        d.copy_within(from..from + len, from + 9 * 4160);
        assert_eq!(start(&d, 2), Some(Abort::Refused));
    }
    let mut d = good.clone();
    d[72 + 2592..72 + 2594].fill(0xff);
    assert_eq!((start(&d, 2), Relay::new(&d).err()), (Some(Abort::Refused), Some(Abort::Refused)));
    assert_eq!(changed(72 + 2 * 4160, !good[72 + 2 * 4160]), (Some(Abort::Refused), None));
    let begin = |i, count, fresh| KeyGen::start(&own[2], i, &good, count, &fresh).err();
    for (i, count, fresh) in [(3, 1, [1; 64]), (10, 1, [1; 64]), (2, 0, [1; 64]), (2, (1 << 20) + 1, [1; 64])]
    {
        assert_eq!(begin(i, count, fresh), Some(Abort::Refused));
    }
    assert_eq!((begin(2, 1, [0; 64]), begin(2, 1, own[2])), (Some(Abort::Refused), Some(Abort::Refused)));
    // No version reads the description or the row of another.
    let mut keys: Vec<_> = own.iter().map(store::enrol).collect();
    let list = glaze_joined::keys::List::new(&[SMALL], &[]).unwrap();
    assert_eq!(store::describe_joined(&list, &keys).err(), Some(Abort::Refused));
    assert_eq!(glaze_keygen::run::Relay::new(&good).err(), Some(Abort::Refused));
    assert_eq!(Relay::new(&common::enrolled_joined(&[211], &[], SEEDS).1).err(), Some(Abort::Refused));
    assert_eq!(
        groups::describe(&glaze_joined::keys::List::new(&[223], &[]).unwrap(), &keys).err(),
        Some(Abort::Refused)
    );
    let last = keys[0].pop().unwrap();
    keys[1].insert(0, last);
    assert_eq!(groups::describe(&list, &keys).err(), Some(Abort::Malformed));
}

#[test]
fn records_certificates_and_strings_are_tested() {
    let made = run::passing(&mut Meter::new(10), &class(&[SMALL], &[]), SEEDS, &Alone);
    let ([record, certificate], d) = (&made.strings, &made.description);
    let verify = |r: &[u8], c: &[u8]| groups::verify(d, &store::kid(r), r, c).err();
    let flipped = |x: &[u8], at: usize| {
        let mut y = x.to_vec();
        y[at] ^= 1;
        y
    };
    assert_eq!(verify(record, certificate), None);
    assert_eq!(groups::verify(d, &[0; 64], record, certificate).err(), Some(Abort::Refused));
    for j in 0..10 {
        assert_eq!(verify(record, &flipped(certificate, 4627 * j + 70)), Some(Abort::Refused));
    }
    for at in [0, 64, 128, 192, 256, 288] {
        assert_eq!(verify(&flipped(record, at), certificate), Some(Abort::Refused));
    }
    let under_true_kid = groups::verify(d, &store::kid(record), &flipped(record, 288), certificate);
    assert_eq!(under_true_kid.err(), Some(Abort::Refused));
    assert_eq!(groups::name(d, &flipped(record, 0)).err(), Some(Abort::Refused));
    let zero = [&record[..288], &vec![0; record.len() - 288][..]].concat();
    assert_eq!(groups::name(d, &zero).err(), Some(Abort::Refused));
    let mut past = record.clone();
    past[288..291].fill(0xff);
    assert_eq!(verify(&past, certificate), Some(Abort::Malformed));
    assert_eq!(verify(&record[1..], certificate), Some(Abort::Malformed));
    assert_eq!(verify(record, &certificate[4627..]), Some(Abort::Malformed));
    let load = |i, s: &[u8]| groups::load(d, (&store::kid(record), i), s, certificate).err();
    assert_eq!((load(1, &made.disk), load(2, &made.disk)), (None, Some(Abort::Refused)));
    for at in [2 + record.len(), made.disk.len() - 40, made.disk.len() - 1] {
        assert_eq!(load(1, &flipped(&made.disk, at)), Some(Abort::Test));
    }
    assert_eq!(load(1, &made.disk[..made.disk.len() - 1]), Some(Abort::Malformed));
    let (mut far, mut other) = (made.disk.to_vec(), made.disk.to_vec());
    (far[0], other[0]) = (10, 2);
    assert_eq!((load(10, &far), load(2, &other)), (Some(Abort::Refused), Some(Abort::Test)));
}

#[test]
fn the_relay_tests_counts_lengths_and_turns() {
    let (own, description) = run::enrolled(&class(&[SMALL], &[]), SEEDS);
    let first = |i: usize| KeyGen::start(&own[i], i, &description, 1, &[1; 64]).unwrap().1;
    let (mut relay, mut sent) = (Relay::new(&description).unwrap(), (0..10).map(first).collect::<Vec<_>>());
    assert_eq!(relay.round(&sent[1..]).err(), Some(Abort::Refused));
    sent[4].push(0);
    assert_eq!(relay.round(&sent).err(), Some(Abort::Malformed));
    sent[4].pop();
    assert!(relay.round(&sent).is_ok());
    for (round, length) in [(2, 64 + 9 * 32), (3, 64 + 9 * 32 + 3 * 4480), (4, 8 * 736 + 32), (5, 4627)] {
        assert_eq!(relay.record().err(), Some(if round < 5 { Abort::Refused } else { Abort::Test }));
        assert!(relay.round(&vec![vec![0; length]; 10]).is_ok());
    }
    assert_eq!(relay.round(&vec![vec![0; 4627]; 10]).err(), Some(Abort::Refused));
}

#[test]
fn each_change_is_refused_or_borne() {
    let run = |meter: &mut Meter, seeds| {
        let made = run::generate(meter, &class(&[SMALL], &[]), seeds, 0, &Alone)?;
        run::sign(&made.stores, SMALL, &SET, 12, seeds).expect("signed");
        Ok::<(), String>(())
    };
    campaign(|| Meter::new(10), run).assert_clean();
}

#[test]
fn vectors_repeat() {
    let head = "Glaze's key generation, version 3, as in runs.txt.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/groups.txt"), head);
    let mut meter = Meter::new(10).with_transcript();
    let made = run::generate(&mut meter, &class(&[SMALL], &[]), Seeds::Fixed("vectors"), 0, &Alone)
        .expect("the key passes");
    v.digest("description", &made.description);
    v.bytes("messages", &meter.transcript());
    v.bytes("names", &made.strings[0][..288]);
    v.bytes("kid", &store::kid(&made.strings[0]));
    v.digest("record of glaze-groups", made.record.bytes());
    v.digest("string of party 1", &made.disk);
    let tossed = run::steps::class_in(Form::TOSSED, &[SMALL], &[127]);
    let made = run::passing(&mut Meter::new(10), &tossed, Seeds::Fixed("vectors"), &Alone);
    v.bytes("did of a run in the tossed form", &made.strings[0][..64]);
    v.bytes("kid of this run", &store::kid(&made.strings[0]));
    v.finish();
}

/// Sizes and work at 17 of 25 on triples, for eleven listed sets and the set of all, and a signature at each size.
#[test]
#[ignore = "some minutes on 12 cores"]
fn seventeen_of_twenty_five_signs_at_both_sizes() {
    let ring = |x: usize| (0..17).map(|p| 1u32 << ((x * 25 / 11 + p) % 25)).sum();
    let mut sets: Vec<u32> = (0..11).map(ring).chain([(1 << 25) - 1]).collect();
    sets.sort();
    let mut meter = Meter::new(25);
    let made = run::passing(&mut meter, &class(&[141, 144], &sets), SEEDS, &Alone);
    let spent = meter.of(harness::Phase::Keygen);
    let most = |x: &[u64]| x.iter().copied().max().unwrap();
    let work = spent.cpu.iter().copied().fold(0.0, f64::max);
    println!(
        "sent {}, received {}, string {}, {work:.2} s",
        most(&spent.sent),
        most(&spent.received),
        made.disk.len()
    );
    for (row, set) in [(141, sets[0]), (144, sets[11])] {
        run::sign(&made.stores, row, &common::members(set), 16, SEEDS).expect("signed");
    }
}
