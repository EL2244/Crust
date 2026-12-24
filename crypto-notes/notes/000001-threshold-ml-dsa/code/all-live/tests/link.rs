//! Messages of another key, session, step or place name nobody, and a parcel loads under its own record alone.
use all_live::{Abort, Committed, Flagged, Group, Pieces, Revealed, Row, Session, Signer};
use harness::seed::fixed;

struct Key {
    seeds: Vec<[u8; 64]>,
    record: Vec<u8>,
    parcels: Vec<Vec<u8>>,
    g: Group,
    parties: Vec<Signer>,
}

fn key(label: &str) -> Key {
    let seeds: Vec<[u8; 64]> = (0..5).map(|i| fixed(label, i)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(all_live::enrol).collect();
    let (record, parcels) =
        all_live::deal(&Row::find(Pieces::Stock, 3, 5).unwrap(), &keys, &fixed(label, 99)).unwrap();
    let load = |i: usize| Signer::load(&seeds[i], i as u16 + 1, &record, &parcels[i]).unwrap();
    let parties = (0..5).map(load).collect();
    Key { g: Group::read(&record).unwrap(), seeds, record, parcels, parties }
}

type Values = Vec<Vec<u8>>;

fn call(number: u64) -> [u8; 32] {
    fixed("call", number)
}

fn commit(k: &Key, number: u64) -> (Vec<Committed>, Values) {
    let each =
        |(i, p): (usize, &Signer)| p.commit(&call(number), &fixed("fresh", 10 * number + i as u64)).unwrap();
    k.parties.iter().enumerate().map(each).unzip()
}

fn reveal(k: &Key, number: u64) -> (Session, Vec<Revealed>, Values) {
    let (states, values) = commit(k, number);
    let mut s = Session::committed(&k.g, &call(number), &values).unwrap();
    let request = s.reveal(&k.g, b"", b"m").unwrap();
    let (states, seeds) =
        k.parties.iter().zip(states).map(|(p, c)| p.reveal(c, &request, b"", b"m").unwrap()).unzip();
    (s, states, seeds)
}

fn flag(k: &Key, number: u64) -> (Session, Vec<Flagged>, Values) {
    let (mut s, states, seeds) = reveal(k, number);
    let request = s.revealed(&k.g, &seeds).unwrap();
    let (states, bits) = k.parties.iter().zip(states).map(|(p, r)| p.flag(r, &request).unwrap()).unzip();
    (s, states, bits)
}

/// The first session from this number on that asks for this many bytes of list, with its request and states.
fn asked(k: &Key, from: u64, bytes: usize) -> (u64, Session, Vec<Flagged>, Vec<u8>) {
    let each = |number| {
        let (mut s, states, bits) = flag(k, number);
        let request = s.flagged(&k.g, &bits).unwrap().filter(|r| r.len() == 32 + bytes)?;
        Some((number, s, states, request))
    };
    (from..from + 60).find_map(each).unwrap()
}

fn respond(k: &Key, states: Vec<Flagged>, request: &[u8]) -> Values {
    k.parties.iter().zip(states).map(|(p, f)| p.respond(f, request).unwrap()).collect()
}

fn with(values: &Values, j: usize, other: &[u8]) -> Values {
    let mut out = values.clone();
    out[j] = other.to_vec();
    out
}

/// The same body under the head that the session expects, which is what a session with no heads would read.
fn bare(values: &Values, j: usize, other: &[u8]) -> Values {
    with(values, j, &[&values[j][..64], &other[64..]].concat())
}

#[test]
fn a_late_reply_names_nobody_and_changes_nothing() {
    let k = key("late");
    let (old, new) = (commit(&k, 1).1, commit(&k, 2).1);
    assert_eq!(Session::committed(&k.g, &call(2), &with(&new, 2, &old[2])).err(), Some(Abort::Nobody));
    assert!(!Session::commits(&k.g, &call(2), 3, &old[2]) && Session::commits(&k.g, &call(2), 3, &new[2]));

    let (old, (mut s, _, new)) = (reveal(&k, 1).2, reveal(&k, 2));
    assert!(!s.answers(3, &old[2]) && s.answers(3, &new[2]));
    assert_eq!(s.revealed(&k.g, &with(&new, 2, &old[2])), Err(Abort::Nobody));
    assert_eq!(s.revealed(&k.g, &bare(&new, 2, &old[2])), Err(Abort::Party(3)), "the control");
    assert!(s.revealed(&k.g, &new).is_ok());

    let (old, (mut s, _, new)) = (flag(&k, 1).2, flag(&k, 2));
    assert!(!s.answers(3, &old[2]) && s.answers(3, &new[2]));
    assert_eq!(s.flagged(&k.g, &with(&new, 2, &old[2])), Err(Abort::Nobody));
    assert!(s.flagged(&k.g, &new).is_ok());

    let ((_, _, states, one), (_, mut s, others, two)) = (asked(&k, 10, 2), asked(&k, 10, 4));
    let (old, new) = (respond(&k, states, &one), respond(&k, others, &two));
    assert!(!s.answers(3, &old[2]) && s.answers(3, &new[2]));
    assert_eq!(s.responded(&k.g, &with(&new, 2, &old[2])), Err(Abort::Nobody));
    assert_eq!(s.responded(&k.g, &bare(&new, 2, &old[2])), Err(Abort::Party(3)), "the control");
    assert!(s.responded(&k.g, &new).is_ok());
}

/// A late reply whose head meets the awaited one in 32 bytes, as a collision of 32 bytes would give, is still late.
#[test]
fn a_late_reply_under_half_a_head_names_nobody() {
    let k = key("half");
    let half = |values: &Values, other: &[u8]| with(values, 2, &[&values[2][..32], &other[32..]].concat());
    let (old, new) = (commit(&k, 1).1, commit(&k, 2).1);
    assert_eq!(Session::committed(&k.g, &call(2), &half(&new, &old[2])).err(), Some(Abort::Nobody));
    assert!(!Session::commits(&k.g, &call(2), 3, &half(&new, &old[2])[2]));
    assert!(Session::committed(&k.g, &call(2), &new).is_ok(), "the control");

    let (old, (mut s, _, new)) = (reveal(&k, 1).2, reveal(&k, 2));
    assert!(!s.answers(3, &half(&new, &old[2])[2]));
    assert_eq!(s.revealed(&k.g, &half(&new, &old[2])), Err(Abort::Nobody));
    assert!(s.revealed(&k.g, &new).is_ok(), "the control");

    let (old, (mut s, _, new)) = (flag(&k, 1).2, flag(&k, 2));
    assert_eq!(s.flagged(&k.g, &half(&new, &old[2])), Err(Abort::Nobody));
    assert!(s.flagged(&k.g, &new).is_ok(), "the control");

    let ((_, _, states, one), (_, mut s, others, two)) = (asked(&k, 10, 2), asked(&k, 10, 4));
    let (old, new) = (respond(&k, states, &one), respond(&k, others, &two));
    assert_eq!(s.responded(&k.g, &half(&new, &old[2])), Err(Abort::Nobody));
    assert!(s.responded(&k.g, &new).is_ok(), "the control");
}

/// The head of a reply is 64 bytes of the hash that the specification names.
#[test]
fn the_head_of_a_reply_has_64_bytes() {
    let k = key("width");
    let values = commit(&k, 1).1;
    for (j, value) in values.iter().enumerate() {
        let x = mldsa::Xof::labelled(b"all-live/reply").with(k.g.id()).with(&(j as u16 + 1).to_le_bytes());
        assert_eq!(value[..64], x.with(&[0]).with(&call(1)).digest64());
    }
    let seeds = reveal(&k, 1).2;
    assert!(seeds.iter().all(|s| s.len() == 64 + 48));
}

#[test]
fn a_reply_of_another_step_place_or_list_names_nobody() {
    let k = key("places");
    let (mut s, states, seeds) = reveal(&k, 1);
    let mut swapped = seeds.clone();
    swapped.swap(3, 4);
    assert_eq!(s.revealed(&k.g, &swapped), Err(Abort::Nobody));
    let request = s.revealed(&k.g, &seeds).unwrap();
    let bits: Values = k.parties.iter().zip(states).map(|(p, r)| p.flag(r, &request).unwrap().1).collect();
    assert_eq!(s.flagged(&k.g, &with(&bits, 1, &seeds[1])), Err(Abort::Nobody));
    assert_eq!(s.flagged(&k.g, &bare(&bits, 1, &seeds[1])), Err(Abort::Party(2)), "the control");
    // A party that was asked for the first of two attempts alone answers under another head.
    let (number, mut s, states, request) = asked(&k, 10, 4);
    let whole = respond(&k, states, &request);
    let short = k.parties[0].respond(flag(&k, number).1.swap_remove(0), &request[..34]).unwrap();
    assert_eq!(s.responded(&k.g, &with(&whole, 0, &short)), Err(Abort::Nobody));
    assert_eq!(s.responded(&k.g, &bare(&whole, 0, &short)), Err(Abort::Party(1)), "the control");
    // A reply to Commit is no answer to a session that has made no request yet.
    let values = commit(&k, 3).1;
    assert!(!Session::committed(&k.g, &call(3), &values).unwrap().answers(1, &values[0]));
}

#[test]
fn a_party_of_another_key_is_set_aside_and_opens_nothing() {
    let (k, other) = (key("one"), key("two"));
    let values = commit(&k, 1).1;
    let (mut foreign, theirs) = commit(&other, 1);
    assert_eq!(Session::committed(&k.g, &call(1), &with(&values, 2, &theirs[2])).err(), Some(Abort::Nobody));
    // If its value enters a session all the same, the party finds another session than its own and sends no seed.
    let mut s = Session::committed(&k.g, &call(1), &bare(&values, 2, &theirs[2])).unwrap();
    let request = s.reveal(&k.g, b"", b"m").unwrap();
    let got = other.parties[2].reveal(foreign.swap_remove(2), &request, b"", b"m");
    assert_eq!(got.err(), Some(Abort::Refused));
    assert!(k.g.id() != other.g.id() && k.parties[2].group().id() == k.g.id() && k.parties[2].party() == 3);
}

#[test]
fn a_request_on_another_message_or_session_is_refused() {
    let k = key("requests");
    let (states, values) = commit(&k, 1);
    let request = Session::committed(&k.g, &call(1), &values).unwrap().reveal(&k.g, b"", b"m").unwrap();
    let mut states = states.into_iter();
    assert!(k.parties[0].reveal(states.next().unwrap(), &request, b"", b"m").is_ok(), "the control");
    assert_eq!(k.parties[1].reveal(states.next().unwrap(), &request, b"", b"n").err(), Some(Abort::Refused));

    let ((mut one, mut first, seeds), (mut two, _, others)) = (reveal(&k, 1), reveal(&k, 2));
    let (own, stray) = (one.revealed(&k.g, &seeds).unwrap(), two.revealed(&k.g, &others).unwrap());
    assert!(first[0].head() == &own[..32] && first[0].head() != &stray[..32]);
    assert_eq!(k.parties[4].flag(first.pop().unwrap(), &stray).err(), Some(Abort::Refused));
    let headed = [&own[..32], &stray[32..]].concat();
    assert_eq!(
        k.parties[3].flag(first.pop().unwrap(), &headed).err(),
        Some(Abort::Coordinator),
        "the control"
    );

    let (_, _, mut states, request) = asked(&k, 10, 2);
    assert_eq!(states[0].head(), &request[..32]);
    let moved = [&stray[..32], &request[32..]].concat();
    assert_eq!(k.parties[4].respond(states.pop().unwrap(), &moved).err(), Some(Abort::Refused));
    assert!(k.parties[3].respond(states.pop().unwrap(), &request).is_ok(), "the control");
}

#[test]
fn a_parcel_loads_under_its_own_record_alone() {
    let k = key("records");
    let load = |record: &[u8], parcel: &[u8]| Signer::load(&k.seeds[1], 2, record, parcel).err();
    assert_eq!(load(&k.record, &k.parcels[1]), None, "the control");
    let end = k.record.len();
    // The digest of another party is changed, or a torn write leaves zeros at the end of the file.
    for at in [end - 160, end - 65, end - 1] {
        let mut changed = k.record.clone();
        changed[at] ^= 1;
        assert_eq!(load(&changed, &k.parcels[1]), Some(Abort::Coordinator), "byte {at}");
    }
    let torn = [&k.record[..end - 64], &[0; 64]].concat();
    assert_eq!(load(&torn, &k.parcels[1]), Some(Abort::Coordinator));
    let cut = k.parcels[1].len() - 32;
    for at in 0..32 {
        let mut parcel = k.parcels[1].clone();
        parcel[cut + at] ^= 1;
        assert_eq!(load(&k.record, &parcel), Some(Abort::Coordinator), "byte {at} of the tag");
        // The same change in a second byte does not cancel the first.
        parcel[cut + (at + 1) % 32] ^= 1;
        assert_eq!(load(&k.record, &parcel), Some(Abort::Coordinator), "byte {at} and the next");
    }
    // The tag of another party, no tag, and a parcel shorter than a tag.
    let foreign = [&k.parcels[1][..cut], &k.parcels[2][cut..]].concat();
    assert_eq!(load(&k.record, &foreign), Some(Abort::Coordinator));
    assert_eq!(load(&k.record, &k.parcels[1][..cut]), Some(Abort::Malformed));
    assert_eq!(load(&k.record, &[0; 31]), Some(Abort::Malformed));
}

/// A corrupt party holds the keys of its pairs, and none of them gives the tag of an honest party.
#[test]
fn the_tag_is_keyed_by_the_lasting_key_of_its_party() {
    let k = key("tags");
    let share = |i: usize| {
        let shared = kem::decapsulate(kem::Set::MlKem1024, &k.seeds[i], &k.parcels[i][..1568]).unwrap();
        let mut pad = vec![0; 1408 + 160];
        mldsa::Xof::labelled(b"all-live/parcel-pad").with(&shared[..]).finish().squeeze(&mut pad);
        pad.iter().zip(&k.parcels[i][1568..]).map(|(a, b)| a ^ b).collect::<Vec<u8>>()
    };
    let tag = |key: &[u8], i: usize| {
        let x = mldsa::Xof::labelled(b"all-live/record-tag").with(key);
        x.with(&(i as u16 + 1).to_le_bytes()).with(k.g.id()).digest32()
    };
    for i in 0..5 {
        let sent = &k.parcels[i][k.parcels[i].len() - 32..];
        for j in 0..5 {
            assert_eq!(tag(&share(i)[1408 + 32 * j..1440 + 32 * j], i) == sent, i == j);
        }
    }
}

#[test]
fn heads_are_tested_whole_at_each_place_and_before_lengths() {
    let k = key("whole");
    let (values, late) = (commit(&k, 1).1, commit(&k, 2).1);
    let (mut s, mut states, seeds) = reveal(&k, 1);
    for j in 0..5 {
        let i = j as u16 + 1;
        let (other, next) = (i % 5 + 1, (j + 1) % 5);
        assert!(
            Session::commits(&k.g, &call(1), i, &values[j])
                && !Session::commits(&k.g, &call(1), other, &values[j])
        );
        assert!(s.answers(i, &seeds[j]) && !s.answers(other, &seeds[j]));
        // A long reply of another step, and a short one, at this place.
        assert_eq!(s.revealed(&k.g, &with(&seeds, j, &late[j])), Err(Abort::Nobody));
        let short = with(&values, j, &seeds[j]);
        assert_eq!(Session::committed(&k.g, &call(1), &short).err(), Some(Abort::Nobody));
        assert_eq!(s.revealed(&k.g, &with(&seeds, j, &seeds[next])), Err(Abort::Nobody));
    }
    for at in 0..64 {
        let mut near = seeds[4].clone();
        near[at] ^= 1;
        assert_eq!(s.revealed(&k.g, &with(&seeds, 4, &near)), Err(Abort::Nobody), "byte {at}");
    }
    let request = s.revealed(&k.g, &seeds).unwrap();
    for at in [1, 15, 30, 31] {
        let mut near = request.clone();
        near[at] ^= 1;
        let p = &k.parties[states.len() - 1];
        assert_eq!(p.flag(states.pop().unwrap(), &near).err(), Some(Abort::Refused), "byte {at}");
    }
    assert!(k.parties[0].flag(states.pop().unwrap(), &request).is_ok(), "the control");
}

#[test]
fn each_step_of_a_session_has_a_head_of_its_own() {
    let k = key("steps");
    let (number, _, states, third) = asked(&k, 10, 2);
    let first = {
        let mut s = Session::committed(&k.g, &call(number), &commit(&k, number).1).unwrap();
        s.reveal(&k.g, b"", b"m").unwrap()
    };
    let (mut s, revealed, seeds) = reveal(&k, number);
    let second = s.revealed(&k.g, &seeds).unwrap();
    assert!(revealed[0].head() == &second[..32] && states[0].head() == &third[..32]);
    assert!(first[..32] != second[..32] && second[..32] != third[..32] && first[..32] != third[..32]);
}
