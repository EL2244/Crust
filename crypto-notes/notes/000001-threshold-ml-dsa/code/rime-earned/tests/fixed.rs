//! Key generation and Recover of a fixed set refuse altered descriptions, messages and data in both formats,
//! and altered tallies in the format of ML-DSA-87, each beside a twin that passes.
mod common;

use common::fixed::{Holder, Keys};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime_earned::fixed_set::{self, KeyGen, Next, Relay, Search, recover};
use rime_earned::{Abort, Row};
use std::cell::Cell;
use std::rc::Rc;

const KEY: usize = 2592;
const SIG: usize = 4627;
const KEM: usize = 1568;
const ROWS: [u8; 2] = [201, 202];

fn row(number: u8) -> Row {
    Row::find(number).unwrap()
}
fn holders(number: u8) -> Vec<Holder> {
    common::fixed::holders(&row(number), Seeds::Fixed("holders")).unwrap()
}
fn start(p: &Holder, description: &[u8]) -> Option<Abort> {
    KeyGen::start(&p.seed, description, &[7; 32]).err()
}
fn keys(number: u8, label: &'static str) -> Keys {
    Keys::make(&mut Meter::new(3), &row(number), Seeds::Fixed(label), 1).unwrap()
}

#[test]
fn a_description_must_name_this_form_a_row_with_its_digest_and_the_own_key() {
    for (number, suite) in [(201, 21), (202, 22)] {
        let p = holders(number).remove(0);
        assert_eq!(start(&p, &p.description), None);
        assert_eq!(p.description[..6], [1, suite, 3, 3, 4, number]);
        // Version, the suite of two counts, of the other format and with each of Rime's option bits, T, N, the length
        // of the name, and rows of another size, of the other format, of other kinds and of no table.
        let suites = [20, 43 - suite, suite + 32, suite + 64, suite + 128].map(|x| (1, x));
        let rows = [1, 10, 147u8.wrapping_sub(number), 203, 205, 3, 255].map(|x| (5, x));
        for (at, value) in [(0, 2), (2, 2), (3, 4), (4, 5)].into_iter().chain(suites).chain(rows) {
            let mut d = p.description.clone();
            d[at] = value;
            assert_eq!(start(&p, &d), Some(Abort::Malformed), "byte {at}, value {value}");
            assert!(Relay::new(&d).is_err());
        }
        for at in [6, 69] {
            let mut d = p.description.clone();
            d[at] ^= 1;
            assert_eq!(start(&p, &d), Some(Abort::Refused));
            assert!(Relay::new(&d).is_err());
        }
        let both = [&p.description[..2], &[2, 2], &p.description[4..]].concat();
        assert_eq!(start(&p, &both), Some(Abort::Malformed));
        assert_eq!(start(&p, &[&p.description[..], &[0]].concat()), Some(Abort::Malformed));
        let len = p.description.len();
        for short in (0..80).chain([len - 1]) {
            assert_eq!(start(&p, &p.description[..short]), Some(Abort::Malformed));
        }
        // The last key repeats its neighbour, and then the key before that.
        for back in [2, 3] {
            let mut twice = p.description.clone();
            twice.copy_within(len - back * KEY..len - (back - 1) * KEY, len - KEY);
            assert_eq!(start(&p, &twice), Some(Abort::Malformed));
            assert!(Relay::new(&twice).is_err());
        }
        for seed in [[99; 32], [0; 32]] {
            assert_eq!(KeyGen::start(&seed, &p.description, &[7; 32]).err(), Some(Abort::Fault));
        }
        assert_eq!(fixed_set::identity_key(&[0; 32]).err(), Some(Abort::Refused));
    }
}

/// A row of another kind with a true digest and N = T in the head is no row for a fixed set.
#[test]
fn a_row_of_another_kind_is_refused_with_its_own_digest() {
    let keys: Vec<_> = (1..8).map(|i| fixed_set::identity_key(&[i; 32]).unwrap()).collect();
    assert!(Relay::new(&fixed_set::describe(&row(201), b"", &keys[..3])).is_ok());
    for (number, t) in [(203, 3), (204, 3), (205, 7)] {
        assert_eq!(
            Relay::new(&fixed_set::describe(&row(number), b"", &keys[..t])).err(),
            Some(Abort::Malformed)
        );
    }
}

/// A description is refused under the byte of another suite, and so is the layout of the form under two counts.
#[test]
fn the_form_under_two_counts_is_kept_apart() {
    let keys: Vec<_> = (1..10).map(|i| fixed_set::identity_key(&[i; 32]).unwrap()).collect();
    let ours = fixed_set::describe(&row(1), b"name", &keys);
    // Section 6 of specs/rime-capped.md, at row 3 with counts on disk.
    let first = [&[1, 20, 9, 9, 4, 3, 0][..], b"name", &keys.concat()].concat();
    assert!(Relay::new(&ours).is_ok() && Relay::new(&first).is_err());
    // Their layout under our byte, and ours under theirs.
    for (d, suite) in [(&first, 21), (&ours, 20)] {
        assert!(Relay::new(&[&[1, suite], &d[2..]].concat()).is_err());
    }
}

/// Key generation in which the message to or from party 3 at the given step is changed. A refusal comes with the
/// number of messages that party 3 has sent.
fn altered(
    number: u8,
    step: usize,
    from_party: bool,
    change: fn(&mut Vec<u8>),
) -> Result<(), (String, usize)> {
    let (mut meter, sent) = (Meter::new(3), Rc::new(Cell::new(0)));
    let count = sent.clone();
    meter.tamper(move |hop, mut message| {
        count.set(count.get() + usize::from(hop.party == 2 && hop.from_party));
        if hop.phase == Phase::Keygen && hop.step == step && hop.party == 2 && hop.from_party == from_party {
            change(&mut message);
        }
        Some(message)
    });
    let made = Keys::make(&mut meter, &row(number), Seeds::Fixed("altered keygen"), 2);
    made.map(|_| ()).map_err(|why| (why, sent.get()))
}

/// None of these values is signed by the party that it stands for, so no refusal names anybody.
fn altered_messages_end_the_run(number: u8) {
    let altered = |step, from_party, change| altered(number, step, from_party, change);
    let later =
        |step, change, sent| assert_eq!(altered(step, false, change), Err(("Nobody".to_string(), sent)));
    // Party 3 refuses the changed reply, and sends nothing more.
    let ends = |step, change| later(step, change, step);
    assert_eq!(altered(99, false, |m| m[0] ^= 1), Ok(()));
    // (V2): a short and a long reply, the own entry, and the digest of an empty deal.
    for step in 1..5 {
        assert_eq!(altered(step, false, |m| m.truncate(m.len() - 1)), Err(("Malformed".to_string(), step)));
        assert_eq!(altered(step, false, |m| m.push(0)), Err(("Malformed".to_string(), step)));
    }
    ends(1, |m| *m.last_mut().unwrap() ^= 1);
    ends(1, |m| m[96 + 64] ^= 1);
    ends(1, |m| m[96] ^= 1);
    ends(1, |m| m[96 + 128 + 96] ^= 1);
    // (V2) in the later rounds: the own signature and entry, the own image, and both ends of the own opening.
    ends(2, |m| *m.last_mut().unwrap() ^= 1);
    ends(2, |m| m[3 * (KEM + 32) + 2 * SIG - 1] ^= 1);
    ends(3, |m| *m.iter_mut().nth_back(2 * KEM).unwrap() ^= 1);
    ends(4, |m| m[96] ^= 1);
    ends(4, |m| *m.last_mut().unwrap() ^= 1);
    // (V3): an entry of round 2 and a signature. A changed entry of round 1 splits the views, so signatures fail.
    ends(2, |m| m[5] ^= 1);
    ends(2, |m| m[2 * (KEM + 32) + SIG + 9] ^= 1);
    ends(2, |m| m[KEM + 32 + 9] ^= 1);
    later(1, |m| m[0] ^= 1, 2);
    // (V6): the ciphertexts of parties 2 and 1, which end the reply, and a tag.
    ends(3, |m| *m.last_mut().unwrap() ^= 1);
    ends(3, |m| *m.iter_mut().nth_back(KEM).unwrap() ^= 1);
    ends(3, |m| m[64] ^= 1);
    // (V7): an opening. (V8): the identifier of a pair key, which party 1 lists after its two tags and its own.
    ends(4, |m| m[5] ^= 1);
    ends(4, |m| m[48 + 5] ^= 1);
    later(3, |m| m[4 * 64] ^= 1, 4);
    // (V7): the 64 zeros in front of a hidden image, which follow the identifiers of parties 1 and 2.
    later(3, |m| m[5 * 64] ^= 1, 4);
    if number == 201 {
        later(3, |m| m[5 * 64 + 4480 + 3 * 64] ^= 1, 4);
    } else {
        later(3, |m| m[5 * 64 + 5952 + 3 * 64] ^= 1, 4);
    }
    // The coordinator refuses a short, empty or changed message and a false certification.
    let refused =
        |step, change| assert_eq!(altered(step, true, change), Err(("Nobody".to_string(), step + 1)));
    for step in 0..5 {
        refused(step, |m| m.truncate(9));
        refused(step, |m| m.clear());
    }
    for step in [1, 3, 4] {
        refused(step, |m| m[0] ^= 1);
    }
}

#[test]
fn altered_messages_end_the_run_in_both_formats() {
    ROWS.into_iter().for_each(altered_messages_end_the_run);
}

/// The searches of all parties, after two honest rounds.
fn searches(fresh: u8) -> Vec<Search> {
    let parties = holders(202);
    let mut relay = Relay::new(&parties[0].description).unwrap();
    let (mut runs, mut messages): (Vec<_>, Vec<_>) = parties
        .iter()
        .map(|p| KeyGen::start(&p.seed, &p.description, &[fresh; 32]).unwrap().release())
        .unzip();
    let replies = relay.round(&messages).unwrap();
    (runs, messages) = runs
        .into_iter()
        .zip(&replies)
        .map(|(run, reply)| match run.reply(reply) {
            Ok(Next::Round(next)) => next.release(),
            _ => panic!("round 2 follows"),
        })
        .unzip();
    let replies = relay.round(&messages).unwrap();
    let check = |(run, reply): (KeyGen, &Vec<u8>)| match run.reply(reply) {
        Ok(Next::Check(search)) => *search,
        _ => panic!("the check follows"),
    };
    runs.into_iter().zip(&replies).map(check).collect()
}

#[test]
fn tallies_must_cover_each_sample_of_the_draw_once() {
    let n = row(202).samples();
    let finish = |ranges: &[(u64, u64)]| {
        let s = searches(1).remove(0);
        let tallies = ranges.iter().map(|&(from, to)| s.part(from, to)).collect();
        s.finish(tallies).err()
    };
    assert_eq!(finish(&[(0, n)]), None);
    assert_eq!(finish(&[(0, 9), (9, 9), (9, 100), (100, n + 5)]), None);
    for ranges in [
        &[][..],
        &[(0, n - 1)],
        &[(1, n)],
        &[(0, 9), (10, n)],
        &[(0, 10), (9, n)],
        &[(9, n), (0, 9)],
        &[(0, n), (0, n)],
        &[(0, 100), (100, 50), (50, n)],
    ] {
        assert_eq!(finish(ranges), Some(Abort::Refused), "{ranges:?}");
    }
    // A tally of another party, and one of the same party in another run.
    let mut all = searches(1);
    let (other, again) = (all[1].part(9, n), searches(2)[0].part(9, n));
    let own = all.remove(0);
    let head = own.part(0, 9);
    assert_eq!(own.finish(vec![head, other]).err(), Some(Abort::Refused));
    let own = searches(1).remove(0);
    let head = own.part(0, 9);
    assert_eq!(own.finish(vec![head, again]).err(), Some(Abort::Refused));
}

fn recovery_needs_the_seed_the_description_and_whole_data(number: u8) {
    let k = keys(number, "data");
    let (seed, d, data) = (k.seeds[0], &k.description, k.data.clone());
    let again = recover(&seed, d, &data).unwrap();
    assert_eq!(again.party(), 1);
    assert_eq!(again.group().gid(), fixed_set::group(d, &data).unwrap().gid());
    assert_eq!(again.group().description_id(), &fixed_set::description_id(d));
    // From the end: the signature and the box of each party, an image of the public data, and the view.
    let certification = SIG + 32 * 4 + 1 + 64;
    let view = data.len() - 4 - d.len() - 10;
    let each = (0..3).flat_map(|l| [l * certification + 10, l * certification + SIG + 10]);
    for at in each.chain([3 * certification + 10, view]) {
        let mut bad = data.clone();
        let place = bad.len() - 1 - at;
        bad[place] ^= 1;
        assert_eq!(recover(&seed, d, &bad).err(), Some(Abort::Nobody), "byte {at} from the end");
        assert!(fixed_set::group(d, &bad).is_err());
    }
    let mut wide = data.clone();
    let end = wide.len() - 3 * certification;
    wide[end - 3..end].fill(255);
    assert_eq!(recover(&seed, d, &wide).err(), Some(Abort::Malformed));
    assert_eq!(recover(&seed, d, &data[..data.len() - 1]).err(), Some(Abort::Malformed));
    assert_eq!(recover(&seed, d, &[&data[..], &[0]].concat()).err(), Some(Abort::Malformed));
    let mut changed = seed;
    changed[31] ^= 1;
    for other in [changed, [99; 32]] {
        assert_eq!(recover(&other, d, &data).err(), Some(Abort::Fault));
    }
    // Beside a false signature the seed is not read.
    let mut bad = data.clone();
    bad[data.len() - 11] ^= 1;
    assert_eq!(recover(&[99; 32], d, &bad).err(), Some(Abort::Nobody));
    let other = &holders(number)[0].description;
    assert_eq!(recover(&seed, other, &data).err(), Some(Abort::Refused));
}

#[test]
fn recovery_needs_these_in_both_formats() {
    ROWS.into_iter().for_each(recovery_needs_the_seed_the_description_and_whole_data);
    let (one, two) = (keys(201, "data"), keys(202, "data"));
    assert!(one.group().public_key().len() == 1952 && two.group().public_key().len() == 2592);
    assert_eq!(recover(&one.seeds[0], &one.description, &two.data).err(), Some(Abort::Refused));
    assert_eq!((1..=3).map(|i| two.signer(i - 1).party() as usize).collect::<Vec<_>>(), [1, 2, 3]);
}

#[test]
fn the_relay_takes_four_rounds_and_then_the_certifications() {
    let sent = std::sync::Arc::new(std::sync::Mutex::new(vec![vec![Vec::new(); 3]; 5]));
    let (mut meter, log) = (Meter::new(3), sent.clone());
    meter.tamper(move |hop, message| {
        if hop.from_party {
            log.lock().unwrap()[hop.step][hop.party] = message.clone();
        }
        Some(message)
    });
    let k = Keys::make(&mut meter, &row(202), Seeds::Fixed("relay"), 1).unwrap();
    let sent = sent.lock().unwrap();
    let after = |rounds: usize| {
        let mut relay = Relay::new(&k.description).unwrap();
        sent[..rounds].iter().for_each(|messages| drop(relay.round(messages).unwrap()));
        relay
    };
    assert_eq!(after(4).finish(&sent[4]), Ok(k.data.clone()));
    for rounds in 0..4 {
        assert_eq!(after(rounds).finish(&sent[4]), Err(Abort::Refused));
        assert_eq!(after(rounds).round(&sent[rounds][..2]), Err(Abort::Refused));
    }
    assert_eq!(after(4).round(&sent[4]), Err(Abort::Refused));
    assert_eq!(after(4).finish(&sent[4][..2]), Err(Abort::Refused));
}

#[test]
fn recovery_reads_each_bit_of_the_trusted_description() {
    let k = keys(201, "holders");
    let (seed, d, data) = (k.seeds[0], &k.description, &k.data);
    for bit in [0, 1, 2, 4, 8, 16, 32, 64, 128] {
        // Byte 70 opens the name.
        let mut other = d.clone();
        other[70] ^= bit;
        assert_eq!(recover(&seed, &other, data).err(), (bit != 0).then_some(Abort::Refused));
        assert_eq!(fixed_set::group(&other, data).err(), (bit != 0).then_some(Abort::Refused));
    }
}

#[test]
fn a_run_that_is_played_again_on_the_same_disk_stops_at_its_marks() {
    let mut parties = holders(201);
    let first: Vec<_> = parties.iter_mut().map(|p| p.start(&[1; 32]).unwrap()).collect();
    let replies = Relay::new(&parties[0].description).unwrap().round(&first).unwrap();
    common::fixed::step(&mut parties[0], &replies[0], 1).unwrap();
    assert_eq!(parties[0].marks.len(), 2);
    // The same bytes stop at round 1, and other bytes start a run.
    assert_eq!(parties[0].start(&[1; 32]), Err(Abort::Refused));
    assert!(parties[0].start(&[2; 32]).is_ok());
    // With the first mark lost, the run stops at round 2, and with both lost it goes on.
    for (lost, passes) in [(1, false), (2, true)] {
        let marks = parties[0].marks.clone();
        parties[0].marks.drain(..lost);
        parties[0].start(&[1; 32]).unwrap();
        assert_eq!(common::fixed::step(&mut parties[0], &replies[0], 1).is_ok(), passes);
        parties[0].marks = marks;
    }
}

#[test]
fn each_round_has_a_mark_of_its_own_and_the_certification_too() {
    let mut parties = holders(202);
    let mut relay = Relay::new(&parties[0].description).unwrap();
    let mut messages: Vec<_> = parties.iter_mut().map(|p| p.start(&[1; 32]).unwrap()).collect();
    for _ in 0..4 {
        let replies = relay.round(&messages).unwrap();
        messages =
            parties.iter_mut().zip(&replies).map(|(p, m)| common::fixed::step(p, m, 1).unwrap()).collect();
    }
    let all: std::collections::HashSet<_> = parties.iter().flat_map(|p| p.marks.clone()).collect();
    assert!(all.len() == 15 && relay.finish(&messages).is_ok());
}

/// The messages of all parties in round r, from 1 to 5, on the bytes of one value, with the relay before this round.
fn played(parties: &mut [Holder], fresh: [u8; 3], r: usize) -> (Relay, Vec<Vec<u8>>) {
    let mut relay = Relay::new(&parties[0].description).unwrap();
    let mut messages: Vec<_> =
        parties.iter_mut().zip(fresh).map(|(p, x)| p.start(&[x; 32]).unwrap()).collect();
    for _ in 1..r {
        let replies = relay.round(&messages).unwrap();
        let next = |(p, m): (&mut Holder, &Vec<u8>)| common::fixed::step(p, m, 1);
        match parties.iter_mut().zip(&replies).map(next).collect() {
            Ok(x) => messages = x,
            Err(_) => return (relay, Vec::new()),
        }
    }
    (relay, messages)
}
#[test]
fn a_twin_under_another_view_stops_at_the_mark_of_each_round() {
    let mut first = holders(202);
    played(&mut first, [1, 1, 1], 5);
    for r in 2..6 {
        for (own, stops) in [(1, true), (2, false)] {
            let mut twin = holders(202);
            twin[0].marks.push(first[0].marks[r - 1]);
            assert_eq!(played(&mut twin, [own, 3, 3], r).1.is_empty(), stops, "round {r}");
        }
    }
}
#[test]
fn each_place_of_a_list_is_tested() {
    let keys: Vec<_> = holders(201).iter().map(|p| fixed_set::identity_key(&p.seed).unwrap()).collect();
    let p = &holders(201)[2];
    let changed = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut list = keys.clone();
        f(&mut list);
        fixed_set::describe(&row(201), b"demo", &list)
    };
    assert_eq!(start(p, &changed(&|_| ())), None);
    assert_eq!(start(p, &changed(&|x| x[1] = x[0].clone())), Some(Abort::Malformed));
    (0..3).for_each(|j| assert!(changed(&|x| x[j].push(0)).is_empty()));
}
type Change<'a> = &'a dyn Fn(&mut Vec<u8>);
/// What the relay takes at each place, in each round and at the certification. A refusal names nobody and changes nothing.
#[test]
fn the_relay_shows_the_message_to_drop_and_waits_on() {
    for number in ROWS {
        for r in 1..6 {
            let (mut relay, sent) = played(&mut holders(number), [1; 3], r.min(4));
            let (sent, other) = if r == 5 {
                relay.round(&sent).unwrap();
                (played(&mut holders(number), [1; 3], 5).1, played(&mut holders(number), [2; 3], 5).1)
            } else {
                (sent, played(&mut holders(number), [2; 3], r).1)
            };
            let taken =
                |relay: &Relay, list: &[Vec<u8>]| [1, 2, 3].map(|j| relay.takes(j, &list[j as usize - 1]));
            assert_eq!(taken(&relay, &sent), [true; 3]);
            assert!(!relay.takes(0, &sent[0]) && !relay.takes(4, &sent[2]));
            // Rounds 1 and 3 hold nothing that tells runs apart.
            assert_eq!(taken(&relay, &other), [r == 1 || r == 3; 3], "round {r}");
            // Byte 96 starts the digests of deals in round 1, which party 3 does not have.
            let flip = |m: &mut Vec<u8>| m[if r == 1 { 96 } else { 0 }] ^= 1;
            let changes: [(Change, usize); 4] = [
                (&|m| m.truncate(9), 3),
                (&|m| m.push(0), 3),
                (&|m| m.clear(), 3),
                (&flip, [2, 3, 0, 3, 3][r - 1]),
            ];
            for (change, places) in changes {
                for j in 0..places {
                    let mut list = sent.clone();
                    change(&mut list[j]);
                    assert_eq!(taken(&relay, &list), [j != 0, j != 1, j != 2], "round {r}");
                    let why = if r == 5 { relay.finish(&list).err() } else { relay.round(&list).err() };
                    assert_eq!(why, Some(Abort::Nobody), "round {r}, place {j}");
                }
            }
            assert!(if r == 5 { relay.finish(&sent).is_ok() } else { relay.round(&sent).is_ok() });
        }
    }
}
#[test]
fn a_start_refuses_fresh_bytes_of_zeros_and_the_seed() {
    for number in ROWS {
        let p = holders(number).remove(1);
        let start = |seed, fresh| KeyGen::start(seed, &p.description, fresh).err();
        let (mut last, mut near) = ([0; 32], p.seed);
        last[31] = 1;
        near[31] ^= 1;
        assert_eq!([start(&p.seed, &last), start(&p.seed, &near)], [None, None]);
        assert_eq!([start(&p.seed, &[0; 32]), start(&p.seed, &p.seed)], [Some(Abort::Refused); 2]);
        // A seed with no place stays a fault.
        assert_eq!(start(&near, &[0; 32]), Some(Abort::Fault));
    }
}
#[test]
fn a_failed_draw_ends_the_search_and_the_recovery() {
    let k = keys(201, "failed draws");
    for (n, fails) in [(0, true), (1, true), (2, false)] {
        rime_earned::hooks::fail_draw(n);
        assert_eq!(recover(&k.seeds[0], &k.description, &k.data).err(), fails.then_some(Abort::Fault));
    }
    let mut parties = holders(201);
    let (mut relay, sent) = played(&mut parties, [1; 3], 2);
    let replies = relay.round(&sent).unwrap();
    rime_earned::hooks::fail_draw(0);
    assert_eq!(common::fixed::step(&mut parties[0], &replies[0], 1).err(), Some(Abort::Fault));
    assert!(common::fixed::step(&mut parties[1], &replies[1], 1).is_ok());
    // The load at the certification draws twice.
    for (n, fails) in [(0, true), (1, true), (2, false)] {
        let mut parties = holders(201);
        let (mut relay, sent) = played(&mut parties, [1; 3], 4);
        let replies = relay.round(&sent).unwrap();
        rime_earned::hooks::fail_draw(n);
        assert_eq!(common::fixed::step(&mut parties[0], &replies[0], 1).err(), fails.then_some(Abort::Fault));
    }
    rime_earned::hooks::fail_draw(u64::MAX);
}
/// The image does not read the low bits of the piece, and the second draw does. Group, key and piece meet their kept values.
#[test]
fn a_fault_inside_a_load_is_seen_at_the_recovery_and_at_the_certification() {
    let k = keys(201, "struck");
    for which in 0..20 {
        rime_earned::hooks::strike_new_groups(Some(which));
        let got = recover(&k.seeds[0], &k.description, &k.data).err();
        assert_eq!(got, (which < 19).then_some(Abort::Fault), "{which}");
    }
    rime_earned::hooks::strike_new_groups(Some(99));
    assert_eq!(recover(&k.seeds[0], &k.description, &k.data).err(), Some(Abort::Fault));
    rime_earned::hooks::strike_new_groups(None);
    for n in (0..9).chain([20]) {
        let mut parties = holders(201);
        let (mut relay, sent) = played(&mut parties, [1; 3], 4);
        let replies = relay.round(&sent).unwrap();
        rime_earned::hooks::strike(n);
        let due = (n > 0).then_some(Abort::Fault);
        assert_eq!(recover(&k.seeds[0], &k.description, &k.data).err(), due);
        assert_eq!(common::fixed::step(&mut parties[0], &replies[0], 1).err(), due);
        rime_earned::hooks::strike(0);
    }
}
#[test]
fn a_twin_stops_at_the_mark_of_its_round_under_another_view() {
    // The round at which party 1 stops, or 6, where it repeats its bytes and the others take new ones.
    let play = |parties: &mut Vec<Holder>, fresh: u8| {
        let start = |(i, p): (usize, &mut Holder)| p.start(&[if i == 0 { 1 } else { fresh }; 32]).unwrap();
        let mut messages: Vec<_> = parties.iter_mut().enumerate().map(start).collect();
        let mut relay = Relay::new(&parties[0].description).unwrap();
        for round in 2..6 {
            let replies = relay.round(&messages).unwrap();
            let next = parties.iter_mut().zip(&replies).map(|(p, m)| common::fixed::step(p, m, 1));
            match next.collect() {
                Ok(all) => messages = all,
                Err(why) => return (round, Some(why)),
            }
        }
        (6, None)
    };
    let mut parties = holders(201);
    assert_eq!(play(&mut parties, 1), (6, None));
    let marks = parties[0].marks.clone();
    for round in 2..7 {
        parties[0].marks = marks[round - 1..].to_vec();
        assert_eq!(play(&mut parties, round as u8), (round, (round < 6).then_some(Abort::Refused)));
    }
}
