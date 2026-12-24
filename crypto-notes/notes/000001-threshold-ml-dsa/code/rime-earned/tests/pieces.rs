//! Keys on replicated pieces: key generation, Load, CheckRecord, the check and (E2) refuse beside twins that pass, and
//! changing sets sign.
mod common;

use common::pieces::{Disk, Holder, Keys};
use common::world::{Halt, World};
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence};
use rime_earned::pieces::{KeyGen, Next, Relay, describe, enrol, group, load, probe};
use rime_earned::{Abort, Row};

const HEAD: usize = 68;
const KEY: usize = 2592;
const KEM: usize = 1568;
const ENROLMENT: usize = KEY + KEM;
const SIG: usize = 4627;
const OWNERS: Seeds = Seeds::Fixed("holders");
/// A row with a check in ML-DSA-65's format, and one with none in ML-DSA-87's, with the rows of their matrices.
const BOTH: [(u8, usize); 2] = [(203, 6), (204, 8)];

fn holders(row: u8) -> Vec<Holder> {
    common::pieces::holders(&Row::find(row).unwrap(), OWNERS).unwrap()
}
fn start(p: &Holder, description: &[u8]) -> Option<Abort> {
    KeyGen::start(&p.seed, description, &[7; 32]).err()
}
fn run(meter: &mut Meter, row: u8, count: u64) -> Result<Keys, String> {
    common::pieces::run_on(meter, &mut holders(row), OWNERS, count, 1)
}
fn keys(row: u8, count: u64) -> Keys {
    run(&mut Meter::new(5), row, count).unwrap()
}
fn flipped(b: &[u8], at: usize) -> Vec<u8> {
    let mut out = b.to_vec();
    out[at] ^= 1 << (at % 8);
    out
}
fn plain(all: &[(&str, fn())]) {
    std::thread::scope(|s| {
        let big = || std::thread::Builder::new().stack_size(8 << 20);
        let jobs: Vec<_> = all.iter().map(|(name, f)| (name, big().spawn_scoped(s, f).unwrap())).collect();
        jobs.into_iter().for_each(|(name, job)| assert!(job.join().is_ok(), "{name}"));
    });
}

#[test]
fn the_key_check() {
    plain(probe::check::ALL);
}
#[test]
fn rests_shares_and_ranges() {
    plain(probe::shares::ALL);
}
#[test]
fn three_of_five_sign_on_changing_sets_and_after_restarts() {
    for (row, _) in BOTH {
        let mut w = World::on(row, Seeds::Fixed("sets"), 1);
        for (set, lost) in [(0b00111, 0), (0b11100, 0b00100), (0b10101, 0b11111), (0b00111, 0)] {
            w.sign(&mut Meter::new(5), set, b"", b"m").expect("a signature");
            w.crash(lost);
        }
    }
}
#[test]
fn seven_of_ten_sign_after_a_short_check() {
    let mut w = World::on(101, Seeds::Fixed("ten"), 2);
    for set in [0b1111111, 0b1111111000] {
        w.sign(&mut Meter::new(10), set, b"ctx", b"m").expect("a signature");
    }
}
#[test]
fn a_set_that_the_application_did_not_approve_opens_nothing() {
    for (row, _) in BOTH {
        let mut w = World::on(row, Seeds::Fixed("approved"), 0);
        let (gid, mut meter) = (w.gid(), Meter::new(5));
        w.meet(0b11111);
        w.meet(0b00111);
        assert_eq!(w.open(&mut meter, 0b00111, Phase::Offline), Ok(()));
        let refused = Err(Halt::Party(1, Silence::Aborted(Abort::Refused)));
        assert_eq!(w.open(&mut meter, 0b01110, Phase::Offline), refused);
        assert_eq!(w.host(1).process().credit(&gid, &common::world::LEAD), 3);
    }
}

#[test]
fn a_description_must_name_this_form_and_a_row_with_its_digest() {
    let p = holders(203).remove(0);
    let d = &p.description;
    assert_eq!(start(&p, d), None);
    // Other forms, sizes and rows, among them a fixed set, a row of another size and no row (0 and 3).
    for (at, value) in
        [(0, 1), (0, 3), (0, 4), (0, 6), (1, 2), (2, 4), (2, 6), (3, 0), (3, 3), (3, 5), (3, 201)]
    {
        let mut other = d.clone();
        other[at] = value;
        assert_eq!(start(&p, &other), Some(Abort::Malformed), "byte {at}");
        assert_eq!(Relay::new(&other).err(), Some(Abort::Malformed));
    }
    // Another row of this size, and each byte of the digest.
    let mut other = d.clone();
    other[3] = 204;
    assert_eq!(start(&p, &other), Some(Abort::Refused));
    (4..HEAD).for_each(|at| assert_eq!(start(&p, &flipped(d, at)), Some(Abort::Refused)));
    assert_eq!(start(&p, &[d, &[0][..]].concat()), Some(Abort::Malformed));
    for len in (0..90).chain([d.len() - ENROLMENT, d.len() - 1]) {
        assert_eq!(start(&p, &d[..len]), Some(Abort::Malformed));
    }
    // A row of another kind with its true size and digest.
    let enrolments = |n| (1..=n).map(|i| enrol(&[i; 64]).unwrap()).collect::<Vec<_>>();
    for (row, n, fits) in [(5, 10, true), (205, 10, false), (201, 3, false)] {
        let other = describe(&Row::find(row).unwrap(), &enrolments(n));
        assert_eq!(Relay::new(&other).err(), (!fits).then_some(Abort::Malformed));
    }
    let mut uneven = enrolments(5);
    let last = uneven[0].pop().unwrap();
    uneven[1].insert(0, last);
    assert!(describe(&Row::find(203).unwrap(), &uneven).is_empty());
}
#[test]
fn a_start_refuses_fresh_bytes_of_zeros() {
    for (row, _) in BOTH {
        let p = holders(row).remove(1);
        let (mut last, mut near) = ([0; 32], p.seed);
        last[31] = 1;
        near[63] ^= 1;
        let start = |seed, fresh| KeyGen::start(seed, &p.description, fresh).err();
        assert_eq!([start(&p.seed, &last), start(&p.seed, &[0; 32])], [None, Some(Abort::Refused)]);
        // A seed with no place stays a fault.
        assert_eq!(start(&near, &[0; 32]), Some(Abort::Fault));
    }
}
#[test]
fn the_count_of_sealed_seeds_is_that_of_the_lists() {
    for (row, first) in [(5, 252), (12, 111_384), (203, 12), (204, 12)] {
        let sent = probe::sent(&holders(row)[0].description);
        assert!(sent[0][0] == first && sent.iter().all(|x| x[0] == x[1]), "row {row}");
    }
}
#[test]
fn keys_must_be_valid_and_distinct_and_the_own_enrolment_whole() {
    let parties = holders(204);
    let (p, d, at) = (&parties[0], &parties[0].description, |j: usize| HEAD + ENROLMENT * j);
    for (from, to) in [(0, 1), (0, 4), (1, 2), (4, 3)] {
        for (skip, len) in [(0, KEY), (KEY, KEM)] {
            let mut twice = d.clone();
            twice.copy_within(at(from) + skip..at(from) + skip + len, at(to) + skip);
            assert_eq!(start(p, &twice), Some(Abort::Nobody));
            assert_eq!(Relay::new(&twice).err(), Some(Abort::Nobody));
        }
    }
    let stranger = enrol(&[99; 64]).unwrap();
    for j in [0, 2, 4] {
        let mut wide = d.clone();
        wide[at(j) + KEY..at(j) + KEY + 2].fill(255);
        assert_eq!(start(p, &wide), Some(Abort::Party(j as u16 + 1)));
        // A valid key of a stranger in either half of place j is refused by party j alone.
        for (skip, len) in [(0, KEY), (KEY, KEM)] {
            let mut other = d.clone();
            other[at(j) + skip..at(j) + skip + len].copy_from_slice(&stranger[skip..skip + len]);
            for (i, p) in parties.iter().enumerate() {
                assert_eq!(start(p, &other), (i == j).then_some(Abort::Fault));
            }
        }
    }
    for seed in [[99; 64], [0; 64]] {
        assert_eq!(KeyGen::start(&seed, d, &[7; 32]).err(), Some(Abort::Fault));
    }
    assert_eq!(enrol(&[0; 64]).err(), Some(Abort::Refused));
}

type Change = Box<dyn Fn(&mut Vec<u8>)>;
/// A run in which the message to or from party 5 at the given step is changed. Step r brings the entries of round r.
fn altered(
    row: u8,
    step: usize,
    from_party: bool,
    change: impl Fn(&mut Vec<u8>) + 'static,
) -> Result<(), String> {
    let mut meter = Meter::new(5);
    meter.tamper(move |hop, mut message| {
        if hop.phase == Phase::Keygen && hop.step == step && hop.party == 4 && hop.from_party == from_party {
            change(&mut message);
        }
        Some(message)
    });
    run(&mut meter, row, 0).map(drop)
}
#[test]
fn altered_entries_stop_the_run_in_each_round_and_name_nobody() {
    for (row, k) in BOTH {
        assert_eq!(altered(row, 99, false, |m| m[0] ^= 1), Ok(()));
        // Bytes of the first and of the last body in the rounds 1 to 7.
        let (first, opening) = (64 + 4 * KEM, 736 * k + 32);
        let bodies = [[first; 2], [384, 0], [384; 2], [32; 2], [64; 2], [0; 2], [opening; 2]];
        for (r, [one, last]) in (1..).zip(bodies) {
            let ends = |change: Change, why: &str| {
                assert_eq!(altered(row, r, false, change), Err(why.to_string()), "round {r}")
            };
            ends(Box::new(|m| m.truncate(m.len() - 1)), "Malformed");
            ends(Box::new(|m| m.push(0)), "Malformed");
            ends(Box::new(move |m| m[one + 9] ^= 4), "Nobody");
            ends(Box::new(move |m| *m.iter_mut().nth_back(last + SIG + 99).unwrap() ^= 4), "Nobody");
            ends(Box::new(move |m| *m.iter_mut().nth_back(9).unwrap() ^= 4), "Nobody");
            if one > 0 {
                ends(Box::new(move |m| m[one - 1] ^= 128), "Nobody");
                ends(Box::new(move |m| m[one + SIG] ^= 1), "Nobody");
            }
            if last > 0 {
                ends(Box::new(move |m| *m.iter_mut().nth_back(SIG).unwrap() ^= 1), "Nobody");
                ends(Box::new(move |m| *m.iter_mut().nth_back(SIG + last - 1).unwrap() ^= 1), "Nobody");
            }
        }
    }
    // The coordinator names nobody for an entry that is empty, short, long or not signed.
    for step in 0..8 {
        assert_eq!(altered(204, step, true, Vec::clear), Err("Nobody".to_string()));
        assert_eq!(altered(204, step, true, |m| m.truncate(9)), Err("Nobody".to_string()));
        assert_eq!(altered(204, step, true, |m| m.push(0)), Err("Nobody".to_string()));
        assert_eq!(altered(204, step, true, |m| m[9] ^= 1), Err("Nobody".to_string()));
    }
}

/// A run in which the party at place c signs a changed body in round r. It gives how party 3 or, for c = 2, party 1
/// takes the reply of this round.
fn cheated(row: u8, c: usize, r: usize, change: impl Fn(&[Vec<u8>], &mut Vec<u8>)) -> Option<Abort> {
    let (mut parties, mut replies) = (holders(row), Vec::<Vec<u8>>::new());
    let go = |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 0)).unwrap();
    let mut messages: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
    for _ in 1..r {
        replies.push(messages.concat());
        let next = |p: &mut Holder| common::pieces::step(p, &replies[replies.len() - 1], 1).unwrap();
        messages = parties.iter_mut().map(next).collect();
    }
    let mut body = messages[c][..messages[c].len() - SIG].to_vec();
    change(&replies, &mut body);
    messages[c] = probe::entry(&parties[c].seed, &parties[c].description, &replies, &body);
    common::pieces::step(&mut parties[if c == 2 { 0 } else { 2 }], &messages.concat(), 1).err()
}
#[test]
fn signed_lies_end_the_run() {
    for (row, k) in BOTH {
        for c in [0, 2, 4] {
            (1..8).for_each(|r| assert_eq!(cheated(row, c, r, |_, _| ()), None));
            let named = Some(Abort::Party(c as u16 + 1));
            assert_eq!(cheated(row, c, 4, |_, b| b[31] ^= 1), named);
            assert_eq!(cheated(row, c, 7, |_, b| b[0] ^= 1), named);
            assert_eq!(cheated(row, c, 7, |_, b| b[736 * k + 31] ^= 1), named);
        }
        // Each digest of a piece that both hold counts whole. Pieces 1, 4 and 5 of party 1 are held by party 3, and
        // pieces 2, 4 and 6 of party 5.
        for (c, both) in [(0, [0, 3, 4]), (4, [1, 3, 5])] {
            for a in 0..6 {
                for at in [0, 63] {
                    let want = both.contains(&a).then_some(Abort::Nobody);
                    assert_eq!(cheated(row, c, 3, |_, b| b[64 * a + at] ^= 1), want, "piece {a} of {c}");
                }
            }
        }
    }
}
/// An opening with the value q + 1 or 1 in the last place, under a true commitment.
#[test]
fn an_opening_must_lie_below_q() {
    for (row, k) in BOTH {
        for (value, fits) in [(1u32, true), (8_380_418, false)] {
            let (mut parties, mut replies) = (holders(row), Vec::<Vec<u8>>::new());
            let go =
                |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 0)).unwrap();
            let mut messages: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
            let mut opening = vec![0; 736 * k + 32];
            opening[736 * k - 3..736 * k].copy_from_slice(&(value << 1).to_le_bytes()[..3]);
            let (seed, d) = (parties[4].seed, parties[4].description.clone());
            for r in 1..7 {
                replies.push(messages.concat());
                let honest = if r < 4 { 5 } else { 4 };
                for i in 0..honest {
                    messages[i] = common::pieces::step(&mut parties[i], &replies[r - 1], 1).unwrap();
                }
                let body = [probe_body(r, &seed, &d, &replies, &opening), Vec::new(), opening.clone()];
                if r >= 4 {
                    messages[4] = probe::entry(&seed, &d, &replies, &body[r - 4]);
                }
            }
            let got = parties[0].run.take().unwrap().reply(&messages.concat()).err();
            assert_eq!(got, (!fits).then_some(Abort::Party(5)));
        }
    }
}
fn probe_body(r: usize, seed: &[u8; 64], d: &[u8], replies: &[Vec<u8>], opening: &[u8]) -> Vec<u8> {
    if r == 4 { probe::commitment(seed, d, replies, opening).to_vec() } else { Vec::new() }
}

#[test]
fn tallies_must_cover_each_sample_of_this_check_once() {
    let row = Row::find(203).unwrap();
    let n = row.samples();
    let finish = |ranges: &[(u64, u64)]| {
        let s = common::pieces::search(&row, OWNERS);
        let tallies = ranges.iter().map(|&(from, to)| s.part(from, to)).collect();
        s.finish(tallies).err()
    };
    assert_eq!(finish(&[(0, n)]), None);
    assert_eq!(finish(&[(0, 9), (9, 9), (9, 100), (100, n + 5), (n + 9, n + 1)]), None);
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
    let (own, other) =
        (common::pieces::search(&row, OWNERS), common::pieces::search(&row, Seeds::Fixed("others")));
    let tallies = vec![own.part(0, 9), other.part(9, n)];
    assert_eq!(own.finish(tallies).err(), Some(Abort::Refused));
}
#[test]
fn only_a_row_with_a_check_waits_for_a_sample() {
    for (row, _) in BOTH {
        let mut parties = holders(row);
        let go = |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 0)).unwrap();
        let mut messages: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
        for _ in 1..7 {
            let reply = messages.concat();
            messages = parties.iter_mut().map(|p| common::pieces::step(p, &reply, 1).unwrap()).collect();
        }
        match parties[0].run.take().unwrap().reply(&messages.concat()).unwrap() {
            Next::Check(search) => assert!(row == 203 && probe::check::fails(*search) == Some(Abort::Check)),
            Next::Certified(done) => assert!(row == 204 && done.gid() == keys(row, 0).group().gid()),
            Next::Round(_) | Next::Back(..) => panic!("no end"),
        }
    }
}

#[test]
fn load_needs_the_seed_the_description_the_store_and_all_certifications() {
    for (row, _) in BOTH {
        let (k, again) = (keys(row, 0), keys(row, 1));
        let (d, record) = (&k.description, k.record.len());
        let take = |i: usize, d: &[u8], store: &[u8], sigs: &[u8]| load(&k.seeds[i], d, store, sigs);
        for i in [0, 4] {
            let (store, p) = (&k.disks[i].store, take(i, d, &k.disks[i].store, &k.signatures).unwrap());
            assert!(usize::from(p.party()) == i + 1 && store[..record] == k.record);
            assert!(store[record..record + 64] == k.first && p.group().gid() == k.group().gid());
            // The view, which is public, and then the hidden seeds, the mac and drawn.
            for at in (record..store.len()).filter(|at| at % 13 == i || at + 1 == store.len()) {
                let why = if at < record + 64 { Abort::Nobody } else { Abort::Fault };
                assert_eq!(take(i, d, &flipped(store, at), &k.signatures).err(), Some(why));
            }
            // Beside a false signature a changed seed is still a fault, and a changed box is not read.
            let false_one = flipped(&k.signatures, 77);
            assert_eq!(load(&[99; 64], d, store, &false_one).err(), Some(Abort::Fault));
            assert_eq!(take(i, d, &flipped(store, record + 64), &false_one).err(), Some(Abort::Nobody));
            // Each certification, the own one among them, and those of another run.
            for j in 0..5 {
                let (false_one, mut mixed) = (flipped(&k.signatures, SIG * j + 77), k.signatures.clone());
                mixed[SIG * j..SIG * (j + 1)].copy_from_slice(&again.signatures[SIG * j..SIG * (j + 1)]);
                assert_eq!(take(i, d, store, &false_one).err(), Some(Abort::Nobody));
                assert_eq!(take(i, d, store, &mixed).err(), Some(Abort::Nobody));
            }
            // The box of another party, and the own box of another run.
            for other in [&k.disks[2].store, &again.disks[i].store] {
                let mixed = [&store[..record + 64], &other[record + 64..]].concat();
                assert_eq!(take(i, d, &mixed, &k.signatures).err(), Some(Abort::Fault));
            }
            assert!(take(i, d, &again.disks[i].store, &again.signatures).is_ok());
        }
        let store = &k.disks[0].store;
        for len in [0, 1, record, store.len() - 32, store.len() - 1] {
            assert_eq!(take(0, d, &store[..len], &k.signatures).err(), Some(Abort::Malformed));
        }
        assert_eq!(take(0, d, &[store, &[0][..]].concat(), &k.signatures).err(), Some(Abort::Malformed));
        for len in [0, 4 * SIG, 5 * SIG - 1] {
            assert_eq!(take(0, d, store, &k.signatures[..len]).err(), Some(Abort::Malformed));
        }
        let long = [&k.signatures[..], &[0]].concat();
        assert_eq!(take(0, d, store, &long).err(), Some(Abort::Malformed));
        assert_eq!(load(&[99; 64], d, store, &k.signatures).err(), Some(Abort::Fault));
        assert_eq!(take(0, &flipped(d, 9), store, &k.signatures).err(), Some(Abort::Refused));
    }
}
#[test]
fn a_record_names_its_description_and_all_parties_certify_each_byte() {
    for (row, rows) in BOTH {
        let k = keys(row, 0);
        let other = common::pieces::holders(&Row::find(row).unwrap(), Seeds::Fixed("others")).unwrap();
        let check = |d: &[u8], record: &[u8], first| group(d, record, first, &k.signatures).err();
        assert_eq!(check(&k.description, &k.record, &k.first), None);
        assert_eq!(check(&other[0].description, &k.record, &k.first), Some(Abort::Refused));
        assert_eq!(check(&k.description, &k.record, &[0; 64]), Some(Abort::Nobody));
        assert_eq!(check(&k.description[1..], &k.record, &k.first), Some(Abort::Malformed));
        let (key, origin) = (32 + 320 * rows, HEAD + 32 + 736 * rows + 64);
        for at in (0..k.record.len()).filter(|at| at % 331 == 0 || *at < HEAD || *at >= origin - 64) {
            let named = at < HEAD || (origin..origin + 64).contains(&at);
            let want = if named { Abort::Refused } else { Abort::Nobody };
            if named || at % 31 == 0 || at % 331 == 0 {
                assert_eq!(check(&k.description, &flipped(&k.record, at), &k.first), Some(want), "byte {at}");
            }
        }
        assert_eq!(check(&k.description, &k.record[1..], &k.first), Some(Abort::Malformed));
        let long = [&k.record[..], &[0]].concat();
        assert_eq!(check(&k.description, &long, &k.first), Some(Abort::Malformed));
        let g = k.group();
        assert!(g.description_id()[..] == k.record[origin..origin + 64] && g.row().number() == row);
        assert!(g.public_key() == &k.record[HEAD..HEAD + key]);
    }
}
#[test]
fn the_relay_takes_seven_rounds_and_then_the_certifications() {
    let sent = std::rc::Rc::new(std::cell::RefCell::new(vec![vec![Vec::new(); 5]; 8]));
    let (mut meter, log) = (Meter::new(5), sent.clone());
    meter.tamper(move |hop, message| {
        if hop.from_party {
            log.borrow_mut()[hop.step][hop.party] = message.clone();
        }
        Some(message)
    });
    let k = run(&mut meter, 204, 0).unwrap();
    let sent = sent.borrow();
    let after = |rounds: usize| {
        let mut relay = Relay::new(&k.description).unwrap();
        sent[..rounds].iter().for_each(|messages| assert_eq!(relay.round(messages), Ok(messages.concat())));
        relay
    };
    assert!(
        after(7).finish(&sent[7]).is_ok_and(|p| p.record == k.record && p.signatures == sent[7].concat())
    );
    for rounds in 0..7 {
        assert_eq!(after(rounds).finish(&sent[rounds]).err(), Some(Abort::Refused));
        assert_eq!(after(rounds).round(&sent[rounds][..4]), Err(Abort::Refused));
    }
    assert_eq!(after(7).round(&sent[7]), Err(Abort::Refused));
    assert_eq!(after(7).finish(&sent[7][..4]).err(), Some(Abort::Refused));
    // The echoes of round 6 certify nothing.
    assert_eq!(after(7).finish(&sent[5]).err(), Some(Abort::Nobody));
    assert_eq!(group(&k.description, &k.record, &k.first, &sent[5].concat()).err(), Some(Abort::Nobody));
}

/// A run on the bytes of a number, among parties whose disks stand.
fn again(parties: &mut [Holder], count: u64) -> Option<String> {
    common::pieces::run_on(&mut Meter::new(5), parties, OWNERS, count, 1).err()
}
#[test]
fn a_run_ends_at_the_round_that_its_twin_has_passed_and_writes_no_store() {
    for (row, _) in BOTH {
        let k = keys(row, 0);
        for r in 1..9 {
            for (count, stopped) in [(0, true), (1, false)] {
                let mut parties = holders(row);
                parties[1].disk.marks.push(k.disks[1].marks[r - 1]);
                assert_eq!(again(&mut parties, count).as_deref(), stopped.then_some("Refused"));
                let p = &parties[1];
                assert_eq!(p.disk.marks.len(), if stopped { r } else { 9 });
                assert_eq!(p.disk.store.is_empty(), stopped);
            }
        }
        // The marks of parties and rounds differ.
        let mut list = Disk::default();
        assert!(k.disks.iter().flat_map(|d| &d.marks).all(|&mark| list.mark(mark).is_ok()));
        assert!(list.marks.len() == 40 && list.mark(k.disks[2].marks[7]).is_err());
    }
}
#[test]
fn the_mark_of_a_run_follows_its_party_description_and_fresh_bytes() {
    let (one, two) = (holders(203), holders(204));
    let mark = |p: &Holder, fresh| KeyGen::start(&p.seed, &p.description, &[fresh; 32]).unwrap().mark();
    let first = mark(&one[0], 1);
    assert!(first == mark(&one[0], 1) && first != mark(&one[0], 2));
    assert!(first != mark(&one[1], 1) && first != mark(&two[0], 1));
}
#[test]
fn a_false_mac_is_refused_where_the_draws_agree() {
    let k = keys(204, 0);
    let take = |flip| {
        let store = probe::under_other_mac(&k.seeds[1], &k.disks[1].store, k.record.len(), flip);
        load(&k.seeds[1], &k.description, &store, &k.signatures).err()
    };
    assert!(take(0).is_none() && take(1) == Some(Abort::Fault));
}
#[test]
fn another_body_under_the_own_signature_is_refused() {
    for flip in [0, 1] {
        let mut parties = holders(204);
        let go = |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 0)).unwrap();
        let mut messages: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
        let mut body = messages[2][..messages[2].len() - SIG].to_vec();
        body[64] ^= flip;
        messages[2] = probe::entry(&parties[2].seed, &parties[2].description, &[], &body);
        let got = common::pieces::step(&mut parties[2], &messages.concat(), 1).err();
        assert_eq!(got, (flip == 1).then_some(Abort::Nobody));
        assert!(parties[2].run.is_some() && parties[2].disk.marks.len() == 2 - usize::from(flip));
    }
}
#[test]
fn the_group_reads_the_low_part_of_its_record() {
    for (row, rows) in BOTH {
        let k = keys(row, 0);
        let b = &k.record[HEAD + 32 + 320 * rows..];
        let bit = |x: usize| i32::from(b[x / 8] >> (x % 8) & 1);
        let value = |p: usize| (0..13).map(|x| bit(13 * p + x) << x).sum::<i32>();
        let want: Vec<i32> = (0..256 * rows).map(|p| 4096 - value(p)).collect();
        assert!(probe::low(&k.group()) == want);
    }
}

/// The parties after round r, with their messages and the replies so far.
fn played(row: u8, r: usize) -> (Vec<Holder>, Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (mut parties, mut replies) = (holders(row), Vec::<Vec<u8>>::new());
    let go = |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 0)).unwrap();
    let mut messages: Vec<_> = parties.iter_mut().enumerate().map(go).collect();
    for _ in 1..r {
        replies.push(messages.concat());
        let next = |p: &mut Holder| common::pieces::step(p, &replies[replies.len() - 1], 1).unwrap();
        messages = parties.iter_mut().map(next).collect();
    }
    (parties, messages, replies)
}
#[test]
fn a_failed_draw_shows_at_each_place() {
    use rime_earned::hooks::fail_draw;
    for (row, _) in BOTH {
        let k = keys(row, 0);
        // Party 1 holds six pieces and four noises, and deals all six pieces.
        for (n, fails) in [(0, true), (4, true), (6, true), (9, true), (10, false)] {
            fail_draw(n);
            assert_eq!(k.load(0).err(), fails.then_some(Abort::Fault), "{n}");
            fail_draw(u64::MAX);
            let s = k.load(0).unwrap();
            fail_draw(n);
            assert_eq!(rime_earned::plays::forms(&s, 0b111), !fails || row == 203, "{n}");
        }
        for (r, count) in [(4, 6), (7, 10)] {
            for n in [0, count / 2, count - 1, 99] {
                fail_draw(u64::MAX);
                let (mut parties, sent, _) = played(row, r);
                fail_draw(n);
                let next = common::pieces::step(&mut parties[0], &sent.concat(), 1);
                assert_eq!(next.err(), (n < count).then_some(Abort::Fault), "{r} {n}");
            }
        }
        fail_draw(u64::MAX);
    }
}
/// Row 203 keeps its vectors, and row 204 keeps none, so the faults 10 and 11 find nothing to strike there.
#[test]
fn a_fault_inside_a_load_is_not_sealed() {
    for (row, _) in BOTH {
        let k = keys(row, 0);
        for n in 0..13 {
            rime_earned::hooks::strike(n);
            let due = n > 0 && (row == 203 || !(10..12).contains(&n));
            assert_eq!(k.load(0).err(), due.then_some(Abort::Fault), "{row} {n}");
        }
        rime_earned::hooks::strike(0);
    }
}
#[test]
fn a_false_seed_ends_the_run_and_two_signed_bodies_stop_it_in_the_next_round() {
    let step = |p: &mut Holder, m: &[Vec<u8>]| common::pieces::step(p, &m.concat(), 1);
    // Party 1 seals another seed for its first piece toward party 2, or signs this body for party 2 alone.
    for (lies, split) in [(false, false), (true, false), (true, true)] {
        let (mut parties, sent, replies) = played(204, 2);
        let mut body = sent[0][..sent[0].len() - SIG].to_vec();
        body[0] ^= u8::from(lies);
        let mut other = sent.clone();
        other[0] = probe::entry(&parties[0].seed, &parties[0].description, &replies, &body);
        let seen = |i: usize| if i == 1 || (i > 1 && !split) { &other } else { &sent };
        let mut third: Vec<_> = (0..5).map(|i| step(&mut parties[i], seen(i)).unwrap()).collect();
        if !split {
            let views = [&replies[..], &[other.concat()]].concat();
            let own = third[0][..third[0].len() - SIG].to_vec();
            third[0] = probe::entry(&parties[0].seed, &parties[0].description, &views, &own);
        }
        let due = lies.then_some(Abort::Nobody);
        assert_eq!(step(&mut parties[2], &third).err(), due, "{lies} {split}");
        assert_eq!(parties[2].run.is_some(), split || !lies);
    }
}
#[test]
fn the_least_failing_place_is_named() {
    let p = &holders(204)[4];
    let mut d = p.description.clone();
    [1, 3].iter().for_each(|j| d[HEAD + ENROLMENT * j + KEY..][..2].fill(255));
    assert_eq!(start(p, &d), Some(Abort::Party(2)));
}
/// In each round a party hears earlier replies again, entries of another run or place, a false signature at
/// each place and false lengths. Then it takes the true reply, and the key is that of a run with none of these.
#[test]
fn a_late_or_false_reply_leaves_the_run_as_it_was() {
    for (row, _) in BOTH {
        let (mut parties, mut sent, mut replies) = played(row, 1);
        let mut twin = holders(row);
        let go = |(i, p): (usize, &mut Holder)| common::pieces::start(p, &OWNERS.get("run", i, 9)).unwrap();
        let mut other: Vec<_> = twin.iter_mut().enumerate().map(go).collect();
        let mut relay = Relay::new(&parties[0].description).unwrap();
        for r in 1..8 {
            let mut false_ones = replies.clone();
            false_ones.extend([Vec::new(), sent.concat()[1..].to_vec(), [sent.concat(), vec![0]].concat()]);
            false_ones.push(other.concat());
            false_ones.push([&sent[..3], &sent[4..], &sent[3..4]].concat().concat());
            for j in 0..5 {
                let with = |x: Vec<u8>| [&sent[..j].concat(), &x[..], &sent[j + 1..].concat()].concat();
                false_ones.push(with(flipped(&sent[j], sent[j].len() - 9)));
                // An entry of round 1 is signed under the name of the description alone, so only its party sees it.
                if r > 1 || j == 1 {
                    false_ones.push(with(other[j].clone()));
                }
            }
            let whole = sent.concat().len();
            assert_eq!(parties[1].run.as_ref().unwrap().reply_len(), whole);
            for b in &false_ones {
                let why = if b.len() == whole { Abort::Nobody } else { Abort::Malformed };
                assert_eq!(common::pieces::step(&mut parties[1], b, 1).err(), Some(why), "round {r}");
                assert!(parties[1].run.is_some() && parties[1].disk.marks.len() == r);
            }
            replies.push(relay.round(&sent).unwrap());
            sent = parties.iter_mut().map(|p| common::pieces::step(p, &replies[r - 1], 1).unwrap()).collect();
            let reply = other.concat();
            other = twin.iter_mut().map(|p| common::pieces::step(p, &reply, 1).unwrap()).collect();
        }
        let (k, public) = (keys(row, 0), relay.finish(&sent).unwrap());
        assert!(public.signatures == k.signatures && parties[1].disk.store == k.disks[1].store);
    }
}
/// The relay drops a late entry, one of another place and one of a false length, names nobody, and goes on.
#[test]
fn the_relay_names_nobody_for_a_late_entry_and_goes_on() {
    let (mut parties, mut sent, _) = played(204, 1);
    let (mut relay, mut late) = (Relay::new(&parties[0].description).unwrap(), vec![Vec::new(); 5]);
    for r in 1..9 {
        assert!(!relay.takes(0, &sent[0]) && !relay.takes(6, &sent[4]) && !relay.takes(u16::MAX, &sent[4]));
        for j in 0..5 {
            let long = [&sent[j][..], &[0]].concat();
            assert!(relay.takes(j as u16 + 1, &sent[j]));
            for entry in [&late[j], &sent[(j + 1) % 5], &long, &sent[j][1..].to_vec(), &flipped(&sent[j], 9)]
            {
                assert!(!relay.takes(j as u16 + 1, entry), "round {r}");
                let mut list = sent.clone();
                list[j] = entry.clone();
                let got = if r < 8 { relay.round(&list).err() } else { relay.finish(&list).err() };
                assert_eq!(got, Some(Abort::Nobody), "round {r}");
            }
        }
        if r == 8 {
            break;
        }
        let reply = relay.round(&sent).unwrap();
        let next = parties.iter_mut().map(|p| common::pieces::step(p, &reply, 1).unwrap()).collect();
        late = std::mem::replace(&mut sent, next);
    }
    assert!(relay.finish(&sent).is_ok_and(|p| p.record == keys(204, 0).record));
}
/// A run whose memory slips ends in a fault before a false coin or opening leaves, and writes no mark for it.
#[test]
fn a_false_own_coin_or_opening_does_not_leave() {
    for (which, r) in [(0, 3), (1, 6), (3, 6)] {
        for slips in [false, true] {
            let (mut parties, sent, _) = played(204, r);
            let (p, b) = (&mut parties[3], &sent);
            if slips {
                probe::slip(p.run.as_mut().unwrap(), which);
            }
            let marks = p.disk.marks.len();
            assert_eq!(
                common::pieces::step(p, &b.concat(), 1).err(),
                slips.then_some(Abort::Fault),
                "{which}"
            );
            assert_eq!((p.run.is_none(), p.disk.marks.len() == marks), (slips, slips));
        }
    }
}
/// A fault in a value under the guard ends the run at its next step, whatever the reply holds.
#[test]
fn a_fault_in_a_run_that_waits_is_seen() {
    for (r, cut) in (1..8).flat_map(|r| [(r, 0), (r, 1)]) {
        for which in 3..24 {
            let (mut parties, sent, _) = played(203, r);
            if which < 23 {
                probe::slip(parties[0].run.as_mut().unwrap(), which);
            }
            let due = if which < 23 { Some(Abort::Fault) } else { (cut == 1).then_some(Abort::Malformed) };
            assert_eq!(
                common::pieces::step(&mut parties[0], &sent.concat()[cut..], 1).err(),
                due,
                "{which} {r}"
            );
        }
    }
    // The same while it waits for the sample of its check, with tallies that cover it and with none.
    for (which, whole) in (3..24).flat_map(|w| [(w, true), (w, false)]) {
        let (mut parties, sent, _) = played(203, 7);
        let Ok(Next::Check(mut s)) = parties[0].run.take().unwrap().reply(&sent.concat()) else {
            panic!("a check")
        };
        let tallies = if whole { vec![s.part(0, s.samples())] } else { Vec::new() };
        if which < 23 {
            probe::slip_search(&mut s, which);
        }
        let due = if which < 23 { Some(Abort::Fault) } else { (!whole).then_some(Abort::Refused) };
        assert_eq!(s.finish(tallies).err(), due, "{which} {whole}");
    }
}
/// The least of two signed false coins or openings is named, and the relay then takes the true list. A party tests
/// the own body before it reads a reply, so a slip there is a fault whatever the reply holds.
#[test]
fn the_own_place_is_tested_first() {
    let step = |p: &mut Holder, b: &[Vec<u8>]| common::pieces::step(p, &b.concat(), 1);
    for r in [4, 7] {
        for liars in [&[][..], &[4], &[2, 4]] {
            let (mut parties, mut sent, replies) = played(204, r);
            let mut relay = Relay::new(&parties[0].description).unwrap();
            (1..r).for_each(|a| assert!(relay.round(&played(204, a).1).is_ok()));
            let truth = sent.clone();
            for &j in liars {
                let (p, x) = (&mut parties[usize::from(j) - 1], &mut sent[usize::from(j) - 1]);
                *x = probe::entry(&p.seed, &p.description, &replies, &flipped(&x[..x.len() - SIG], 0));
                probe::slip(p.run.as_mut().unwrap(), 2);
            }
            let named = liars.first().map(|&j| Abort::Party(j));
            assert_eq!(relay.round(&sent).err(), named);
            assert!(liars.is_empty() || relay.round(&truth).is_ok());
            for (i, p) in (1..).zip(parties.iter_mut()) {
                let why = if liars.contains(&i) { Some(Abort::Fault) } else { named };
                assert_eq!(step(p, &sent).err(), why, "{r} {i}");
            }
        }
    }
    for (which, r) in [(2, 4), (2, 7), (3, 7)] {
        for unsigned in [false, true] {
            let (mut parties, mut sent, _) = played(204, r);
            *sent[0].last_mut().unwrap() ^= u8::from(unsigned);
            assert_eq!(step(&mut parties[2], &sent).err(), unsigned.then_some(Abort::Nobody));
            probe::slip(parties[3].run.as_mut().unwrap(), which);
            assert_eq!(step(&mut parties[3], &sent).err(), Some(Abort::Fault), "{which} {r}");
        }
    }
}
