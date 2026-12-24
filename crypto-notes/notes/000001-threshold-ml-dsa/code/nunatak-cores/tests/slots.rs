//! Slots and turns: refusals beside twins, on real batches.
#[allow(dead_code)]
mod common;

use common::{Fail, World};
use harness::meter::Silence;
use harness::seed::Seeds;
use harness::{Meter, meter::Hop};
use nunatak_cores::coordinator::Turn;
use nunatak_cores::items::Order;
use nunatak_cores::key::Group;
use nunatak_cores::layout::Layout;
use nunatak_cores::party::{APPROVED, ENTRY, REPLY};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Approval, Coordinator, rule};
use seed_engine::keys::{Long, Terms, sets};

fn world(p: &Profile) -> World {
    let mut w = World::dealt(p, Long::Aes, Seeds::Fixed("slots"));
    w.take_turn(0);
    w
}

#[test]
fn a_false_top_in_each_slot_fails_the_tags() {
    let p = Profile::packed(Form::Coarse, 2, 3).unwrap();
    for place in (0..3).map(|s| p.runs(512, s)[0].0) {
        let play = |rules, flip: u8| {
            let (mut w, mut m) = (world(&p), Meter::new(7));
            w.parties.iter_mut().for_each(|x| x.leave_out(rules));
            m.tamper(move |hop: Hop, mut b| {
                if hop.from_party && hop.party == 4 && [768, 2240, 4576].contains(&b.len()) {
                    let at = b.len() - 768 + place / 8;
                    b[at] ^= flip << (place % 8);
                }
                Some(b)
            });
            (w.sign(&mut m, b"", b"m", 16).err(), w.coordinator.counts.released)
        };
        assert_eq!(play(0, 0).0, None);
        assert_eq!(play(0, 1), (Some(Fail::Party(4, Silence::Aborted(Abort::Test))), 0));
        assert!(play(rule::TAGS, 1).1 > 0, "without tags a release follows");
    }
}

#[test]
fn a_share_needs_the_slots_and_a_batch_all_holders() {
    let (p, terms) = (Profile::packed(Form::Exact, 2, 3).unwrap(), common::terms);
    let (t, record) = (terms(&p, Long::Aes), common::record::Record::dealt(p.n));
    // The owner deals on the terms of the profile, so that the holder refuses.
    let with = |other: Terms| {
        let keys = record.deal(&other, &[3; 64]);
        common::deal::deal_on(&p, (&t, &keys[0].name), (&keys, &record), &[1; 32], &[2; 64]).err()
    };
    assert_eq!(
        [with(t), with(Terms { slots: 2, ..t }), with(Terms { slots: 1, ..t })],
        [None, Some(Abort::Order), Some(Abort::Order)]
    );
    let order = Order { signers: 7, approvers: 0, attempts: vec![vec![None; 4]] };
    let plan = |preparers| Layout::new(&p, &t, preparers, &order).is_ok();
    assert!(plan(127) && !plan(63) && !plan(31));
}

#[test]
fn matrices_keep_their_rank_and_slots_cut_each_item() {
    for (f, stages) in [2, 3, 4, 8].map(|f| [1, 3, 6].map(|s| (f, s))).concat() {
        let p = Profile::packed(Form::Coarse, f, stages).unwrap();
        for places in [1280, p.block()] {
            let mut seen = vec![0; places];
            (0..p.slots).flat_map(|s| p.runs(places, s)).for_each(|(at, len)| {
                assert!(len > 0);
                seen[at..at + len].iter_mut().for_each(|x| *x += 1);
            });
            assert!(seen.iter().all(|&x| x == 1));
        }
        let (chain, q) = (p.chain(), mldsa::Q as i64);
        let rank = |gone: u32| {
            let mut m: Vec<Vec<i64>> =
                chain.matrix().0.iter().map(|r| r.iter().map(|&x| x as i64).collect()).collect();
            let mut rank = 0;
            for c in (0..chain.summands).filter(|c| gone >> c & 1 == 0) {
                let Some(at) = (rank..m.len()).find(|&r| m[r][c] != 0) else { continue };
                m.swap(rank, at);
                for r in rank + 1..m.len() {
                    let (a, b) = (m[rank][c], m[r][c]);
                    m[r] = (0..chain.summands).map(|k| (a * m[r][k] - b * m[rank][k]) % q).collect();
                }
                rank += 1;
            }
            rank
        };
        let least = |count| sets(chain.summands, count, 0).into_iter().map(rank).min().unwrap();
        assert!(least(f) == chain.lines.len() && least(f + 1) < chain.lines.len() && chain.summands <= 2 * f);
    }
}

#[test]
fn plans_stand_at_nine_of_twenty_five() {
    for form in [Form::Exact, Form::Coarse] {
        let p = Profile::packed(form, 8, 3).unwrap();
        let order = Order { signers: 511, approvers: 0, attempts: vec![vec![None; 4]; 2] };
        let (_, plan) = Layout::new(&p, &common::terms(&p, Long::Aes), (1 << 25) - 1, &order).unwrap();
        assert!((28..36).contains(&plan.rounds()), "{}", plan.rounds());
    }
}

#[test]
fn signers_in_turns_need_each_approval() {
    let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap().approved_by(1).unwrap();
    let (mut w, mut m) = (world(&p), Meter::new(3));
    for turn in 0..3 {
        w.take_turn(turn);
        w.sign(&mut m, b"", b"earlier", 8).unwrap();
    }
    w.batch(&mut m, 4).unwrap();
    let [this, other] = [b"m", b"n"].map(|x| Approval::new(w.parties[0].group(), b"", x).unwrap());
    let Ok(Turn::Ask(asked)) = w.coordinator.begin(b"", b"m") else { panic!("the approver is asked") };
    let (approver, signer) = (1, w.signers[0]);
    assert_eq!(w.parties[signer].approve(&this, &asked), Err(Abort::Order));
    let macs = [&this, &other].map(|a| w.parties[approver].approve(a, &asked).unwrap());
    let Ok(Turn::Send(good)) = w.coordinator.approved(&macs[..1]) else { panic!("entries") };
    let at = good[0].len() - 2 * ENTRY - 32;
    assert_eq!(good[0][at], APPROVED);
    let with = |mac: &[u8]| [&good[0][..at + ENTRY], mac, &good[0][at + ENTRY + 32..]].concat();
    let party = &mut w.parties[signer];
    // No MAC, one on another message, one toward the other signer, and one for another batch.
    assert_eq!(party.sign(&this, &good[0][at + ENTRY + 32..]), Err(Abort::Order));
    assert_eq!(party.sign(&this, &with(&macs[1][..32])), Err(Abort::Test));
    assert_eq!(party.sign(&this, &with(&macs[0][32..])), Err(Abort::Test));
    let old = w.parties[approver].approve(&this, &[&[9; 64], &asked[64..]].concat()).unwrap();
    let party = &mut w.parties[signer];
    assert_eq!(party.sign(&this, &with(&old[..32])), Err(Abort::Test));
    assert_eq!(party.sign(&other, &good[0]), Err(Abort::Test));
    party.leave_out(rule::APPROVALS);
    assert!(
        party.sign(&other, &good[0][at + ENTRY + 32..]).is_ok(),
        "without the rule it signs another message"
    );
    assert!(w.parties[w.signers[1]].sign(&this, &good[1]).is_ok());
}

/// Two approvers among five holders: the world after two batches, the approval, the question, both answers.
fn asked_twice() -> (World, Approval, Vec<u8>, Vec<Vec<u8>>) {
    let p = Profile::row(Form::Coarse, 2, 5, 3).unwrap().approved_by(2).unwrap();
    let (mut w, mut m) = (world(&p), Meter::new(5));
    w.batch(&mut m, 2).unwrap();
    w.batch(&mut m, 2).unwrap();
    let this = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let Ok(Turn::Ask(asked)) = w.coordinator.begin(b"", b"m") else { panic!("the approvers are asked") };
    let macs = [3, 4].map(|a| w.parties[a].approve(&this, &asked).unwrap()).to_vec();
    (w, this, asked, macs)
}

#[test]
fn each_of_two_approvals_is_tested() {
    for bent in [None, Some(0), Some(1)] {
        let (mut w, this, _, mut macs) = asked_twice();
        bent.into_iter().for_each(|a| macs[a][0] ^= 1);
        let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
        assert_eq!(w.parties[0].sign(&this, &entries[0]).err(), bent.map(|_| Abort::Test));
    }
}

#[test]
fn a_profile_with_no_approvers_takes_no_approval() {
    let mut w = world(&Profile::row(Form::Coarse, 1, 3, 3).unwrap());
    w.batch(&mut Meter::new(3), 1).unwrap();
    let this = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    let Ok(Turn::Send(entries)) = w.coordinator.begin(b"", b"m") else { panic!("entries") };
    let asked = [&[0; 64][..], &6u32.to_le_bytes()].concat();
    assert_eq!(w.parties[0].approve(&this, &asked), Err(Abort::Order));
    let approved = [&[APPROVED], &entries[0][1..ENTRY]].concat();
    assert_eq!(w.parties[1].sign(&this, &approved), Err(Abort::Malformed));
    assert!(w.parties[1].sign(&this, &entries[0]).is_ok());
}

/// A signer approves for another set, and its own MAC comes back to it in the place of the approver's.
#[test]
fn a_reflected_approval_fails() {
    let (mut w, this, asked, macs) = asked_twice();
    let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
    let own = w.parties[0].approve(&this, &[&asked[..64], &0b11010u32.to_le_bytes()].concat()).unwrap();
    let reflected = [&entries[0][..ENTRY], &own[32..64], &entries[0][ENTRY + 32..]].concat();
    assert_eq!(w.parties[0].sign(&this, &reflected), Err(Abort::Test));
    assert!(w.parties[0].sign(&this, &entries[0]).is_ok());
}

/// MACs on a second approved message do not rebind an attempt that has started.
#[test]
fn a_started_attempt_keeps_its_message() {
    for second in [true, false] {
        let (mut w, this, asked, macs) = asked_twice();
        let other = Approval::new(w.parties[0].group(), b"", b"n").unwrap();
        let late = [3, 4].map(|a| w.parties[a].approve(&other, &asked).unwrap()[..32].to_vec()).concat();
        let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
        assert!(w.parties[0].sign(&this, &entries[0]).is_ok());
        assert!(w.parties[0].sign(&other, &[&entries[0][..ENTRY], &late].concat()).is_ok());
        let reply = [&[REPLY], &entries[0][1..ENTRY], &[0; 768][..]].concat();
        let got = w.parties[0].sign(if second { &other } else { &this }, &reply);
        assert_eq!(got.err(), second.then_some(Abort::Order));
    }
}

#[test]
fn an_approval_serves_its_batch_until_it_is_taken_back() {
    let (mut w, this, asked, macs) = asked_twice();
    let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
    let (approved, start) = entries[0].split_at(ENTRY + 64);
    let second = [&start[..ENTRY - 1], &[1]].concat();
    assert!(w.parties[0].sign(&this, approved).is_ok());
    w.parties[0].withdraw();
    assert_eq!(w.parties[0].sign(&this, start), Err(Abort::Order));
    assert!(w.parties[0].sign(&this, &entries[0]).is_ok() && w.parties[0].sign(&this, &second).is_ok());
    // The coordinator spends the first batch, and its Start on the other batch comes with no MACs.
    let other = loop {
        let _ = w.coordinator.round(&[]);
        let Ok(Turn::Ask(next)) = w.coordinator.resume() else { panic!("it asks again after an error") };
        if next != asked {
            break next;
        }
        w.coordinator.approved(&macs).unwrap();
    };
    let bare = [&[0], &other[..8], &[0]].concat();
    assert_eq!(w.parties[0].sign(&this, &bare), Err(Abort::Order));
    let macs = [3, 4].map(|a| w.parties[a].approve(&this, &other).unwrap());
    let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
    assert!(w.parties[0].sign(&this, &entries[0]).is_ok());
}

#[test]
fn an_approver_tests_the_key_and_the_set() {
    let (w, this, asked, _) = asked_twice();
    let foreign = |at: usize| {
        let mut group = w.parties[0].group().encode();
        group[at] ^= 1;
        Approval::new(&Group::decode(&group).unwrap(), b"", b"m").unwrap()
    };
    let ask =
        |a: &Approval, set: u32| w.parties[3].approve(a, &[&asked[..64], &set.to_le_bytes()].concat()).err();
    let order = Some(Abort::Order);
    assert_eq!([ask(&this, 7), ask(&foreign(68), 7), ask(&foreign(132), 7)], [None, order, order]);
    assert_eq!([ask(&this, 3), ask(&this, 23), ask(&this, 35), ask(&this, 11)], [order; 4]);
}

/// Two sets of signers share a holder, and sign side by side.
#[test]
fn approvals_of_two_sets_stand_side_by_side() {
    let p = Profile::row(Form::Coarse, 1, 3, 3).unwrap().approved_by(1).unwrap();
    let (mut w, mut m, mut later) = (world(&p), Meter::new(3), Vec::new());
    let this = Approval::new(w.parties[0].group(), b"", b"m").unwrap();
    for (turn, approver, rank) in [(0, 2, 1), (1, 0, 0)] {
        w.take_turn(turn);
        w.batch(&mut m, 2).unwrap();
        let Ok(Turn::Ask(asked)) = w.coordinator.begin(b"", b"m") else { panic!("the approver is asked") };
        let macs = [w.parties[approver].approve(&this, &asked).unwrap()];
        let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
        assert!(w.parties[1].sign(&this, &entries[rank]).is_ok());
        later.push([&[0], &asked[..8], &[1]].concat());
    }
    assert!(later.iter().all(|start| w.parties[1].sign(&this, start).is_ok()));
}

#[test]
fn a_false_approval_costs_one_attempt() {
    let (mut w, this, asked, mut macs) = asked_twice();
    w.batch(&mut Meter::new(5), 24).unwrap();
    let ready = w.coordinator.ready();
    macs[0][0] ^= 1;
    let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
    assert_eq!(w.parties[0].sign(&this, &entries[0]), Err(Abort::Test));
    assert!(w.coordinator.round(&[]).is_err());
    let turn = w.coordinator.resume().unwrap();
    assert!(matches!(&turn, Turn::Ask(again) if *again == asked) && w.coordinator.ready() == ready - 1);
    assert!(w.go_on(&mut Meter::new(5), turn, b"", b"m").is_ok());
}

#[test]
fn a_kind_above_approved_is_refused() {
    let (mut w, this, _, macs) = asked_twice();
    let Ok(Turn::Send(entries)) = w.coordinator.approved(&macs) else { panic!("entries") };
    let next = [&[APPROVED + 1], &entries[0][1..ENTRY]].concat();
    assert_eq!(w.parties[0].sign(&this, &next), Err(Abort::Malformed));
    assert!(w.parties[0].sign(&this, &entries[0]).is_ok());
}

#[test]
fn a_coordinator_needs_the_approvers_of_the_profile() {
    let (w, ..) = asked_twice();
    let with = |set| Coordinator::new(w.parties[0].group(), &w.terms, &w.setup, 7, 31, set).is_ok();
    assert_eq!([with(24), with(0), with(8), with(12), with(40)], [true, false, false, false, false]);
}

#[test]
fn requests_name_the_approvers() {
    let p = Profile::row(Form::Coarse, 1, 4, 3).unwrap().approved_by(1).unwrap();
    let with = |approvers| {
        Order::decode(&p, &Order { signers: 3, approvers, attempts: vec![vec![None; 4]] }.encode()).err()
    };
    let (order, form) = (Some(Abort::Order), Some(Abort::Malformed));
    assert_eq!(
        [with(4), with(8), with(2), with(12), with(16), with(0)],
        [None, None, order, order, order, form]
    );
    assert!(p.approved_by(2).is_some() && p.approved_by(3).is_none());
}
