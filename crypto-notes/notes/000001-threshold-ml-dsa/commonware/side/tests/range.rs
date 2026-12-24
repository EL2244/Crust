//! Range keys as the signer: calm, silent, lying and restarting members, and coordinators that deviate.
#![allow(clippy::type_complexity)]

mod common;

use chain_core::list;
use chain_side::mocks::IdealRoot;
use chain_side::range::twin::{ALWAYS, ASKED, SKEWED, Twin};
use chain_side::range::{ENTRY, OWN, blank, enrolment, group, kind::*};
use chain_side::signer::Voter;
use chain_side::wire::{Form, Message};
use chain_side::{Config, Ranges, card};
use common::{Fault, child};
use harness::stock::assert_verifies;
use mldsa::Set;
use range_keys::deal::{DEAL as SEAL, close_header, form_lots, parcel_len};
use range_keys::keygen::{COMPLAINT, card_of_join_len, hello};
use range_keys::shape::{DEGREE_TESTS, EK_LEN, ONCE_LEN, SEED, SEED_LEN, TAG_LEN};
use range_keys::wire::{get_values, put_values};
use range_keys::{Group, Identity, Shape, label};
use std::{cell::RefCell, collections::BTreeSet, rc::Rc};

/// With the variable RANGE_TWIN set, each test also compares the module with a second form of it.
type World = Paired<ASKED>;
type Paired<const MODE: u8> = common::World<IdealRoot, Twin<MODE>>;

fn config() -> Config {
    let ranges = Ranges { shift: 12, keys: 3, spares: (6, 3), pace: 100_000 };
    Config { slots: 32, window: 10, wait: 300, root_wait: 300, ranges, ..Config::default() }
}

fn with(n: usize, faulty: &[usize], fault: impl Fn() -> Fault) -> World {
    let mut world = World::plain(n, config(), 1);
    world.faults = faulty.iter().map(|i| (*i, fault())).collect();
    world
}

/// Whether each of these heights with an honest coordinator is signed.
fn all_own(world: &World, from: u64, to: u64) -> bool {
    let first = world.first();
    let honest = |h: &u64| !world.faults.contains_key(&card::coordinator(world.n, *h));
    let missed: Vec<u64> = (from..=to).filter(honest).filter(|h| !first.contains_key(h)).collect();
    println!("missed {missed:?}");
    missed.is_empty()
}

fn lags(world: &World, from: u64, to: u64) -> Vec<u64> {
    let mut lags: Vec<u64> =
        world.first().range(from..=to).map(|(h, s)| s.at - world.final_at[*h as usize]).collect();
    lags.sort_unstable();
    lags
}

/// The most keys of one coordinator for one generation.
fn most_keys(world: &World) -> usize {
    let mut count = std::collections::BTreeMap::new();
    for (_, card, _) in
        world.cards.iter().filter(|((_, form), _)| *form == Form::Vouched).map(|(_, card)| card)
    {
        *count.entry(card[..card::TERMS].to_vec()).or_insert(0) += 1;
    }
    count.into_values().max().unwrap()
}

fn piece(coordinator: u64, serial: u64, kind: u64, about: u64, body: Vec<u8>) -> Message {
    Message::Piece { coordinator, serial, kind, about, total: body.len() as u64, offset: 0, body }
}

/// Lets blocks pass, and calls `act` each 10 ms.
fn each_moment<const MODE: u8>(
    world: &mut Paired<MODE>,
    blocks: u64,
    mut act: impl FnMut(&mut Paired<MODE>),
) {
    let block = std::mem::replace(&mut world.block, 10);
    for _ in 0..blocks {
        world.run(1);
        for _ in 1..block / 10 {
            act(world);
            world.wait(10);
        }
    }
    world.block = block;
}

/// Changes the body of each piece of these kinds from a time on.
fn change(kinds: &'static [u64], from: u64, how: fn(usize, &mut [u8]) -> bool) -> Fault {
    Box::new(move |now, to, message| match message {
        Message::Piece { coordinator, serial, kind, about, total, offset, mut body }
            if now >= from && kinds.contains(&kind) =>
        {
            how(to, &mut body).then_some(Message::Piece {
                coordinator,
                serial,
                kind,
                about,
                total,
                offset,
                body,
            })
        }
        message => Some(message),
    })
}

fn flip(_: usize, body: &mut [u8]) -> bool {
    body.iter_mut().step_by(40).for_each(|byte| *byte ^= 1);
    true
}

#[test]
fn each_final_header_is_signed_in_three_delays_across_generations() {
    for n in [4, 7] {
        let mut world = World::rooted(n, Config { endorse: true, ..config() }, 2);
        let (ready, end) = (12 * n as u64 + 12, 72 * n as u64);
        world.run(end);
        world.wait(500);
        world.assert_true();
        assert!(all_own(&world, ready, end));
        let lags = lags(&world, ready, end);
        assert_eq!(lags[lags.len() / 2], 150);
        assert!(world.keys() <= 4 * n, "{} keys", world.keys());

        let signed = world.first()[&(end - 1)].clone();
        let (committee, domain) = (world.parties[0].voters().committee(), world.domain());
        let (_, card, vouches) = &world.cards[&(signed.card, Form::Vouched)];
        assert!(card::shared(committee, &domain, card, vouches));
        assert!(!card::vouched(committee, &domain, 0, card, vouches));
        assert!(!card::shared(committee, &domain, card, &vouches[..vouches.len() - 3309]));
        assert!(!card::shared(committee, &[0; 48], card, vouches));
        let named = card::Card { signers: vec![0], ..card::Card::decode(card).unwrap() }.encode().unwrap();
        let body = card::statement(card::VOUCH, &card::digest(&named));
        let by: Vec<usize> = (0..=(n - 1) / 3).collect();
        let signatures = by.iter().map(|i| Voter::sign(&world.parties[*i], &body).unwrap());
        let listed = signatures.fold(list::encode_head(n, &by).unwrap(), |all, one| [all, one].concat());
        assert!(!card::shared(committee, &domain, &named, &listed));
        assert!(card::endorsed(committee, &domain, card, &world.cards[&(signed.card, Form::Endorsed)].2));
        assert!(card::rooted(
            world.root_key.as_ref().unwrap(),
            card,
            &world.cards[&(signed.card, Form::Rooted)].2
        ));
        assert!(card::signed(32, card, &world.chain[end as usize - 1], &signed.signature));
        let key = card::Card::decode(card).unwrap().key;
        assert_verifies(&key, b"", &card::on_header(&signed.header), &signed.signature);
    }
}

#[test]
fn f_silent_members_cost_no_key() {
    for stop in [0, 14_000] {
        // On this seed no attempt in the window misses by chance.
        let mut world = World::plain(7, config(), 2);
        let silent = || -> Fault { Box::new(move |now, _, message| (now < stop).then_some(message)) };
        world.faults = [(1, silent()), (4, silent())].into();
        world.run(230);
        world.wait(1000);
        assert!(all_own(&world, 100, 230));
        assert_eq!(lags(&world, 140, 160).last(), Some(&150));
        assert_eq!(most_keys(&world), 1);
    }
}

#[test]
fn false_tags_shares_and_responses_cost_a_repair_and_no_key() {
    for kinds in [&[TAG][..], &[SHARE, STATE], &[RESPONSE], &[TAG, SHARE, STATE, RESPONSE]] {
        let mut world = with(7, &[1, 4], || change(kinds, 0, flip));
        world.run(160);
        world.wait(1500);
        world.assert_true();
        assert!(all_own(&world, 100, 160), "{kinds:?}");
        let lags = lags(&world, 140, 160);
        assert!(lags[lags.len() / 2] <= 200, "{kinds:?} {lags:?}");
        assert!(world.keys() <= 14);
    }
}

#[test]
fn dealers_that_withhold_or_spoil_parcels_are_repaired_or_left_out() {
    let withheld = |to: usize, _: &mut [u8]| to.is_multiple_of(2);
    let cases: [(&[u64], fn(usize, &mut [u8]) -> bool); 7] = [
        (&[PARCEL, SUPPLY], |_, _| false),
        (&[PARCEL], withheld),
        (&[PARCEL], flip),
        (&[PARCEL, SUPPLY], withheld),
        (&[REPLY + DEAL], flip),
        (&[REPLY + ENROL, REPLY + HELLO, REPLY + JOIN], flip),
        (&[REPLY + FRONTS, REPLY + COUNT, REPLY + SPARES, REPLY + PLAN, REPLY + OPEN, REPLY + VOUCH], flip),
    ];
    for (kinds, how) in cases {
        let mut world = with(7, &[1, 4], || change(kinds, 0, how));
        world.run(150);
        world.wait(1500);
        assert!(all_own(&world, 120, 150), "{kinds:?}");
    }
}

/// Members 1 and 4 report all parcels as missing and fall silent, with or without having joined.
#[test]
fn false_reports_of_missing_parcels_leave_no_honest_dealer_out() {
    for joins in [true, false] {
        let lie = || -> Fault {
            Box::new(move |_, _, message| match message {
                Message::Piece { coordinator, serial, kind, .. }
                    if kind == REPLY + DEAL || kind == REPLY + JOIN && !joins =>
                {
                    let (total, body) = (7, (0..7).collect());
                    Some(Message::Piece { coordinator, serial, kind: LACK, about: 0, total, offset: 0, body })
                }
                Message::Piece { kind, .. } if kind <= REPLY || kind > REPLY + JOIN => None,
                message => Some(message),
            })
        };
        let mut world = with(7, &[1, 4], lie);
        // The report is sent again until the coordinator waits for verdicts.
        for _ in 0..150 {
            world.run(1);
            for (coordinator, serial) in world.sessions.clone() {
                let (total, body) = (7, (0..7).collect());
                let lack =
                    Message::Piece { coordinator, serial, kind: LACK, about: 0, total, offset: 0, body };
                world.inject(1, coordinator as usize, &lack);
            }
        }
        world.wait(1500);
        assert!(all_own(&world, 125, 150), "{joins}");
        let count = |wanted: u64| world.seen.iter().filter(|(_, _, kind)| *kind == wanted).count();
        assert_eq!(count(FETCH) > 0, joins);
        assert!(count(FETCH) <= 2 * 2 * count(ENROL) / 6);
    }
}

/// Member 4 enrols a key of its choice under its vote key, beside a silent member.
#[test]
fn keys_of_zeros_blanks_and_copies_spoil_no_list() {
    let cases: [fn(&card::Terms, u64) -> Vec<u8>; 3] = [
        |_, _| vec![0; 1952],
        |terms, serial| blank(terms, serial, 1),
        |terms, serial| blank(terms, serial, 4),
    ];
    for chosen in cases {
        let mut world = with(7, &[1], || Box::new(|_, _, _| None));
        let (party, domain) = (world.parties[4].clone(), world.domain());
        let lie = move |_, _, message| match message {
            Message::Piece { coordinator, serial, kind, body, .. } if kind == REPLY + ENROL => {
                let terms =
                    |generation| card::Terms { domain, coordinator: coordinator as usize, generation };
                let signed = |g: &u64| {
                    Voter::verify(
                        &party,
                        4,
                        &enrolment(&terms(*g), serial, &body[..1952]),
                        &body[1952..1952 + 3309],
                    )
                };
                let terms = terms((0..3).find(signed).unwrap());
                let key = chosen(&terms, serial);
                let signature = Voter::sign(&party, &enrolment(&terms, serial, &key)).unwrap();
                Some(piece(coordinator, serial, kind, 0, [&key, &signature, &body[1952 + 3309..]].concat()))
            }
            message => Some(message),
        };
        world.faults.insert(4, Box::new(lie));
        world.run(140);
        world.wait(1000);
        assert!(all_own(&world, 110, 140));
    }
    let terms = card::Terms { domain: [1; 48], coordinator: 0, generation: 0 };
    let listed =
        group(&[1; 32], &terms, 5, &[Some(vec![7; 1952]), Some(vec![7; 1952]), None, Some(vec![0; 1952])])
            .unwrap();
    assert_eq!((listed.list().key(2), listed.list().key(4)), (&blank(&terms, 5, 1)[..], &[0; 1952][..]));
}

#[test]
fn a_key_of_another_length_counts_as_absent() {
    let terms = card::Terms { domain: [1; 48], coordinator: 0, generation: 0 };
    let double = [[7; 1952], [8; 1952]].concat();
    for (second, third) in [(&double[..], &[][..]), (&double[..1951], &double[..1953])] {
        let keys = [Some(vec![5; 1952]), Some(second.to_vec()), Some(third.to_vec()), Some(vec![6; 1952])];
        let listed = group(&[1; 32], &terms, 5, &keys).unwrap();
        let expected = [vec![5; 1952], blank(&terms, 5, 1), blank(&terms, 5, 2), vec![6; 1952]];
        assert!((1..=4).all(|party| listed.list().key(party) == expected[usize::from(party) - 1]));
    }
}

/// Member 1 reads the entry of member 3 on the link, enrols that key itself, and falls silent.
#[test]
fn a_copied_session_key_puts_nobody_out() {
    let read = std::rc::Rc::new(std::cell::RefCell::new(None));
    let seen = read.clone();
    let mut world = with(4, &[1], || Box::new(|_, _, _| None));
    let note = move |_, _, message| {
        if let Message::Piece { coordinator: 0, serial, kind, body, .. } = &message
            && *kind == REPLY + ENROL
        {
            *seen.borrow_mut() = Some((*serial, body.clone()));
        }
        Some(message)
    };
    world.faults.insert(3, Box::new(note));
    world.wait(60);
    let (serial, mut entry): (u64, Vec<u8>) = read.take().unwrap();
    let terms = card::Terms { domain: world.domain(), coordinator: 0, generation: 0 };
    let vote = Voter::sign(&world.parties[1], &enrolment(&terms, serial, &entry[..1952])).unwrap();
    entry[1952..1952 + 3309].copy_from_slice(&vote);
    world.inject(1, 0, &piece(0, serial, REPLY + ENROL, 0, entry));
    world.wait(2500);
    world.run(5);
    world.wait(500);
    assert!(world.first().contains_key(&4));
}

/// Member 1 takes part up to a round, and sends one byte as a reply of each kind at each moment.
#[test]
fn stray_replies_count_for_nothing() {
    for last in [ENROL, OPEN] {
        let cut = || -> Fault {
            Box::new(move |_, _, message| match message {
                Message::Piece { kind, .. } if kind == PARCEL || (REPLY..=REPLY + last).contains(&kind) => {
                    Some(message)
                }
                _ => None,
            })
        };
        let mut world = with(4, &[1], cut);
        world.slow = vec![30; 4];
        each_moment(&mut world, 130, |world| {
            for (coordinator, serial) in world.sessions.clone() {
                for kind in [REPLY + last, REPLY + VOUCH, SHARE, RESPONSE, STATE] {
                    world.inject(1, coordinator as usize, &piece(coordinator, serial, kind, 0, vec![1]));
                }
            }
        });
        assert!(all_own(&world, 110, 125), "{last}");
        assert_eq!(lags(&world, 110, 125).last(), Some(&150));
        assert!(last != ENROL || world.seen.iter().all(|(_, _, kind)| *kind != ASK));
    }
}

/// Member 1 never enrols and answers each round, so that a quorum seems to be there without member 3.
#[test]
fn replies_from_outside_a_session_close_no_round() {
    let mut world = with(4, &[1], || Box::new(|_, _, _| None));
    world.slow[3] = 1500;
    while world.keys() == 0 && world.now < 20_000 {
        let (serial, kinds) = (world.sessions.get(&0).copied().unwrap_or(0), REPLY + HELLO..REPLY + VOUCH);
        kinds.for_each(|kind| world.inject(1, 0, &piece(0, serial, kind, 0, vec![1])));
        world.wait(50);
    }
    world.wait(2000);
    world.run(5);
    world.wait(600);
    // Member 3 was at work when the first request came, and the repair brings it again.
    assert!(world.first().contains_key(&4));
}

/// Member 0 stops after the lists are shown, and the chain goes on.
#[test]
fn a_session_that_rests_ends_after_its_shifts() {
    let mut world =
        World::plain(4, Config { ranges: Ranges { shift: 1, ..config().ranges }, slots: 64, ..config() }, 23);
    (1..4).for_each(|i| drop(world.faults.insert(i, change(&[ENROL], 0, |_, _| false))));
    world.wait(200);
    world.nodes[0] = None;
    let runs = |world: &World| world.nodes[2].as_ref().unwrap().load().0;
    world.run(63);
    let before = runs(&world);
    world.run(3);
    assert_eq!(runs(&world), before - 1);
}

/// Member 1 has no share, and sends a false vouch once the card is out.
#[test]
fn a_false_vouch_makes_no_holder() {
    let mut world = with(4, &[1], || Box::new(|_, _, _| None));
    world.wait(60);
    let serial = world.sessions[&0];
    while world.keys() == 0 {
        world.wait(10);
    }
    world.inject(1, 0, &piece(0, serial, REPLY + VOUCH, 0, vec![1; 3309]));
    world.run(30);
    assert!(world.seen.iter().all(|(_, _, kind)| *kind != ASK));
}

#[test]
fn shares_are_erased_at_the_end_of_their_life() {
    let mut world = World::plain(4, Config { life: 20_000, ..config() }, 22);
    world.wait(19_000);
    assert!(world.nodes.iter().flatten().all(|node| node.load().0 == 2));
    world.wait(5000);
    assert!(world.nodes.iter().flatten().all(|node| node.load().0 == 0));
}

/// Member 0 holds the request to vouch for member 3 back until just under a quarter of life.
#[test]
fn a_late_request_to_vouch_does_not_lengthen_the_life_of_a_share() {
    let mut world = World::plain(4, Config { life: 20_000, ..config() }, 22);
    let held = Rc::new(RefCell::new(Vec::new()));
    let (keep, mut first) = (held.clone(), None);
    let fault = move |_, to, message: Message| {
        let Message::Piece { coordinator: 0, serial, kind, .. } = message else { return Some(message) };
        if to == 3 && *first.get_or_insert(serial) != serial {
            return None;
        }
        if to == 3 && kind == VOUCH {
            keep.borrow_mut().push(message);
            return None;
        }
        Some(message)
    };
    world.faults.insert(0, Box::new(fault));
    world.wait(4_800);
    held.borrow().iter().for_each(|message| world.inject(0, 3, message));
    let runs = |world: &World| world.nodes[3].as_ref().unwrap().load().0;
    world.wait(1_200);
    assert_eq!(runs(&world), 1, "the session has ended, so this is the share");
    world.wait(14_200);
    assert_eq!(runs(&world), 0);
}

#[test]
fn shares_of_one_byte_bar_their_senders() {
    let short = || -> Fault {
        Box::new(|_, _, message| match message {
            Message::Piece { coordinator, serial, kind: kind @ (SHARE | RESPONSE), about, .. } => {
                Some(piece(coordinator, serial, kind, about, vec![1]))
            }
            message => Some(message),
        })
    };
    let mut world = with(7, &[1, 4], short);
    world.run(160);
    world.wait(1000);
    assert!(all_own(&world, 100, 160));
    let honest = world.first().into_iter().filter(|(h, _)| *h > 130 && h % 7 % 3 != 1);
    assert!(honest.map(|(h, signed)| signed.at - world.final_at[h as usize]).all(|lag| lag == 150));
    assert!([0, 2, 3, 5, 6].iter().all(|i| world.nodes[*i].as_ref().unwrap().barred() == [1, 4]));
}

/// Members 1 and 4 hold the round open, and report parcels of honest dealers as missing.
#[test]
fn dealers_that_answer_false_reports_stay() {
    let mut world = with(7, &[1, 4], || change(&[REPLY + FRONTS], 0, |_, _| false));
    let seen = |world: &World, wanted: u64| world.seen.iter().filter(|(_, _, kind)| *kind == wanted).count();
    let mut reported = false;
    while seen(&world, COUNT) == 0 {
        world.wait(10);
        if seen(&world, FRONTS) > 0 && !std::mem::replace(&mut reported, true) {
            world.wait(100);
            for (from, dealers) in [(1, vec![2, 3]), (4, vec![5, 6])] {
                world.inject(from, 0, &piece(0, world.sessions[&0], LACK, 0, dealers));
            }
        }
    }
    assert!(seen(&world, FETCH) == 4 && seen(&world, RELAY) >= 4 && seen(&world, LEAVE) == 0);
}

/// Member 1 repeats a true parcel to the coordinator, which nobody lacks.
#[test]
fn a_parcel_is_passed_on_only_to_a_member_that_lacks_it() {
    let kept = std::rc::Rc::new(std::cell::RefCell::new(None));
    let seen = kept.clone();
    let mut world = World::plain(4, Config { slots: 8, ..config() }, 13);
    let keep = move |_, to, message| {
        if let (3, Message::Piece { coordinator: 0, serial, kind: PARCEL, body, .. }) = (to, &message) {
            *seen.borrow_mut() = Some(piece(0, *serial, SUPPLY, 1 << 8 | 3, body.clone()));
        }
        Some(message)
    };
    world.faults.insert(1, Box::new(keep));
    world.slow[3] = 200;
    each_moment(&mut world, 30, |world| kept.borrow().iter().for_each(|supply| world.inject(1, 0, supply)));
    assert!(kept.borrow().is_some() && world.keys() > 0);
    assert!(world.seen.iter().all(|(_, _, kind)| *kind != RELAY));
}

/// Members 1 and 4 give no verdict or supply. In turn they report late a parcel of honest member 2, or of 4.
#[test]
fn late_reports_hold_a_round_for_a_bounded_time() {
    let mut took = Vec::new();
    for (reports, dealer) in [(false, 2), (true, 2), (true, 4)] {
        let mut world = with(7, &[1, 4], || change(&[REPLY + FRONTS, SUPPLY], 0, |_, _| false));
        let at = |world: &World, wanted: u64| {
            world.seen.iter().find(|(_, _, kind)| *kind == wanted).map(|seen| seen.0)
        };
        while at(&world, COUNT).is_none() {
            world.wait(10);
            let since = at(&world, FRONTS).map(|sent| (world.now - sent) / 10);
            for (from, _) in [(1, 55), (4, 120)].iter().filter(|(_, when)| reports && since == Some(*when)) {
                world.inject(*from, 0, &piece(0, world.sessions[&0], LACK, 0, vec![dealer]));
            }
            let nodes = world.nodes.iter().flatten();
            assert!(nodes.filter_map(|node| node.deadline()).all(|due| due + 10 >= world.now));
        }
        took.push(at(&world, COUNT).unwrap() - at(&world, FRONTS).unwrap());
    }
    assert!(took[0] < took[1] && took[1] <= took[0] + 700 && took[2] <= took[0] + 1000, "{took:?}");
}

/// Member 1 has no share, and sends a well-formed false one for each request.
#[test]
fn shares_are_read_from_the_chosen_members_alone() {
    let newest = std::rc::Rc::new(std::cell::Cell::new(None));
    let seen = newest.clone();
    let mut world = with(4, &[1], || Box::new(|_, _, _| None));
    let keep = move |_, _, message| {
        if let Message::Piece { serial, kind: READY, body, .. } = &message {
            seen.set(Some((*serial, u64::from(body[2]))));
        }
        Some(message)
    };
    world.faults.insert(0, Box::new(keep));
    each_moment(&mut world, 60, |world| {
        if let Some((serial, index)) = newest.get() {
            world.inject(1, 0, &piece(0, serial, SHARE, index, vec![0; 98]));
        }
    });
    assert!(world.first().contains_key(&56) && world.seen.iter().all(|(_, _, kind)| *kind != ASK));
}

/// Member 1 sends its true share and then a false one, while the coordinator sees finality late.
#[test]
fn the_first_share_of_a_member_stands() {
    let sent = std::rc::Rc::new(std::cell::Cell::new(None));
    let seen = sent.clone();
    let mut world = World::plain(4, config(), 20);
    world.lag[0] = 125;
    let note = move |_, _, message| {
        if let Message::Piece { coordinator: 0, serial, kind: SHARE, about, .. } = message {
            seen.set(Some((serial, about)));
        }
        Some(message)
    };
    world.faults.insert(1, Box::new(note));
    each_moment(&mut world, 80, |world| {
        if let Some((serial, index)) = sent.take() {
            world.inject(1, 0, &piece(0, serial, SHARE, index, vec![0; 98]));
        }
    });
    assert!(world.seen.iter().all(|(_, _, kind)| *kind != ASK));
}

/// Member 1 responds at once, and gives its share to the coordinator alone, just before the wait ends.
#[test]
fn a_late_share_puts_no_strike_on_those_who_wait_for_it() {
    let kept = std::rc::Rc::new(std::cell::RefCell::new(None));
    let seen = kept.clone();
    let mut world = World::plain(7, config(), 21);
    world.run(29);
    world.seen.clear();
    let hold = move |now, to, message| match message {
        Message::Piece { coordinator: 0, kind: SHARE, .. } if to == 0 => {
            seen.borrow_mut().replace((now, message)).and(None)
        }
        Message::Piece { coordinator: 0, kind: SHARE, .. } => None,
        message => Some(message),
    };
    world.faults.insert(1, Box::new(hold));
    each_moment(&mut world, 120, |world| {
        let due = kept.borrow_mut().take_if(|(at, _)| world.now >= *at + 170);
        due.iter().for_each(|(_, share)| world.inject(1, 0, share));
    });
    let opened = world.seen.iter().filter(|(_, _, kind)| *kind == OPENED).count();
    assert!(opened <= 6 * world.first().keys().filter(|h| *h % 7 == 0 && **h >= 28).count());
}

/// Member 1 keeps its parcel from member 3, and supplies it at the last moment.
#[test]
fn the_receiver_of_a_late_parcel_is_heard_before_dealers_are_counted() {
    let kept = std::rc::Rc::new(std::cell::RefCell::new(None));
    let seen = kept.clone();
    let mut world = World::plain(4, Config { slots: 8, ..config() }, 18);
    let hold = move |now, to, message| match message {
        Message::Piece { kind: PARCEL, .. } if to == 3 => None,
        Message::Piece { kind: SUPPLY, .. } => seen.borrow_mut().replace((now, message)).and(None),
        message => Some(message),
    };
    world.faults.insert(1, Box::new(hold));
    world.slow[3] = 100;
    while world.seen.iter().all(|(_, _, kind)| *kind != COUNT) {
        world.wait(10);
        let due = kept.borrow_mut().take_if(|(at, _)| world.now >= *at + 180);
        due.iter().for_each(|(_, supply)| world.inject(1, 0, supply));
    }
    assert!(world.seen.iter().any(|(_, _, kind)| *kind == RELAY));
    assert!(world.seen.iter().any(|(_, from, kind)| *from == 3 && *kind == REPLY + FRONTS));
}

/// Member 1 keeps its parcel from member 3, supplies it at once, and only then completes the quorum.
#[test]
fn a_parcel_that_is_still_on_its_way_holds_the_round() {
    let (kept, ranges) = (Rc::new(RefCell::new((None, false))), Ranges { pace: 40, ..config().ranges });
    let seen = kept.clone();
    let mut world = World::plain(4, Config { slots: 8, ranges, ..config() }, 18);
    let hold = move |_, to, message| match message {
        Message::Piece { kind: PARCEL, .. } if to == 3 => None,
        Message::Piece { kind: SUPPLY, total, offset, ref body, .. } => {
            seen.borrow_mut().1 |= offset + body.len() as u64 == total;
            Some(message)
        }
        Message::Piece { kind, .. } if kind == REPLY + FRONTS => {
            seen.borrow_mut().0.replace(message).and(None)
        }
        message => Some(message),
    };
    world.faults.insert(1, Box::new(hold));
    while world.seen.iter().all(|(_, _, kind)| *kind != COUNT) {
        world.wait(10);
        let supplied = kept.borrow().1;
        let due = kept.borrow_mut().0.take_if(|_| supplied);
        due.iter().for_each(|verdict| world.inject(1, 0, verdict));
    }
    assert!(world.seen.iter().any(|(_, from, kind)| *from == 3 && *kind == REPLY + FRONTS));
}

/// Member 0 asks on a final header with an index that has served, or with a fresh one.
#[test]
fn an_index_serves_one_header_for_good() {
    for (source, passes) in [(60, false), (80, true)] {
        let first = std::rc::Rc::new(std::cell::RefCell::new(None));
        let seen = first.clone();
        let mut world = World::plain(4, config(), 19);
        let keep = move |_, _, message| {
            if let Message::Piece { serial, kind: READY, about, body, .. } = &message {
                if *about == source {
                    *seen.borrow_mut() = Some((*serial, body.clone()));
                }
                if *about == 80 {
                    return None;
                }
            }
            Some(message)
        };
        world.faults.insert(0, Box::new(keep));
        world.run(77);
        world.wait(500);
        world.nodes[0] = None;
        world.seen.clear();
        let (serial, body) = first.borrow().clone().unwrap();
        (1..4).for_each(|to| world.inject(0, to, &piece(0, serial, READY, 76, body.clone())));
        world.wait(500);
        assert_eq!(!world.seen.is_empty(), passes);
    }
}

/// Member 1 starts two sessions under the number of a session of member 0, or under another one.
#[test]
fn a_session_is_named_by_its_coordinator_too() {
    let mut made = Vec::new();
    for other in [0, 1] {
        let mut world =
            World::plain(4, Config { ranges: Ranges { pace: 1000, ..config().ranges }, ..config() }, 14);
        world.wait(60);
        let serial = world.sessions[&0] ^ other;
        (0..4).for_each(|to| world.inject(1, to, &piece(1, serial, ENROL, 1, vec![0; 8])));
        while world.seen.iter().all(|(_, _, kind)| *kind != PARCEL) {
            world.wait(10);
        }
        (0..4).for_each(|to| world.inject(1, to, &piece(1, 77, ENROL, 1, vec![0; 8])));
        while world.keys() == 0 && world.now < 9000 {
            world.wait(10);
        }
        made.push(world.now);
    }
    assert!(made[0] == made[1] && made[0] < 4000, "{made:?}");
}

/// Member 0 starts another session and then the first one again, while member 2 still deals.
#[test]
fn the_result_of_a_step_serves_its_own_session_alone() {
    let mut world =
        World::plain(4, Config { ranges: Ranges { shift: 2, ..config().ranges }, ..config() }, 15);
    (1..4).for_each(|i| drop(world.faults.insert(i, change(&[ENROL], 0, |_, _| false))));
    while world.seen.iter().all(|(_, _, kind)| *kind != DEAL) {
        world.wait(10);
    }
    world.slow[2] = 3000;
    let serial = world.sessions[&0];
    world.nodes[0] = None;
    world.run(8);
    for serial in [serial + 1, serial] {
        world.inject(0, 2, &piece(0, serial, ENROL, 4, vec![0; 8]));
    }
    world.seen.clear();
    world.wait(4000);
    assert!(world.seen.iter().all(|(_, from, kind)| *from != 2 || *kind == REPLY + ENROL));
    assert_eq!(world.seen.len(), 2);
}

#[test]
fn a_list_has_its_length_and_a_bounded_number_of_nonces() {
    let cases: [(fn(&mut Vec<u8>), bool); 7] = [
        (|body| body.truncate(8), false),
        (|body| body.truncate(108), false),
        (|_| (), true),
        (|body| body.clear(), false),
        (|body| body.truncate(8 + 3 * ENTRY), false),
        (|body| body[7] = 0, false),
        (|body| body[7] = 52, false),
    ];
    for (alter, passes) in cases {
        let mut world = World::plain(4, config(), 16);
        let fault = move |_, _, message| match message {
            Message::Piece { coordinator, serial, kind: HELLO, mut body, .. } => {
                alter(&mut body);
                Some(piece(coordinator, serial, HELLO, 0, body))
            }
            message => Some(message),
        };
        world.faults.insert(0, Box::new(fault));
        world.wait(400);
        assert_eq!(world.seen.iter().any(|(_, _, kind)| *kind == REPLY + HELLO), passes);
    }
    let world = World::plain(4, Config { ranges: Ranges { shift: 0, ..config().ranges }, ..config() }, 16);
    assert!(world.nodes.iter().all(Option::is_none));
}

/// Member 1 is silent, and member 4 helps to make each key and then says that it has no share.
#[test]
fn false_reports_of_lost_shares_bring_one_new_key_in_a_generation() {
    let mut world = with(7, &[1], || Box::new(|_, _, _| None));
    let gone = |_, to, message| match message {
        Message::Piece { coordinator, serial, kind: TAG, .. } if coordinator == to as u64 => {
            Some(piece(coordinator, serial, GONE, 0, Vec::new()))
        }
        Message::Piece { kind: TAG | SHARE | RESPONSE | STATE, .. } => None,
        message => Some(message),
    };
    world.faults.insert(4, Box::new(gone));
    world.config.slots = 48;
    (0..7).for_each(|i| world.restart(i));
    world.run(330);
    world.wait(1000);
    assert!(all_own(&world, 110, 330));
    assert_eq!(most_keys(&world), 2);
}

/// The same where all shares of openings are lost, so that each signature needs a repair.
#[test]
fn a_repair_does_not_hide_that_only_a_quorum_echoes() {
    let mut world = with(7, &[0, 2, 3, 5, 6], || {
        Box::new(|_, _, message| (!matches!(message, Message::Piece { kind: SHARE, .. })).then_some(message))
    });
    let gone = |_, to, message| match message {
        Message::Piece { coordinator, serial, kind: TAG, .. } if coordinator == to as u64 => {
            Some(piece(coordinator, serial, GONE, 0, Vec::new()))
        }
        Message::Piece { kind: TAG | SHARE | RESPONSE | STATE, .. } => None,
        message => Some(message),
    };
    world.faults.insert(1, Box::new(|_, _, _| None));
    world.faults.insert(4, Box::new(gone));
    world.config.slots = 48;
    (0..7).for_each(|i| world.restart(i));
    world.run(220);
    assert!(world.first().range(110..).count() > 50);
    assert_eq!(most_keys(&world), 2);
}

/// Member 0 loses its one session for the first generation, and still makes the next key ahead.
#[test]
fn a_spent_budget_does_not_hold_back_the_key_of_the_next_generation() {
    let ranges = Ranges { keys: 1, ..config().ranges };
    let mut world = World::plain(4, Config { ranges, ..config() }, 4);
    let lose = |_, _, message| match &message {
        Message::Piece { kind: ENROL, body, .. } if body[..] == [0; 8] => None,
        _ => Some(message),
    };
    world.faults.insert(0, Box::new(lose));
    world.run(140);
    world.wait(500);
    assert!([124, 128, 132].map(|height| world.first().contains_key(&height)) == [false, true, true]);
}

#[test]
fn keys_are_replaced_before_they_grow_too_old() {
    let mut world = World::plain(4, Config { life: 28_000, slots: 80, ..config() }, 17);
    world.run(680);
    world.wait(500);
    assert!(all_own(&world, 70, 680));
    let made = |signed: &common::Signed| world.cards[&(signed.card, Form::Vouched)].0;
    assert!(world.signed.iter().all(|signed| signed.at < made(signed) + 28_000));
}

#[test]
fn restarts_beyond_the_margin_bring_new_keys() {
    let mut world = with(7, &[1], || Box::new(|_, _, _| None));
    world.config.slots = 64;
    (0..7).for_each(|i| world.restart(i));
    world.run(100);
    world.restart(3);
    world.run(110);
    world.restart(5);
    world.run(110);
    world.wait(500);
    world.assert_true();
    assert!((100..210).filter(|h| h % 7 != 1 && h % 7 != 3).all(|h| world.first().contains_key(&h)));
    assert!(all_own(&world, 300, 320));
}

/// Member 1 is quick to make keys and signs nothing, so member 3 is needed, however slowly it works.
#[test]
fn a_slow_member_is_waited_for_or_taken_in_by_the_next_key() {
    for (slow, at_once) in [(1100, true), (2000, false)] {
        let ranges = Ranges { shift: 250, ..config().ranges };
        let mut world = World::plain(4, Config { slots: 330, ranges, ..config() }, 12);
        world.slow = vec![400, 1, 400, slow];
        (1..4).for_each(|i| drop(world.faults.insert(i, change(&[ENROL], 0, |_, _| false))));
        world.faults.insert(1, change(&[ENROL, TAG, SHARE, RESPONSE, STATE], 0, |_, _| false));
        world.run(400);
        assert_eq!(world.first().contains_key(&392), at_once);
        world.run(900);
        assert!(world.first().contains_key(&1292));
    }
}

#[test]
fn a_turn_ends_all_keys_and_new_ones_follow() {
    let mut world = World::plain(4, config(), 3);
    world.run(70);
    let old = world.domain();
    world.turn(&[0, 1, 2, 3]);
    world.run(90);
    world.wait(500);
    world.assert_true();
    assert!(all_own(&world, 140, 161));
    for signed in world.first().range(72..).map(|(_, signed)| signed) {
        let card = card::Card::decode(&world.cards[&(signed.card, Form::Vouched)].1).unwrap();
        assert_ne!(card.terms.domain, old);
    }
}

#[test]
fn members_that_see_finality_late_are_not_waited_for() {
    let mut world = World::plain(7, config(), 4);
    world.lag = vec![0, 0, 400, 0, 0, 400, 0];
    world.run(160);
    world.wait(1000);
    assert!(all_own(&world, 110, 160));
    assert!(world.keys() <= 14);
    let timely = world.first().into_iter().filter(|(h, _)| *h > 110 && h % 7 % 3 != 2);
    assert!(timely.map(|(h, signed)| signed.at - world.final_at[h as usize]).all(|lag| lag == 150));
}

/// Member 0 names other heights to some or all members than the one that it wants signed.
#[test]
fn a_request_binds_one_final_header_or_none() {
    // The height that member 0 names to a member, from the height that is its next turn.
    let cases: [(&str, bool, fn(usize, u64) -> u64); 4] = [
        ("its own turn", true, |_, height| height),
        ("the turn of another member", false, |_, height| height + 1),
        ("two slots to two halves", false, |to, height| if to <= 3 { height } else { height - 7 }),
        ("a turn too far back", false, |_, height| height - 14),
    ];
    for (what, passes, name) in cases {
        let mut world = World::plain(7, config(), 5);
        world.run(100);
        let fault: Fault = Box::new(move |_, to, message| match message {
            Message::Piece { coordinator, serial, kind: READY, about, total, offset, body } => {
                let about = name(to, about);
                Some(Message::Piece { coordinator, serial, kind: READY, about, total, offset, body })
            }
            message => Some(message),
        });
        world.faults.insert(0, fault);
        world.run(40);
        world.assert_true();
        assert_eq!(world.first().contains_key(&133), passes, "{what}");
        // No share of a response leaves an honest member for a nonce that has no quorum.
        let answers =
            world.seen.iter().filter(|(at, from, kind)| *at > 120 * 130 && *from != 0 && *kind == RESPONSE);
        assert_eq!(answers.count() > 0, passes, "{what}");
    }
}

/// Member 0 and a second corrupt member are told that a sibling of the final header is final.
#[test]
fn a_header_that_is_not_final_is_not_signed() {
    for fooled in [2, 5] {
        let mut world = World::plain(7, config(), 6);
        world.run(104);
        let sibling = child(&world.chain[104], b"other");
        world.fooled = Some((sibling.clone(), (0..fooled).collect()));
        world.run(3);
        world.wait(1500);
        let forged = world.signed.iter().any(|signed| signed.header == sibling.digest());
        assert_eq!(forged, fooled == 5);
    }
}

#[test]
fn a_coordinator_makes_keys_in_its_slots_and_within_its_budget() {
    let mut world = World::plain(7, config(), 7);
    world.nodes[1] = None;
    let mut enrolled = Vec::new();
    for step in 0..200u64 {
        let top = world.chain.len() as u64 - 1;
        for (shift, generation) in [(top / 12, 0u64), (1, 0), (8, 0), (top / 12, 2)] {
            let body = generation.to_be_bytes().to_vec();
            let (serial, total) = (step * 8 + shift + generation, 8);
            world.inject(
                1,
                2,
                &Message::Piece { coordinator: 1, serial, kind: ENROL, about: shift, total, offset: 0, body },
            );
        }
        world.run(1);
        let replied = |(_, message): &(usize, Message)| matches!(message, Message::Piece { kind, .. } if *kind == REPLY + ENROL);
        enrolled.extend(std::mem::take(&mut world.inbox).iter().filter(|entry| replied(entry)).map(|_| top));
    }
    assert_eq!(enrolled.len(), 3, "{enrolled:?}");
    assert!(enrolled[1] < 12 && enrolled[2] >= 7 * 12);
}

/// Just after a boundary three generations are open, and each has a budget of its own.
#[test]
fn a_far_generation_does_not_refill_the_budget_of_an_old_one() {
    for (last, joined) in [(0u64, 3), (1, 4)] {
        let ranges = Ranges { keys: 2, ..config().ranges };
        let mut world = World::plain(4, Config { ranges, ..config() }, 7);
        world.nodes[2] = None;
        for (serial, (blocks, shift, generation)) in
            [(24, 2, 0), (1, 2, 0), (104, 10, 2), (1, 10, last)].into_iter().enumerate()
        {
            world.run(blocks);
            world.inject(2, 1, &piece(2, serial as u64, ENROL, shift, generation.to_be_bytes().to_vec()));
        }
        world.wait(500);
        let replied = |(from, message): &&(usize, Message)| {
            *from == 1 && matches!(message, Message::Piece { kind, .. } if *kind == REPLY + ENROL)
        };
        assert_eq!(world.inbox.iter().filter(replied).count(), joined);
    }
}

#[test]
fn a_listed_key_needs_the_signature_of_its_vote_key() {
    fn how<const AT: usize>(_: usize, body: &mut [u8]) -> bool {
        body[8 + 3 * ENTRY - AT] ^= 1;
        true
    }
    for (spoil, how) in
        [(false, how::<1> as fn(usize, &mut [u8]) -> bool), (true, how::<1>), (true, how::<3310>)]
    {
        let mut world = World::plain(4, config(), 9);
        world.faults.insert(0, change(&[HELLO], if spoil { 0 } else { u64::MAX }, how));
        world.run(11);
        world.wait(3000);
        assert_eq!(world.keys() == 0, spoil);
    }
}

/// Member 0 drops all responses, so that it asks for one attempt after another on the same header.
#[test]
fn a_header_draws_a_bounded_number_of_echoes() {
    let mut world = World::plain(4, config(), 10);
    world.run(59);
    world.wait(200);
    let announce: Fault = Box::new(|_, _, message| match message {
        Message::Piece { coordinator, serial, kind: READY, total, offset, body, .. } => {
            Some(Message::Piece { coordinator, serial, kind: READY, about: 60, total, offset, body })
        }
        message => Some(message),
    });
    world.faults.insert(0, announce);
    (1..4).for_each(|i| drop(world.faults.insert(i, change(&[RESPONSE], 0, |_, _| false))));
    world.seen.clear();
    world.run(7);
    world.wait(8000);
    let echoes = world.seen.iter().filter(|(_, from, kind)| *from == 1 && *kind == TAG).count();
    assert_eq!(echoes, 3 * 4);
}

#[test]
fn requests_of_each_kind_with_hostile_numbers_cause_no_panic() {
    // The first hostile piece of a kind ends a session, so each run starts at another step.
    for first in 1..=READY {
        let mut world = World::plain(4, config(), 11);
        while world.seen.iter().all(|(_, _, kind)| *kind != first.min(VOUCH)) {
            world.wait(10);
        }
        if first > VOUCH {
            world.run(60);
            assert!(world.keys() > 0 && !world.signed.is_empty());
        }
        for step in 0..8u64 {
            let height = world.chain.len() as u64;
            for (coordinator, serial) in world.sessions.clone() {
                for kind in (first..48).chain(0..first) {
                    for (about, length) in
                        [(0, 0), (u64::MAX, 1), (step, 8), (height, 16), (255, 200), (1 << 63, 3000)]
                    {
                        let piece = piece(coordinator, serial, kind, about, vec![step as u8; length]);
                        (0..4).for_each(|to| {
                            world.inject(if step % 2 == 0 { coordinator as usize } else { 3 }, to, &piece)
                        });
                    }
                }
            }
            world.run(1);
        }
        world.assert_true();
    }
}

#[test]
fn each_hostile_case_comes_first_while_keys_are_made() {
    for (first, turn) in (1..=VOUCH).flat_map(|first| (1..7).map(move |turn| (first, turn))) {
        let mut world = World::plain(4, config(), 11);
        while world.seen.iter().all(|(_, _, kind)| *kind != first) {
            world.wait(10);
        }
        for step in 0..2u64 {
            for (coordinator, serial) in world.sessions.clone() {
                let from = if step % 2 == 0 { coordinator as usize } else { 3 };
                for kind in (first..48).chain(0..first) {
                    let own = from as u64;
                    let mut cases = [
                        (0, 0),
                        (u64::MAX, 1),
                        (step, 8),
                        (9 << 8 | own, 16),
                        (255, 200),
                        (1 << 63 | own, 3000),
                        (1, 256),
                    ];
                    cases.rotate_left(turn);
                    for (about, length) in cases {
                        let piece = piece(coordinator, serial, kind, about, vec![0xff - step as u8; length]);
                        (0..4).for_each(|to| world.inject(from, to, &piece));
                    }
                }
            }
            world.run(1);
        }
        world.assert_true();
    }
}

#[test]
fn messages_changed_at_random_cause_no_panic_and_no_false_signature() {
    for seed in 0..4 {
        let mut world = World::plain(4, config(), seed);
        world.garbled = Some(seed as usize);
        world.run(200);
        world.wait(500);
        world.assert_true();
        let worst = world.covered(100, 190).into_iter().map(|lag| lag.unwrap()).max().unwrap();
        assert!(worst <= 2000, "{worst}");
        assert!(world.nodes.iter().flatten().all(|node| node.load().0 <= 4 * 4));
    }
}

/// Member 1 deals by hand in the session of member 0, and seals a parcel that it has changed.
#[test]
fn a_sealed_false_parcel_convicts_its_dealer_and_no_one_else() {
    /// The header of member 1 with this front and the scores that true parcels meet.
    fn header_on(g: &Group, shape: &Shape, sid: &[u8; 64], request: &[u8], front: &[u8]) -> Vec<u8> {
        let count = SEED * shape.lots(g) + DEGREE_TESTS;
        let (coins, fresh) = label::dealer(&[5; 64], &[3; 32], sid, 2, request, 4, count);
        let values = form_lots(g, shape, sid, 2, &fresh).values;
        let key = &request[4 + card_of_join_len(g) + 64 * 4..][..EK_LEN];
        let secret = moulin_majority::ext::encapsulate(key, coins[64..96].try_into().unwrap()).unwrap().1;
        let stream = label::stream(sid, 2, 3, &secret, values.len());
        let mut header = front.to_vec();
        close_header(g, shape, sid, 2, &[values, stream], &mut header);
        header
    }
    // In the last case the dealer holds the parcel back, and answers the report with one byte before it sends it.
    for (spoil, cut, late) in [(false, 0, false), (true, 0, false), (true, 1, false), (true, 0, true)] {
        let mut world = World::plain(4, config(), 8);
        world.nodes[1] = None;
        let terms = card::Terms { domain: world.domain(), coordinator: 0, generation: 0 };
        let identity = Identity::from_seed(Set::MlDsa65, &[1; 32]).unwrap();
        let (mut serial, mut shape, mut listed, mut lives) = (None, None, None, Vec::new());
        let (mut greeted, mut joined, mut invited, mut kept) = (None, None, 0, Vec::new());
        for _ in 0..60 {
            world.run(1);
            for (_, message) in std::mem::take(&mut world.inbox) {
                let Message::Piece { coordinator: 0, serial: named, kind, body, .. } = message else {
                    continue;
                };
                invited += u32::from(kind == ENROL);
                if *serial.get_or_insert(named) != named {
                    continue;
                }
                if kind == FETCH {
                    world.inject(1, 0, &piece(0, named, SUPPLY, 1 << 8 | 3, vec![0]));
                    world.inject(1, 3, &piece(0, named, PARCEL, 0, std::mem::take(&mut kept)));
                }
                let mut send = |to: usize, kind: u64, body: Vec<u8>| {
                    let (serial, total) = (named, body.len() as u64);
                    world.inject(
                        1,
                        to,
                        &Message::Piece { coordinator: 0, serial, kind, about: 0, total, offset: 0, body },
                    );
                };
                match kind {
                    ENROL => {
                        let key = identity.public_key();
                        let signature =
                            Voter::sign(&world.parties[1], &enrolment(&terms, named, key)).unwrap();
                        let own =
                            identity.sign(OWN, &[enrolment(&terms, named, key), vec![1]].concat(), &[0; 32]);
                        let (total, body) = (ENTRY as u64, [key, &signature, &own.unwrap()].concat());
                        let (kind, serial) = (REPLY + ENROL, named);
                        world.inject(
                            1,
                            0,
                            &Message::Piece {
                                coordinator: 0,
                                serial,
                                kind,
                                about: 0,
                                total,
                                offset: 0,
                                body,
                            },
                        );
                    }
                    HELLO => {
                        shape = Some(Shape { nonces: usize::from(body[7]), spare_nonces: 6, spare_keys: 3 });
                        let keys: Vec<_> =
                            body[8..].chunks(ENTRY).map(|entry| Some(entry[..1952].to_vec())).collect();
                        let g = listed.insert(group(&[1; 32], &terms, named, &keys).unwrap());
                        let (state, life) = hello(g, 2, &[2; 64], &[3; 32]).unwrap();
                        greeted = Some(state);
                        send(0, REPLY + HELLO, life);
                    }
                    JOIN => {
                        let (g, chain) = (listed.as_ref().unwrap(), chain_side::range::terms(&terms));
                        let state = greeted.take().unwrap();
                        let made = state.join(
                            g,
                            &identity,
                            shape.unwrap(),
                            &chain,
                            &body,
                            &[4; 64],
                            &[3; 32],
                            &[0; 32],
                        );
                        let (state, reply) = made.unwrap();
                        (joined, lives) = (Some(state), body);
                        send(0, REPLY + JOIN, reply);
                    }
                    DEAL => {
                        let (g, shape) = (listed.as_ref().unwrap(), shape.unwrap());
                        let mut reply =
                            joined.take().unwrap().deal(g, &body, &[5; 64], &[3; 32], &[0; 32]).unwrap().1;
                        let mut last = reply.split_off(reply.len() - parcel_len(g, &shape, 2, 4));
                        let chain = chain_side::range::terms(&terms).encode();
                        let sid = label::session(&g.name(), &g.rule(), &shape.encode(), &lives, &chain);
                        let closed = |front: &[u8]| header_on(g, &shape, &sid, &body, front);
                        assert_eq!(closed(&reply[..128 + 64 * 4]), reply[..g.header_len()]);
                        if spoil {
                            last[2000] ^= 1;
                            last.truncate(last.len() - cut);
                            let key = &body[4 + 2 * card_of_join_len(g) + 64..][..64];
                            reply[128 + 64 * 3..128 + 64 * 4].copy_from_slice(&label::leaf(key, &last));
                            let header = closed(&reply[..128 + 64 * 4]);
                            reply[..header.len()].copy_from_slice(&header);
                            let once = label::once_seed(&[2; 64], &[3; 32], &g.list().hash, 2);
                            let once =
                                Identity::from_seed(Set::MlDsa87, once[..32].try_into().unwrap()).unwrap();
                            let header = label::header(&sid, 2, &reply[..g.header_len()]);
                            let at = g.header_len() + ONCE_LEN;
                            reply[at..at + 4627]
                                .copy_from_slice(&once.sign(&SEAL, &header, &[0; 32]).unwrap());
                        }
                        if late {
                            kept = last;
                        } else {
                            send(3, PARCEL, last);
                        }
                        send(2, PARCEL, reply.split_off(reply.len() - parcel_len(g, &shape, 2, 3)));
                        send(0, PARCEL, reply.split_off(reply.len() - parcel_len(g, &shape, 2, 1)));
                        send(0, REPLY + DEAL, reply);
                    }
                    _ => {}
                }
            }
        }
        // The three honest members are the whole quorum, so none has left the session.
        assert!(world.first().contains_key(&56));
        // A parcel of another length is missing, so its dealer is left out and is not barred.
        let convicted = spoil && cut == 0;
        let senders = |wanted| world.seen.iter().filter(move |seen| seen.2 == wanted).map(|seen| seen.1);
        assert_eq!(senders(SUPPLY).collect::<BTreeSet<_>>(), (3..4).filter(|_| convicted).collect());
        assert_eq!(senders(LEAVE).count() > 0, cut > 0 || late);
        assert_eq!(invited, if convicted { 1 } else { 2 });
        assert_eq!(world.nodes[0].as_ref().unwrap().barred(), if convicted { vec![1] } else { vec![] });
    }
}

/// Two receivers send one byte as the parcel of a dealer, and then report it as missing.
#[test]
fn a_false_parcel_from_its_receiver_does_not_shut_the_dealer_out() {
    let mut world = with(7, &[1, 4], || change(&[REPLY + FRONTS], 0, |_, _| false));
    let seen = |world: &World, wanted: u64| world.seen.iter().filter(|(_, _, kind)| *kind == wanted).count();
    let mut reported = false;
    while seen(&world, COUNT) == 0 {
        world.wait(10);
        if seen(&world, FRONTS) > 0 && !std::mem::replace(&mut reported, true) {
            world.wait(100);
            for (from, dealers) in [(1usize, vec![2u8, 3]), (4, vec![5, 6])] {
                for dealer in &dealers {
                    let about = u64::from(*dealer) << 8 | from as u64;
                    world.inject(from, 0, &piece(0, world.sessions[&0], SUPPLY, about, vec![0]));
                }
                world.inject(from, 0, &piece(0, world.sessions[&0], LACK, 0, dealers));
            }
        }
    }
    assert!(seen(&world, RELAY) > 0 && seen(&world, LEAVE) == 0);
}

/// Default settings. Member 0 alone makes keys, and loses its first sessions. Then f members deal, send
/// stray replies, and may each report one dealer, which keeps its parcels back, f times.
#[test]
fn a_key_comes_after_lost_sessions_and_beside_repeated_reports() {
    for (n, lost, repeats, within) in [(7, 2, false, 100_000), (16, 0, true, 30_000)] {
        let faulty: Vec<usize> = (0..(n - 1) / 3).map(|k| 3 * k + 1).collect();
        let mut world = World::plain(n, Config::default(), 3);
        let serials = Rc::new(RefCell::new(BTreeSet::new()));
        let seen = serials.clone();
        let lose = move |_, _, message| match message {
            Message::Piece { kind: ENROL, serial, .. } => {
                seen.borrow_mut().insert(serial);
                (seen.borrow().len() > lost).then_some(message)
            }
            message => Some(message),
        };
        world.faults.insert(0, Box::new(lose));
        for i in 1..n {
            let bad = faulty.contains(&i);
            let play = move |_, _, message| match message {
                Message::Piece { kind: ENROL, .. } => None,
                Message::Piece { kind, .. }
                    if bad && (kind > REPLY + DEAL || kind == LACK || kind == SUPPLY) =>
                {
                    None
                }
                Message::Piece { kind: PARCEL, .. } if i == 1 && repeats => None,
                message => Some(message),
            };
            world.faults.insert(i, Box::new(play));
        }
        let (mut current, mut born, mut told) = (0, 0, false);
        while world.keys() == 0 {
            world.run(1);
            let Some(serial) = world.sessions.get(&0).copied() else { continue };
            if serial != current {
                (current, born) = (serial, world.now);
                world.seen.clear();
            }
            assert!(
                serials.borrow().len() <= lost + 1 && world.now < born + within.max(200_000 * lost as u64)
            );
            if world.seen.iter().any(|step| step.2 == FRONTS) {
                let send = |world: &mut World, from, kind, body: Vec<u8>| {
                    let total = body.len() as u64;
                    world.inject(
                        from,
                        0,
                        &Message::Piece { coordinator: 0, serial, kind, about: 0, total, offset: 0, body },
                    );
                };
                faulty.iter().for_each(|i| send(&mut world, *i, REPLY + HELLO, vec![1]));
                if repeats && !std::mem::replace(&mut told, true) {
                    faulty.iter().for_each(|i| send(&mut world, *i, LACK, vec![1; faulty.len()]));
                }
            }
        }
        assert!(world.now < born + within, "{}", world.now - born);
    }
}

/// Member 1 sends an empty report just before its verdict, and then falls silent.
#[test]
fn a_report_before_a_verdict_does_not_hold_later_rounds() {
    let kept = Rc::new(RefCell::new(Vec::new()));
    let seen = kept.clone();
    let mut world = World::plain(4, config(), 1);
    let play = move |_, _, message| match message {
        Message::Piece { kind, .. } if kind == REPLY + FRONTS => {
            seen.borrow_mut().push(message);
            None
        }
        Message::Piece { kind, .. }
            if kind == ENROL || kind > REPLY + FRONTS || (READY..REPLY).contains(&kind) =>
        {
            None
        }
        message => Some(message),
    };
    world.faults.insert(1, Box::new(play));
    each_moment(&mut world, 120, |world| {
        for verdict in kept.take() {
            let Message::Piece { coordinator, serial, .. } = verdict else { continue };
            world.inject(1, coordinator as usize, &piece(coordinator, serial, LACK, 0, Vec::new()));
            world.inject(1, coordinator as usize, &verdict);
        }
    });
    assert!(world.keys() > 0 && !world.first().is_empty());
}

/// Member 1 sends false responses, and member 3 may still be forming the key when the first request comes.
#[test]
fn a_repair_after_the_openings_brings_the_request_again() {
    for slow in [30, 200] {
        let mut world = with(4, &[1], || change(&[RESPONSE], 0, flip));
        world.slow = vec![30, 1, 30, slow];
        while world.keys() == 0 {
            world.wait(10);
        }
        world.wait(2000);
        world.run(4);
        world.wait(3000);
        assert!(world.first()[&4].at - world.final_at[4] <= 520);
        assert_eq!(world.nodes[0].as_ref().unwrap().barred(), [1]);
    }
}

#[test]
fn the_last_allowed_attempt_can_sign() {
    let mut world = World::plain(4, Config { attempts: 1, ..config() }, 1);
    world.run(120);
    world.wait(1000);
    assert!(world.first().range(60..=120).count() > 55);
}

#[test]
fn the_key_of_the_next_generation_does_not_push_out_the_key_in_use() {
    // Member 1 wears the first key and spoils two more sessions, in which a message of member 3 is lost.
    let mut world = World::plain(4, Config { slots: 96, ..config() }, 1);
    let spoils = |lies: bool| -> Fault {
        let mut seen = Vec::new();
        Box::new(move |_, to, message| match message {
            Message::Piece { coordinator: 2, serial, kind, about, total, offset, mut body } => {
                if kind == REPLY + ENROL {
                    seen.push(serial);
                }
                let spoiled =
                    kind == REPLY + PLAN && matches!(seen.iter().position(|s| *s == serial), Some(1 | 2));
                if lies && kind == TAG && to == 2 {
                    return Some(piece(2, serial, GONE, 0, Vec::new()));
                }
                if (lies && [TAG, SHARE, RESPONSE, STATE].contains(&kind)) || (spoiled && !lies) {
                    return None;
                }
                if spoiled {
                    body[2 * TAG_LEN] ^= 1;
                }
                Some(Message::Piece { coordinator: 2, serial, kind, about, total, offset, body })
            }
            message => Some(message),
        })
    };
    world.faults.insert(1, spoils(true));
    world.faults.insert(3, spoils(false));
    world.run(470);
    world.wait(1000);
    world.assert_true();
    let first = world.first();
    assert!((60..466).filter(|h| h % 4 == 2).all(|h| first.contains_key(&h)));
}

/// Member 0 restarts before each of its shifts and makes keys for both generations again. Member 3 joins seven
/// sessions and is never asked to sign.
#[test]
fn shares_give_way_by_generation_and_then_by_age() {
    let ranges = Ranges { keys: 4, ..config().ranges };
    let mut world = World::plain(4, Config { slots: 64, ranges, ..config() }, 5);
    let joined = Rc::new(RefCell::new(Vec::new()));
    let noted = joined.clone();
    let fault = move |_, to, message: Message| match message {
        Message::Piece { coordinator: 0, kind: READY, .. } if to == 3 => None,
        Message::Piece { coordinator: 0, serial, kind: ENROL, ref body, .. } if to == 3 => {
            let mut noted = noted.borrow_mut();
            (noted.len() < 7).then(|| noted.push((serial, body[7]))).and(Some(message))
        }
        message => Some(message),
    };
    world.faults.insert(0, Box::new(fault));
    for _ in 0..4 {
        world.restart(0);
        world.run(48);
    }
    world.nodes[0] = None;
    let (serials, generations): (Vec<_>, Vec<_>) = joined.take().into_iter().unzip();
    assert_eq!(generations, [0, 1, 0, 1, 0, 1, 0]);
    serials.iter().for_each(|serial| world.inject(0, 3, &piece(0, *serial, READY, 0, Vec::new())));
    world.wait(500);
    let gone = |serial: &u64| world.inbox.contains(&(3, piece(0, *serial, GONE, 0, Vec::new())));
    let kept: Vec<_> = (0..7).filter(|at| !gone(&serials[*at])).collect();
    assert_eq!(kept, [3, 5, 6]);
}

#[test]
fn a_generation_has_two_slots_or_more() {
    assert!(Config { slots: 3, ..config() }.fits(4) && !Config { slots: 2, ..config() }.fits(4));
    assert!(
        Config { slots: 2, ahead: 1, ..config() }.fits(4)
            && !Config { slots: 1, ahead: 0, ..config() }.fits(4)
    );
}

/// Member 3 reports the parcel of member 1 as missing, and it or the dealer supplies the parcel.
#[test]
fn only_its_dealer_supplies_a_missing_parcel() {
    for from in [1, 3] {
        let kept = Rc::new(RefCell::new(None));
        let seen = kept.clone();
        let mut world = World::plain(4, Config { slots: 8, ..config() }, 18);
        let hold = move |_, to, message| match message {
            Message::Piece { kind: PARCEL, .. } if to == 3 => None,
            Message::Piece { kind: SUPPLY, .. } => seen.borrow_mut().replace(message).and(None),
            message => Some(message),
        };
        world.faults.insert(1, Box::new(hold));
        while world.seen.iter().all(|(_, _, kind)| *kind != COUNT) {
            world.wait(10);
            kept.borrow_mut().take().iter().for_each(|supply| world.inject(from, 0, supply));
        }
        assert_eq!(world.seen.iter().any(|(_, _, kind)| *kind == RELAY), from == 1);
    }
}

/// Member 1 forces a repair by silence, and member 3 then sends a response of one byte after the signature.
#[test]
fn a_malformed_response_after_the_signature_bars_its_sender() {
    let mut world = with(4, &[1], || change(&[RESPONSE], 0, |_, _| false));
    let late = Rc::new(RefCell::new(Vec::new()));
    let kept = late.clone();
    let hold = move |_, to, message| match message {
        Message::Piece { coordinator: 0, serial, kind: RESPONSE, about, .. } if to == 0 => {
            kept.borrow_mut().push(piece(0, serial, RESPONSE, about, vec![1]));
            None
        }
        message => Some(message),
    };
    world.faults.insert(3, Box::new(hold));
    let own = |world: &World| {
        world.signed.iter().filter(|signed| signed.node == 0 && signed.height % 4 == 0).count()
    };
    let mut signed = 0;
    each_moment(&mut world, 120, |world| {
        if own(world) > std::mem::replace(&mut signed, own(world)) {
            late.take().last().iter().for_each(|message| world.inject(3, 0, message));
        }
    });
    assert_eq!(world.nodes[0].as_ref().unwrap().barred(), [3]);
}

#[test]
fn a_false_response_from_a_top_place_bars_its_sender() {
    for (n, liars) in [(4, &[3][..]), (7, &[5, 6])] {
        let spoil = |_: usize, body: &mut [u8]| {
            body[0] ^= 1;
            true
        };
        let mut world = with(n, liars, || change(&[RESPONSE], 0, spoil));
        world.run(240);
        world.wait(1500);
        let first = world.first();
        let honest = first.range(120..=240).filter(|(h, _)| !liars.contains(&(**h as usize % n)));
        let late = honest.filter(|(h, signed)| signed.at - world.final_at[**h as usize] > 150).count();
        assert!(late <= 3, "{late} late signatures at {n}");
    }
}

/// Height 4 is final before the key exists, member 1 sends false responses, and member 3 vouches late.
#[test]
fn a_repair_after_the_openings_relays_tags() {
    for slow in [30, 200, 250] {
        let mut world = with(4, &[1], || change(&[RESPONSE], 0, flip));
        world.slow = vec![30, 1, 30, slow];
        world.run(4);
        while world.keys() == 0 {
            world.wait(10);
        }
        let made = world.now;
        world.wait(4000);
        assert!(world.first()[&4].at - made <= 900, "{slow}");
        assert_eq!(world.nodes[0].as_ref().unwrap().barred(), [1], "{slow}");
    }
}

/// Members 1 and 2 hold their shares back, then send false echoes and shares. Member 6 vouches late.
#[test]
fn each_repair_relays_the_tags_in_hand() {
    let mut world = World::plain(7, config(), 1);
    for liar in [1, 2] {
        let lie = |to: usize, body: &mut [u8]| {
            body.iter_mut().step_by(TAG_LEN).take(8).for_each(|byte| *byte ^= 1);
            to == 0 && body.len() >= 7 * TAG_LEN
        };
        let mut state = change(&[STATE], 0, lie);
        let fault = move |now, to, message| match message {
            Message::Piece { kind: SHARE, .. } => None,
            message => state(now, to, message),
        };
        world.faults.insert(liar, Box::new(fault));
    }
    let asked = Rc::new(RefCell::new(BTreeSet::new()));
    let note = asked.clone();
    let tap = move |_, _, message| {
        if let Message::Piece { kind: READY, about: 7, body, .. } = &message {
            note.borrow_mut().insert(body[3..7].to_vec());
        }
        Some(message)
    };
    world.faults.insert(0, Box::new(tap));
    world.block = 10;
    world.run(7);
    while world.seen.iter().all(|(_, _, kind)| *kind != VOUCH) {
        world.wait(10);
    }
    world.slow[6] = 200;
    world.wait(5000);
    assert!(world.first().contains_key(&7));
    assert_eq!(asked.borrow().len(), 1);
}

/// Member 3 is silent in signing, and the tags of member 2 on one index are lost.
#[test]
fn lost_tags_are_relayed() {
    let mut world = World::plain(4, config(), 20);
    let silent = |_, _, message| match message {
        Message::Piece { coordinator: 0, kind: READY..=GONE, .. } => None,
        message => Some(message),
    };
    let lossy = |_, _, message| match message {
        Message::Piece { coordinator: 0, kind: TAG, about: 1, .. } => None,
        message => Some(message),
    };
    let opened = Rc::new(RefCell::new(false));
    let note = opened.clone();
    let tap = move |_, _, message| {
        *note.borrow_mut() |=
            matches!(message, Message::Piece { coordinator: 0, kind: OPENED, about: 1, .. });
        Some(message)
    };
    world.faults.extend([(3, Box::new(silent) as Fault), (2, Box::new(lossy)), (0, Box::new(tap))]);
    world.block = 600;
    world.run(60);
    world.wait(1500);
    assert!(*opened.borrow());
}

/// Member 1 never responds, and coordinator 0 sees finality late.
#[test]
fn a_member_that_never_responds_is_struck() {
    for (lag, wait) in [(0, 300), (60, 300), (125, 300), (0, 500)] {
        let mut world = World::plain(4, Config { wait, ..config() }, 20);
        world.lag[0] = lag;
        let mute = |_, _, message| match message {
            Message::Piece { coordinator: 0, kind: RESPONSE, .. } => None,
            message => Some(message),
        };
        let chosen = Rc::new(RefCell::new(0));
        let note = chosen.clone();
        let tap = move |_, to, message| {
            if let Message::Piece { coordinator: 0, kind: READY, body, .. } = &message {
                *note.borrow_mut() += usize::from(to == 2 && body[..2].contains(&1));
            }
            Some(message)
        };
        world.faults.extend([(1, Box::new(mute) as Fault), (0, Box::new(tap))]);
        world.run(120);
        world.wait(1500);
        assert!(*chosen.borrow() <= 2, "{lag}: {}", chosen.borrow());
    }
}

/// Member 1 holds its response until the coordinator's next height is final, and then sends a false one.
#[test]
fn a_late_false_response_bars_its_sender() {
    let mut world = World::plain(4, Config { wait: 500, ..config() }, 20);
    let held = Rc::new(RefCell::new(Vec::new()));
    let keep = held.clone();
    let hold = move |now, _, mut message| {
        let Message::Piece { coordinator: 0, kind: RESPONSE, body, .. } = &mut message else {
            return Some(message);
        };
        body[0] ^= 1;
        keep.borrow_mut().push((now, message));
        None
    };
    world.faults.insert(1, Box::new(hold));
    each_moment(&mut world, 160, |world| {
        let due = held.borrow_mut().pop_if(|(at, _)| world.now >= *at + 400);
        due.iter().for_each(|(_, message)| world.inject(1, 0, message));
    });
    assert_eq!(world.nodes[0].as_ref().unwrap().barred(), [1]);
}

/// Member 1 sees finality late. Member 3, when it is chosen without member 1, sends its tag to the chosen members
/// alone and a false share, so the first repair finds too few echoes and the second comes when the next slot is due.
#[test]
fn the_replies_to_the_second_repair_are_read() {
    let ranges = Ranges { shift: 24, ..config().ranges };
    let mut world = Paired::<ALWAYS>::plain(4, Config { wait: 500, slots: 200, ranges, ..config() }, 5);
    world.lag[1] = 250;
    let chosen = Rc::new(RefCell::new(BTreeSet::new()));
    let tap = chosen.clone();
    let note = move |_, _, message: Message| {
        if let Message::Piece { coordinator: 0, serial, kind: READY, ref body, .. } = message
            && body[..2] == [2, 3]
        {
            tap.borrow_mut().insert((serial, u64::from(u32::from_le_bytes(body[2..6].try_into().unwrap()))));
        }
        Some(message)
    };
    let cheat = move |_, to, mut message: Message| {
        let Message::Piece { coordinator: 0, serial, kind, about, body, .. } = &mut message else {
            return Some(message);
        };
        match *kind {
            _ if !chosen.borrow().contains(&(*serial, *about)) => {}
            TAG if to != 2 => return None,
            SHARE => body[0] ^= 1,
            STATE | RESPONSE => return None,
            _ => {}
        }
        Some(message)
    };
    world.faults.extend([(0, Box::new(note) as Fault), (3, Box::new(cheat))]);
    world.run(160);
    assert_eq!(world.nodes[0].as_ref().unwrap().barred(), [3]);
    world.wait(1500);
    world.assert_true();
    assert!((80..=160).step_by(4).all(|height| world.first().contains_key(&height)));
}

/// A liar holds a late reply for the key that replaces the first key of member 0, sends one false response under the
/// first key, and lets the reply go `late` ms after its share. With no delay the card comes before the repair ends
/// (liar 1), or after the signature and before the response of member 1, which shows the lie (liar 3). This response
/// is held for `slow` ms: not at all, past a final height, or for good.
#[test]
fn a_replaced_key_ends_its_attempt_and_takes_no_request() {
    let cases = [(1, 800, 0), (1, 0, 0), (3, 800, 0), (3, 0, 0), (3, 0, 200), (3, 0, 1u64 << 40)];
    for ((liar, late, slow), attempts) in cases.into_iter().map(|case| (case, 1)).chain([(cases[1], 4)]) {
        let config = Config { life: 28_000, slots: 80, root_wait: 1000, attempts, ..config() };
        let mut world = Paired::<ALWAYS>::plain(4, config, 17);
        let state = Rc::new(RefCell::new((Vec::new(), None, None, None, Vec::new())));
        let kept = Rc::new(RefCell::new(None));
        let (tap, lies, mute, keep) = (state.clone(), state.clone(), state.clone(), kept.clone());
        let note = move |now, _, message: Message| {
            let (serials, _, _, _, sent) = &mut *tap.borrow_mut();
            if let Message::Piece { coordinator: 0, serial, kind, about, ref body, .. } = message {
                serials.extend(
                    (kind == ENROL && body[..] == [0; 8] && !serials.contains(&serial)).then_some(serial),
                );
                sent.extend([READY, OPENED].contains(&kind).then_some((now, serial, kind, about)));
            }
            Some(message)
        };
        let lie = move |now, _, mut message: Message| {
            let (serials, held, go, lied, _) = &mut *lies.borrow_mut();
            let Message::Piece { coordinator: 0, serial, kind, about, body, .. } = &mut message else {
                return Some(message);
            };
            if *kind == REPLY + OPEN && serials.get(1) == Some(serial) {
                return held.replace(message).and(None);
            } else if *kind == SHARE && held.is_some() && go.is_none() {
                *go = Some(now + late);
            } else if *kind == RESPONSE && go.is_some() && lied.is_none() {
                (body[0], *lied) = (body[0] ^ 1, Some((now, *serial, *about)));
            }
            Some(message)
        };
        let hold = move |now, _, message: Message| match message {
            Message::Piece { coordinator: 0, serial, kind: RESPONSE, about, .. }
                if mute.borrow().3.is_some_and(|(_, s, a)| (s, a) == (serial, about)) =>
            {
                keep.replace(Some((now + slow, message))).and(None)
            }
            message => Some(message),
        };
        world.faults.extend([(0, Box::new(note) as Fault), (liar, Box::new(lie))]);
        world.faults.extend((slow > 0).then(|| (1, Box::new(hold) as Fault)));
        each_moment(&mut world, 240, |world| {
            let (_, held, go, ..) = &mut *state.borrow_mut();
            let due = held.take_if(|_| go.is_some_and(|at| world.now >= at));
            due.iter().for_each(|message| world.inject(liar, 0, message));
            let due = kept.borrow_mut().take_if(|(at, _)| world.now >= *at);
            due.iter().for_each(|(_, message)| world.inject(1, 0, message));
        });
        world.assert_true();
        let (serials, _, _, lied, sent) = state.take();
        let (lied, serial, index) = lied.expect("a lie");
        let height = (0..240u64).rev().find(|h| h % 4 == 0 && world.final_at[*h as usize] < lied).unwrap();
        let card = sent.iter().find(|(_, s, ..)| *s == serials[1]).expect("a new key").0;
        let signed = world.first().get(&height).map(|signed| signed.at);
        println!("liar {liar}, late {late}: lie at {lied}, card at {card}, signature at {signed:?}");
        assert_eq!(serial, serials[0]);
        assert_eq!(signed.expect("a signature") > card, (liar, late) == (1, 0));
        assert_eq!(card < lied + 150, late == 0);
        assert_eq!(world.nodes[0].as_ref().unwrap().barred(), if slow < 1000 { vec![liar] } else { vec![] });
        let mut after = sent.iter().filter(|(at, s, ..)| *at >= card && *s == serial);
        assert!(after.all(|(.., kind, about)| [(OPENED, index), (READY, height)].contains(&(*kind, *about))));
        // The new key tries the same height if the budget allows it.
        assert_eq!(sent.contains(&(card, serials[1], READY, height)), attempts > 1);
        assert!(world.first().range(height + 1..).filter(|(h, _)| *h % 4 == 0).count() > 15);
    }
}

/// All shares of responses under the first key of member 0 are moved alike, as under a void key.
#[test]
fn a_key_that_misses_each_attempt_is_replaced() {
    let mut world = World::plain(4, Config { slots: 200, ..config() }, 3);
    world.block = 1500;
    let first = Rc::new(RefCell::new(None));
    for i in 1..4 {
        let first = first.clone();
        let shift = move |_, _, message| match message {
            Message::Piece { coordinator: 0, serial, kind: RESPONSE, about, body, .. }
                if *first.borrow_mut().get_or_insert(serial) == serial =>
            {
                let mut values = get_values(&body, 1280).unwrap();
                values[7] = (values[7] + 4_000_000) % 8_380_417;
                let mut body = Vec::new();
                put_values(&mut body, &values);
                Some(piece(0, serial, RESPONSE, about, body))
            }
            message => Some(message),
        };
        world.faults.insert(i, Box::new(shift));
    }
    world.run(64);
    assert!(world.first().range(48..).any(|(height, _)| height % 4 == 0));
}

/// The keys of member 0, if the attempts on its first key are given up (g), miss (m) or sign (s) in this order.
fn keys_after(plan: &'static [u8]) -> usize {
    let mut world = World::plain(4, Config { slots: 200, attempts: 8, ..config() }, 3);
    world.block = 1500;
    let seen = Rc::new(RefCell::new((None, Vec::new())));
    for i in 1..4 {
        let seen = seen.clone();
        let follow = move |_, _, message| match message {
            Message::Piece {
                coordinator: 0,
                serial,
                kind: kind @ (RESPONSE | STATE),
                about,
                ref body,
                ..
            } if *seen.borrow_mut().0.get_or_insert(serial) == serial => {
                let indexes = &mut seen.borrow_mut().1;
                if !indexes.contains(&about) {
                    indexes.push(about);
                }
                match plan.get(indexes.iter().position(|index| *index == about).unwrap()) {
                    Some(b'g') => None,
                    Some(b'm') if kind == RESPONSE => {
                        let mut values = get_values(body, 1280).unwrap();
                        values[7] = (values[7] + 4_000_000) % 8_380_417;
                        let mut body = Vec::new();
                        put_values(&mut body, &values);
                        Some(piece(0, serial, RESPONSE, about, body))
                    }
                    _ => Some(message),
                }
            }
            message => Some(message),
        };
        world.faults.insert(i, Box::new(follow));
    }
    world.run(64);
    assert!(seen.borrow().1.len() > plan.len());
    most_keys(&world)
}

#[test]
fn two_attempts_given_up_in_a_row_or_four_with_no_signature_wear_a_key() {
    let plans: [&[u8]; 8] = [b"gg", b"gsg", b"gmg", b"mmmm", b"mmm", b"gmmm", b"mmmg", b"gmmsm"];
    assert_eq!(plans.map(keys_after), [2, 1, 1, 2, 1, 2, 2, 1]);
}

/// Coordinator 0 stops after the echoes, and its name then carries false openings and asks to member 1.
#[test]
fn the_asks_of_an_attempt_are_bounded() {
    for kind in [ASK, OPENED] {
        let mut world = World::plain(4, config(), 1);
        while world.first().keys().all(|height| height % 4 != 0) {
            world.run(1);
        }
        let newest = Rc::new(RefCell::new(None));
        let note = newest.clone();
        let keep = move |_, _, message| match message {
            Message::Piece { coordinator: 0, serial, kind: TAG, about, .. } => {
                note.borrow_mut().replace((serial, about)).and(None).or(Some(message))
            }
            Message::Piece { coordinator: 0, kind: SHARE | OPENED | ASK, .. } => None,
            message => Some(message),
        };
        world.faults.insert(0, Box::new(keep));
        while newest.borrow().is_none() {
            world.run(1);
        }
        let (serial, index) = newest.borrow().unwrap();
        world.nodes[0] = None;
        world.wait(200);
        let junk = piece(0, serial, kind, index, vec![0; if kind == ASK { 0 } else { 1 + SEED_LEN * 2 }]);
        (0..10).for_each(|_| world.inject(0, 1, &junk));
        world.wait(120);
        world.seen.clear();
        world.inject(0, 1, &piece(0, serial, ASK, index, Vec::new()));
        world.inject(0, 2, &piece(0, serial, ASK, index, Vec::new()));
        world.wait(120);
        let states = |from| world.seen.iter().filter(|seen| (seen.1, seen.2) == (from, STATE)).count();
        assert_eq!((states(1), states(2)), (0, 1), "{kind}");
    }
}

/// Member 3 complains falsely of dealer 1, 2 or both. The dealer, or member 3, supplies the true parcels.
#[test]
fn a_parcel_is_read_on_a_report_or_for_up_to_f_complaints() {
    for (dealers, blamed, by, barred) in [
        (&[1][..], &[1][..], 3, true),
        (&[1], &[1], 1, false),
        (&[1, 2], &[1, 2], 3, true),
        (&[1, 2], &[2], 3, false),
    ] {
        let mut world = World::plain(4, Config { slots: 8, ..config() }, 13);
        let kept = Rc::new(RefCell::new(Vec::new()));
        for dealer in dealers.iter().copied() {
            let seen = kept.clone();
            let tap = move |_, to, message| {
                if let Message::Piece { coordinator: 0, serial, kind: PARCEL, total, offset, body, .. } =
                    &message
                    && to == 3
                {
                    let (serial, total, offset, body) = (*serial, *total, *offset, body.clone());
                    let about = (dealer as u64) << 8 | 3;
                    let supply =
                        Message::Piece { coordinator: 0, serial, kind: SUPPLY, about, total, offset, body };
                    seen.borrow_mut().push(supply);
                }
                Some(message)
            };
            world.faults.insert(dealer, Box::new(tap));
        }
        let complain = move |_, _, mut message| {
            if let Message::Piece { coordinator: 0, kind, total, body, .. } = &mut message
                && *kind == REPLY + FRONTS
            {
                blamed.iter().for_each(|dealer| body[*dealer] = COMPLAINT);
                body.resize(4 + 64 * blamed.len(), 0);
                *total = body.len() as u64;
            }
            Some(message)
        };
        world.faults.insert(3, Box::new(complain));
        while world.seen.iter().all(|(_, _, kind)| *kind != COUNT) {
            if world.seen.iter().any(|(_, _, kind)| *kind == FRONTS) {
                let mut due = kept.take();
                due.sort_by_key(|m| if let Message::Piece { about, .. } = m { *about } else { 0 });
                due.iter().for_each(|supply| world.inject(by, 0, supply));
            }
            world.wait(10);
        }
        assert_eq!(world.nodes[0].as_ref().unwrap().barred().contains(&3), barred, "{blamed:?} by {by}");
    }
}

/// Runs both forms of the module beside a garbled member and one that flips bits of these kinds.
fn side_by_side<const MODE: u8>(seed: u64, kinds: &'static [u64]) {
    let mut world = common::World::<IdealRoot, Twin<MODE>>::plain(7, config(), seed);
    world.garbled = Some(seed as usize % 7);
    world.faults.insert((seed as usize + 3) % 7, change(kinds, 0, flip));
    world.run(130);
    world.assert_true();
    assert!(world.first().len() > 10);
}

#[test]
fn the_module_acts_as_its_second_form() {
    side_by_side::<ALWAYS>(1, &[TAG, SHARE, RESPONSE, STATE]);
    side_by_side::<ALWAYS>(2, &[PARCEL, SUPPLY, REPLY + SPARES]);
}

#[test]
fn both_forms_take_a_vouched_card_only_if_it_names_no_signer() {
    for signers in [vec![], vec![0], vec![0, 1]] {
        let mut world = common::World::<IdealRoot, Twin<ALWAYS>>::plain(4, config(), 1);
        let terms = card::Terms { domain: world.domain(), coordinator: 0, generation: 0 };
        let shared = signers.is_empty();
        let card = card::Card { terms, members: 4, signers, key: vec![7; 1952] }.encode().unwrap();
        let body = card::statement(card::VOUCH, &card::digest(&card));
        let vouches = [0, 1].map(|i| Voter::sign(&world.parties[i], &body).unwrap()).concat();
        let certificate = [list::encode_head(4, &[0, 1]).unwrap(), vouches].concat();
        world.inject(0, 2, &Message::Card { form: Form::Vouched, card, certificate });
        world.wait(100);
        assert_eq!(world.keys(), usize::from(shared));
    }
}

#[test]
#[should_panic(expected = "the forms")]
fn a_changed_second_form_is_seen() {
    side_by_side::<SKEWED>(1, &[]);
}
