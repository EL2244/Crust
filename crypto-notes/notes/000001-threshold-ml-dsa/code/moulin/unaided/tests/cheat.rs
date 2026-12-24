//! False values at each opening. Before and during loading a check ends the session. In the online rounds no party
//! checks a value, and the cover hides the response.
mod common;

use std::collections::BTreeSet;

use common::lies::{MOD_P, MOD_Q, add, bytes, replace, response_sum, step_of, watch};
use common::{Ended, Group, STANDARD, batch, committee, keygen, lucky, reshare, sign, spend};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::field::{Fp, P, Q};
use moulin_core::hash::watch::calls;
use moulin_core::pack::read_values;
use moulin_unaided::engine::{Engine, Lattice, Plain};
use moulin_unaided::{Abort, Committee, Crs, Keygen, Prepare, Share};

const SEEDS: Seeds = Seeds::Fixed("cheat");
/// The values of the key vector with its MAC key and MACs, of the conversion's masked sums, and of one masked w.
const KEY: usize = 5_895;
const CONVERSION: usize = 1_301;
const PACKED_W: usize = 768;

fn group(crs: &mut Crs, t: usize, n: usize) -> Group {
    lucky(|number| keygen::<Plain>(&mut Meter::new(n), crs, (t, n), STANDARD, SEEDS, number)).unwrap()
}

/// Pearson's statistic of values mod P on 64 equal ranges. It has mean 63 and deviation 11.2 on uniform values.
fn chi_squared(values: &[Fp]) -> f64 {
    let mut counts = [0.0; 64];
    values.iter().for_each(|x| counts[(x.value() as u128 * 64 / P as u128) as usize] += 1.0);
    let due = values.len() as f64 / 64.0;
    counts.iter().map(|count| (count - due) * (count - due) / due).sum()
}

/// The sums of the last round over a batch of 12, under an error on one value of one online round. It gives the sums
/// with no cover, which lie below 3q at all places, and the others.
fn responses(lie: Option<(usize, usize, u64)>, number: u64) -> [Vec<Vec<Fp>>; 2] {
    let (mut crs, mut meter) = (Crs::new(), Meter::new(3));
    let group = group(&mut crs, 3, 3);
    let mut ready = batch::<Plain>(&mut meter, &mut crs, &group, &[1, 2, 3], 12, SEEDS, number).unwrap();
    let log = watch(&mut meter, move |hop, message| match lie {
        Some((step, index, error)) if hop.from_party && hop.party == 1 && hop.step == step => {
            add(message, 0, MOD_P, index, error)
        }
        _ => {}
    });
    let [mut bare, mut covered] = [Vec::new(), Vec::new()];
    for attempt in ready.coordinator.left() {
        let signed = sign(&mut meter, &mut ready, &[attempt], b"message").unwrap();
        let Some(sum) = response_sum(&log) else { continue };
        let small = sum.iter().filter(|x| x.value() < 3 * Q as u64).count();
        assert!(small == sum.len() || small <= 1, "a response shows whole, or not at all");
        assert!(small == sum.len() || signed.is_empty(), "a covered response gives no signature");
        if small == sum.len() { &mut bare } else { &mut covered }.push(sum);
    }
    [bare, covered]
}

#[test]
fn an_honest_attempt_shows_its_response_or_a_uniform_vector() {
    let [bare, covered] = responses(None, 0);
    assert!(bare.len() >= 3 && covered.len() >= 3, "{} pass and {} do not", bare.len(), covered.len());
    assert!(chi_squared(&covered.concat()) < 130.0);
    // The control: responses with no cover fail the same test.
    assert!(chi_squared(&bare.concat()) > 1e4);
}

#[test]
fn a_false_sum_in_an_online_round_leaves_each_response_under_the_cover() {
    // The least error on w, which mostly keeps the challenge; a small and a large one on v; one on each coordinate
    // of the masked check value.
    let lies = [(0, 5, 1), (0, 767, 1 << 21), (1, 0, 1), (1, 0, P / 3), (2, 0, 1), (2, 1, 1), (2, 2, P - 1)];
    for (number, lie) in lies.into_iter().enumerate() {
        let [bare, covered] = responses(Some(lie), 1 + number as u64);
        assert!(bare.is_empty() && covered.len() >= 11, "{lie:?} lets {} responses show", bare.len());
        let statistic = chi_squared(&covered.concat());
        assert!(statistic < 130.0, "{lie:?} gives {statistic}");
    }
}

/// Who lies: party 0 in its message, or the coordinator in its replies to all. The coordinator of the library makes
/// the public checks too, so only a lie in its replies shows that the parties make them.
#[derive(Clone, Copy, PartialEq)]
enum By {
    Party,
    Coordinator,
}

/// How a session ends under one lie, in the round that lies this far after the round whose messages have a known
/// length. The honest session passes first.
fn under<T>(
    phase: Phase,
    (by, length, after): (By, usize, isize),
    mut session: impl FnMut(&mut Meter) -> Result<T, Ended>,
    change: impl Fn(&mut Vec<u8>) + 'static,
) -> Option<Ended> {
    let mut meter = Meter::new(7);
    let log = watch(&mut meter, |_, _| {});
    assert!(session(&mut meter).is_ok(), "the honest session passes");
    let round = step_of(&log, phase, length).strict_add_signed(after);
    let mut meter = Meter::new(7);
    watch(&mut meter, move |hop, message| {
        let by_party = by == By::Party && hop.from_party && hop.party == 0 && hop.step == round;
        if by_party || by == By::Coordinator && !hop.from_party && hop.step == round + 1 {
            change(message)
        }
    });
    session(&mut meter).err()
}

#[test]
fn loading_refuses_a_false_key_and_bears_a_false_masked_w() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 3);
    let mut end = |index: usize| {
        let session = |meter: &mut Meter| batch::<Plain>(meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0);
        under(Phase::Offline, (By::Coordinator, LOADING, 0), session, move |m| add(m, 0, MOD_P, index, 1))
    };
    // A coefficient of s1, of s2 and of Gamma, the MAC key, and a MAC.
    for index in [0, 1_280, 2_816, 2_946, 2_949, KEY - 1] {
        assert_eq!(end(index), Some(Ended::all(2, Abort::MacCheck)), "value {index}");
    }
    assert_eq!(end(KEY), None);
}

/// A key generation of 2 of 3 that passes, as a session to replay.
fn passing<E: Engine + Send>(crs: &mut Crs) -> impl FnMut(&mut Meter) -> Result<Group, Ended> {
    let passes = |n| keygen::<E>(&mut Meter::new(3), crs, (2, 3), STANDARD, SEEDS, n).map(|_| n);
    let number = lucky(passes).unwrap();
    move |meter| keygen::<E>(meter, crs, (2, 3), STANDARD, SEEDS, number)
}

/// The round that masks s1 over the integers has a length of its own, and the others are counted from it.
const MASKED_S1: usize = bytes(CONVERSION);
/// The bytes that a dealer encrypts to one receiver: values mod P and then values mod q.
const DEALT: [usize; 2] = [bytes(KEY + 6), (23 * CONVERSION).div_ceil(8)];

#[test]
fn key_generation_refuses_each_false_value() {
    let mut crs = Crs::new();
    let mut session = passing::<Plain>(&mut crs);
    let mut end = |by, after, start: fn(usize) -> usize, field, index| {
        under(Phase::Keygen, (by, MASKED_S1, after), &mut session, move |m| {
            let start = start(m.len());
            add(m, start, field, index, 1)
        })
    };
    let mut told = |after, index| end(By::Coordinator, after, |_| 0, MOD_P, index);
    let all = |abort| Some(Ended::all(3, abort));
    // The random sums that test the dealing, and the last opening of the program.
    assert_eq!((told(-19, 0), told(-19, 5)), (all(Abort::DegreeModP), all(Abort::DegreeModP)));
    assert_eq!(told(-6, 0), all(Abort::Openings));
    // The masked s1, which no MAC covers; the late seed; the test bits, a sum of the conversion, and t.
    assert_eq!(told(0, 7), all(Abort::DegreeModQ));
    assert_eq!(told(1, 11), all(Abort::MacCheck));
    for index in [0, 3, 24, 1_559] {
        assert_eq!(told(4, index), all(Abort::MacCheck), "value {index}");
    }
    // A dealer that deals a false share, mod P or mod q.
    let public = |abort| Some(Ended::Coordinator(abort));
    assert_eq!(end(By::Party, -21, |len| len - DEALT[0] - DEALT[1], MOD_P, 7), public(Abort::DegreeModP));
    assert_eq!(end(By::Party, -21, |len| len - DEALT[1], MOD_Q, 7), public(Abort::DegreeModQ));
}

#[test]
fn the_lattice_engine_refuses_a_false_opening_at_its_final_check() {
    let mut crs = Crs::new();
    let lie = (By::Coordinator, MASKED_S1, -6);
    let end = under(Phase::Keygen, lie, passing::<Lattice>(&mut crs), |m| add(m, 0, MOD_P, 0, 1));
    assert_eq!(end, Some(Ended::all(3, Abort::Openings)));
}

#[test]
fn a_resharing_refuses_each_false_value() {
    let mut crs = Crs::new();
    let old = group(&mut crs, 2, 3);
    let mut told = |after, index: usize| {
        let session = |meter: &mut Meter| reshare::<Plain>(meter, &mut crs, &old, &[1, 3], (3, 4), SEEDS, 0);
        let lie = (By::Coordinator, bytes(KEY + CONVERSION), after);
        under(Phase::Reshare, lie, session, move |m| add(m, 0, MOD_P, index, 1))
    };
    // The random sums that test the dealing; the key, a MAC and the masked s1 at loading; the late seed.
    assert_eq!(told(-7, 0), Some(Ended::all(6, Abort::DegreeModP)));
    assert_eq!(told(-7, 5), Some(Ended::all(6, Abort::DegreeModP)));
    assert_eq!(told(0, 0), Some(Ended::all(2, Abort::MacCheck)));
    assert_eq!(told(0, KEY - 1), Some(Ended::all(2, Abort::MacCheck)));
    assert_eq!(told(0, KEY + 7), Some(Ended::all(6, Abort::DegreeModQ)));
    assert_eq!(told(1, 0), Some(Ended::all(2, Abort::MacCheck)));
    // A sum of the conversion fails its MAC at the two signers, and the test of degree at the four new parties.
    let both = (0..6).map(|place| (place, if place < 2 { Abort::MacCheck } else { Abort::DegreeModQ }));
    assert_eq!(told(4, 0), Some(Ended::Parties(both.collect())));
}

#[test]
fn a_coordinator_that_tells_two_stories_fails_the_next_echo() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 3);
    let mut meter = Meter::new(3);
    let log = watch(&mut meter, |_, _| {});
    batch::<Plain>(&mut meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0).unwrap();
    let step = step_of(&log, Phase::Offline, LOADING) + 1;
    // The false masked w goes to one party alone, where the same lie to both would pass.
    watch(&mut meter, move |hop, message| {
        if !hop.from_party && hop.party == 0 && hop.step == step {
            add(message, 0, MOD_P, KEY, 1)
        }
    });
    let end = batch::<Plain>(&mut meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0).err();
    assert_eq!(end, Some(Ended::all(2, Abort::Echo)));
}

/// In a resharing, old parties hash the fields that only they read into the digest that the new parties also hold. A
/// coordinator that changes such a field for one old party alone is seen at the next echo.
#[test]
fn a_coordinator_that_tells_two_stories_in_a_resharing_fails_the_next_echo() {
    let mut crs = Crs::new();
    let old = group(&mut crs, 2, 3);
    let mut meter = Meter::new(7);
    let log = watch(&mut meter, |_, _| {});
    reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 3], (3, 4), SEEDS, 0).unwrap();
    // A round whose reply gives the new parties the hash of the other fields alone, and the old parties those fields.
    let step = {
        let log = log.borrow();
        let to = |step: usize, party: usize| {
            log.iter().find(|(hop, _)| {
                hop.phase == Phase::Reshare && !hop.from_party && hop.step == step && hop.party == party
            })
        };
        let steps = log
            .iter()
            .filter(|(hop, _)| hop.phase == Phase::Reshare && !hop.from_party)
            .map(|(hop, _)| hop.step);
        let mut found = None;
        for step in steps {
            if let (Some((_, old)), Some((_, new))) = (to(step, 0), to(step, 3))
                && found.is_none()
                && new.len() == 64
                && old.len() > 64
            {
                found = Some(step);
            }
        }
        found.expect("a round whose fields only the old parties read")
    };
    let mut meter = Meter::new(7);
    watch(&mut meter, move |hop, message| {
        if !hop.from_party && hop.phase == Phase::Reshare && hop.step == step && hop.party == 0 {
            message[0] ^= 1
        }
    });
    let end = reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 3], (3, 4), SEEDS, 0).err();
    let echoes =
        matches!(&end, Some(Ended::Parties(aborts)) if aborts.iter().all(|(_, abort)| *abort == Abort::Echo));
    assert!(echoes, "{end:?}");
}

/// The round that loads the key into a batch of four, from which the other rounds of a batch are counted.
const LOADING: usize = bytes(KEY + 4 * PACKED_W);

#[test]
fn a_batch_refuses_false_lists_forms_and_squares() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 3);
    let mut end = |after, change: fn(&mut Vec<u8>)| {
        let session = |meter: &mut Meter| batch::<Plain>(meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0);
        under(Phase::Offline, (By::Coordinator, LOADING, after), session, change)
    };
    // The list of nonces with the first one changed, a reply one byte short, and a sum that is not below P.
    assert_eq!(end(-17, |m| m[0] ^= 1), Some(Ended::Parties(vec![(0, Abort::OwnEntry)])));
    assert_eq!(end(0, |m| m.truncate(m.len() - 1)), Some(Ended::all(2, Abort::Form)));
    assert_eq!(end(0, |m| replace(m, 0, 44, 9, |_| P)), Some(Ended::all(2, Abort::Form)));
    // An opened square becomes 0 or a non-square, which shows at once, or another square, which the final check sees.
    assert_eq!(end(-14, |m| replace(m, 0, 44, 0, |_| 0)), Some(Ended::all(2, Abort::OpenedValue)));
    assert_eq!(end(-14, |m| replace(m, 0, 44, 0, |x| 7 * x % P)), Some(Ended::all(2, Abort::OpenedValue)));
    assert_eq!(end(-14, |m| replace(m, 0, 44, 0, |x| 4 * x % P)), Some(Ended::all(2, Abort::Openings)));
}

/// A coordinator may replay a party whose source repeats, and change one reply. The party's next message must then
/// share no value with the one that it sent the first time, or the difference would show its shares.
#[test]
fn one_false_reply_changes_every_value_of_the_next_message() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 3);
    let mut sent = |lie: Option<(Phase, usize, usize)>| {
        let mut meter = Meter::new(3);
        let log =
            watch(&mut meter, move |hop, message| match lie {
                Some((phase, step, byte))
                    if (hop.phase, hop.step, hop.party, hop.from_party) == (phase, step, 0, false) =>
                {
                    // A square stays a square, and bit 14 of the packed w moves no rounded value, so the pick stays.
                    replace(message, byte, 44, 0, |x| {
                        if phase == Phase::Online { x ^ 1 << 14 } else { 4 * x % P }
                    })
                }
                _ => {}
            });
        if let Ok(mut ready) = batch::<Plain>(&mut meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0) {
            let _ = sign(&mut meter, &mut ready, &[0], b"message");
        }
        log
    };
    let honest = sent(None);
    let loading = step_of(&honest, Phase::Offline, LOADING);
    let of = |log: &common::lies::Log, phase, step| -> Vec<Fp> {
        let log = log.borrow();
        let at = log
            .iter()
            .find(|(hop, _)| (hop.phase, hop.step, hop.party, hop.from_party) == (phase, step, 0, true));
        let message = &at.expect("the party answers").1;
        // The upload follows three commitments of 128 bytes. All other messages here hold values alone.
        read_values(&message[if (phase, step) == (Phase::Offline, 1) { 384 } else { 0 }..])
    };
    // The other party's nonce, then the reply before each of the first seven openings of the program, and the reply
    // before each later online round.
    let offline = [(1, 64)].into_iter().chain((loading - 13..loading - 6).map(|step| (step, 0)));
    let steps = offline
        .map(|(step, byte)| (Phase::Offline, step, byte))
        .chain((1..4).map(|step| (Phase::Online, step, 0)));
    for (phase, step, byte) in steps {
        let [first, again] = [&honest, &sent(Some((phase, step, byte)))].map(|log| of(log, phase, step));
        let equal = first.iter().zip(&again).filter(|(a, b)| a == b).count();
        assert!(
            first.len() == again.len() && equal == 0,
            "{phase:?} {step}: {equal} of {} values stay",
            first.len()
        );
    }
    // The control: with no lie the replay repeats each message.
    assert!(*sent(None).borrow() == *honest.borrow());
}

/// After a changed reply to round 2 or 3, the party's pads of the next round read other inputs.
#[test]
fn online_pads_read_the_last_reply() {
    let mut crs = Crs::new();
    let group = group(&mut crs, 2, 3);
    let mut inputs = |step: usize, round: u8| {
        let work = || {
            let mut meter = Meter::new(3).with_threaded_parties();
            watch(&mut meter, move |hop, message| {
                if (hop.phase, hop.step, hop.from_party) == (Phase::Online, step, false) {
                    replace(message, 0, 44, 0, |x| (x + 1) % P)
                }
            });
            let mut ready = batch::<Plain>(&mut meter, &mut crs, &group, &[1, 3], 4, SEEDS, 0).unwrap();
            let _ = sign(&mut meter, &mut ready, &[0], b"message");
        };
        let made = calls(|_| false, work).1;
        let pads = made.iter().filter(|call| call.label == "u/online" && call.parts[3] == [round]);
        BTreeSet::from_iter(pads.map(|call| call.input))
    };
    for step in [2, 3] {
        let (honest, lied) = (inputs(9, step as u8 + 1), inputs(step, step as u8 + 1));
        assert!(!honest.is_empty() && !lied.is_empty() && honest.is_disjoint(&lied), "step {step}");
    }
}

#[test]
fn a_malformed_public_key_ends_key_generation() {
    let (identities, good) = committee(2, 2, STANDARD, SEEDS, 0);
    let keys = [identities[0].public_key().to_vec(), vec![0xff; 1_568]];
    let bad = Committee::new(2, STANDARD, &keys, [0; 32], 0).unwrap();
    let second_round = |committee: &Committee| {
        let mut crs = Crs::new();
        crs.prepare_keygen(committee)?;
        let (mut coordinator, task) = Keygen::<Plain>::coordinator(committee)?;
        let (mut party, nonce) = Keygen::<Plain>::party(&crs, &identities[0], committee, &task, [1; 64])?;
        coordinator.take(0, &nonce)?;
        coordinator.take(1, &[2; 64])?;
        party.round(&crs, &coordinator.close(&crs)?.replies.to(0)).map(drop)
    };
    assert_eq!((second_round(&good), second_round(&bad)), (Ok(()), Err(Abort::KemKey)));
    for seed in [0, 7] {
        let line = [&[0; 1_536][..], &[seed; 32]].concat();
        let blank = Committee::new(2, STANDARD, &[keys[0].clone(), line], [0; 32], 0).unwrap();
        assert_eq!(second_round(&blank), Err(Abort::KemKey));
    }
}

/// A stored share reads back whole and signs, and a damaged one or one of another committee is refused.
#[test]
fn a_stored_share_reads_back_or_is_refused() {
    let mut crs = Crs::new();
    let mut group = group(&mut crs, 2, 3);
    let stored: Vec<Vec<u8>> = group.shares.iter().map(|share| share.write().to_vec()).collect();
    for place in [0, stored[0].len() / 2, stored[0].len() - 1] {
        let mut damaged = stored[0].clone();
        damaged[place] ^= 1;
        assert!(Share::read(&group.committee, &damaged).is_none());
    }
    assert!(Share::read(&group.committee, &stored[0][1..]).is_none());
    assert!(Share::read(&committee(2, 3, STANDARD, SEEDS, 1).1, &stored[0]).is_none());
    group.shares = stored.iter().map(|bytes| Share::read(&group.committee, bytes).unwrap()).collect();
    assert!(spend::<Plain>(&mut Meter::new(3), &mut crs, &group, 1, 4, SEEDS).is_ok());
}
