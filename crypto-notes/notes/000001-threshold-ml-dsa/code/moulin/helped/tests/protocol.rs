//! Whole sessions with honest and with cheating parties. Each refusal stands beside a run that passes.
#![allow(clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use std::cell::RefCell;
use std::rc::Rc;

use harness::meter::Hop;
use harness::seed::Seeds;
use harness::{Meter, Phase, stock};
use moulin_core::field::{Fp, Fq, Q};
use moulin_core::fips::{LEN_K, Matrix, PublicKey};
use moulin_core::hash::encode;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_helped::committee::{self, batch, pick_signers, read_batch, read_share};
use moulin_helped::coordinator::{Batching, Fallback, FourRounds, Keying, long, long_key_file};
use moulin_helped::deposit::{LONG, Long, Prepare, Ready, SHORT};
use moulin_helped::keygen::KeyGen;
use moulin_helped::reshare::Reshare;
use moulin_helped::sealed;
use moulin_helped::short::Short;
use moulin_helped::tags::{HELD, KEY_EXTRA};
use moulin_majority::channel::{Channel, empty, single};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Turn};
use moulin_majority::key::WIDE;
use moulin_majority::sealed::{Source, sealed_task};
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::{Signing, image};
use moulin_majority::suite::{D, DQ, SIGN_ECHO};
use moulin_majority::wire::Field;
use moulin_majority::{Abort, Step, key_file};
use run::{World, framed, selector};

/// A key on the first n of 2n + 2 machines.
fn keyed(t: usize, f: usize, n: usize) -> (World, Shared) {
    let mut world = World::unsealed(2 * n + 2, Seeds::Fixed("tests"));
    let committee = world.committee(t, f, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    (world, shared)
}

/// A ready batch of twelve attempts at 2 of 3, where party 1 helps parties 2 and 3.
fn ready() -> (World, Shared, Task, Ready) {
    let (mut world, shared) = keyed(2, 1, 3);
    let task = batch(&shared, &[1, 2, 3], &[2, 3], 12, 0, 0).unwrap();
    let ready = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
    (world, shared, task, ready)
}

/// A meter that changes the lowest bit of one byte in the messages that the test picks.
fn flipping(n: usize, at: impl Fn(Hop) -> Option<usize> + 'static) -> Meter {
    let mut meter = Meter::new(n);
    meter.tamper(move |hop, mut message| {
        if let Some(byte) = at(hop).filter(|&byte| byte < message.len()) {
            message[byte] ^= 1;
        }
        Some(message)
    });
    meter
}

/// Spends all attempts in short phases, and gives the count of signatures and the outcomes of party 2's own test.
fn spend(
    world: &mut World,
    shared: &Shared,
    task: &Task,
    ready: &mut Ready,
    meter: &mut Meter,
) -> (usize, Vec<bool>) {
    let (mut signed, mut passed) = (0, Vec::new());
    for number in ready.batch().left() {
        let signatures =
            world.sign_short(meter, ready, 0, task, &[number], &framed(b"c", b"m")).ok().unwrap();
        signatures.iter().for_each(|s| stock::assert_verifies(shared.key.bytes(), b"c", b"m", s));
        signed += signatures.len();
        passed.push(world.nodes[1].passed.unwrap());
    }
    (signed, passed)
}

#[test]
fn signers_sign_alone_once_the_helper_has_left() {
    let (mut world, shared, task, mut ready) = ready();
    world.nodes[0] = Default::default();
    let (signed, passed) = spend(&mut world, &shared, &task, &mut ready, &mut Meter::new(3));
    assert!(signed >= 2 && passed.iter().all(|&p| p), "{signed} {passed:?}");
}

#[test]
fn short_and_long_phases_share_a_batch() {
    let (mut world, shared, task, mut ready) = ready();
    let (left, meter, message) = (ready.batch().left(), &mut Meter::new(3), framed(b"", b"m"));
    let short = world.sign_short(meter, &mut ready, 0, &task, &left[..6], &message).ok().unwrap();
    let long = world.sign_long(meter, &mut ready, 0, &task, &left[6..], &message).ok().unwrap();
    assert!(!short.is_empty() && !long.is_empty());
    short.iter().chain(&long).for_each(|s| stock::assert_verifies(shared.key.bytes(), b"", b"m", s));
}

#[test]
fn batches_with_no_helper_and_with_spare_helpers_sign() {
    let (mut world, shared) = keyed(3, 1, 5);
    for (set, signers) in [(&[1, 3, 5][..], [1, 3, 5]), (&[1, 2, 3, 4, 5][..], [2, 4, 5])] {
        let (task, meter) = (batch(&shared, set, &signers, 8, 0, 0).unwrap(), &mut Meter::new(5));
        let mut ready = world.prepare(meter, &shared, 0, &task).ok().unwrap();
        let left = ready.batch().left();
        assert!(
            !world
                .sign_short(meter, &mut ready, 0, &task, &left, &framed(b"", b"m"))
                .ok()
                .unwrap()
                .is_empty()
        );
    }
}

#[test]
fn a_packed_batch_signs_with_signers_past_the_least_parties() {
    let (mut world, shared) = keyed(4, 3, 10);
    let (set, meter) = (Vec::from_iter(1..=10), &mut Meter::new(10));
    let task = batch(&shared, &set, &[2, 5, 9, 10], 12, 2, 7).unwrap();
    assert_eq!(task.group.points(&task.group.holders), [1, 2, 3, 4, 5, 9, 10]);
    // With fewer than 2f + 1 holders the task is refused, as a call and as bytes.
    let mut few = task.clone();
    few.parts[7][1] = 6;
    assert!(
        batch(&shared, &set, &[2, 5, 9, 10], 12, 2, 6).is_none()
            && read_batch(&few.write(), &shared).is_none()
    );
    assert!(read_batch(&task.write(), &shared).is_some());
    let mut ready = world.prepare(meter, &shared, 0, &task).ok().unwrap();
    let (left, message) = (ready.batch().left(), framed(b"", b"m"));
    // A complaint may name each party of the task, so the holders alone are no set for a phase.
    let holders = ready.batch().ch.group.old.clone();
    assert_eq!(FourRounds::start(&mut ready, &holders, &left[..1], &message).err(), Some(Abort::Task));
    assert_eq!(long(&mut ready, &holders, &left[..1], &message).err(), Some(Abort::Task));
    assert!(!world.sign_short(meter, &mut ready, 0, &task, &left[..6], &message).ok().unwrap().is_empty());
    assert!(!world.sign_long(meter, &mut ready, 0, &task, &left[6..], &message).ok().unwrap().is_empty());
}

/// The sums of round 4, for each attempt in turn, with each message passed through the function.
fn last_sums(with: impl Fn(Hop, &mut Vec<u8>) + 'static) -> Vec<(bool, Vec<Fp>)> {
    let (mut world, _, task, mut ready) = ready();
    let (seen, mut meter, mut out) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3), Vec::new());
    let tap = seen.clone();
    meter.tamper(move |hop, mut message| {
        with(hop, &mut message);
        if hop.from_party && hop.step == 3 {
            tap.borrow_mut().push(read_values::<Fp>(&message));
        }
        Some(message)
    });
    // The coordinator's share of round 4 follows from its terms, so the test follows the phase itself.
    for number in ready.batch().left() {
        let before = world.coordinator_share.len();
        let signed =
            world.sign_short(&mut meter, &mut ready, 0, &task, &[number], &framed(b"", b"m")).ok().unwrap();
        let terms: Vec<_> = seen.borrow_mut().drain(..).collect();
        if let (2, Some(own)) = (terms.len(), world.coordinator_share.get(before)) {
            out.push((
                !signed.is_empty(),
                (0..own.len()).map(|k| own[k] + terms[0][k] + terms[1][k]).collect(),
            ));
        }
    }
    out
}

/// Whether the sums are integer sums of two shares below q, so that the response shows.
fn opens(sums: &[Fp]) -> bool {
    let small = sums.iter().filter(|x| x.value() < 2 * Q as u64).count();
    assert!(small == sums.len() || small < 4, "a response shows in whole or not at all");
    small == sums.len()
}

#[test]
fn a_response_opens_only_for_a_true_v_and_an_accepted_attempt() {
    let honest = last_sums(|_, _| ());
    assert!(
        honest.iter().any(|(_, sums)| opens(sums))
            && honest.iter().all(|(signed, sums)| !signed || opens(sums))
    );
    // Each rejected attempt has a cover of its own, so no difference of two sums is small.
    let shut: Vec<_> = honest.iter().map(|x| &x.1).filter(|sums| !opens(sums)).collect();
    let apart =
        |a: &[Fp], b: &[Fp]| a.iter().zip(b).any(|(&x, &y)| (x - y).centred().unsigned_abs() > 2 * Q as u64);
    assert!(shut.len() > 1 && (1..shut.len()).all(|i| (0..i).all(|j| apart(shut[i], shut[j]))));
    // Party 3 shifts its share of v, and then of the masked error.
    for (step, shift) in [(1, -3), (1, -2), (1, -1), (1, 1), (1, 2), (1, 3), (2, 1)] {
        let sums = last_sums(move |hop, message| {
            if hop.from_party && hop.party == 2 && hop.step == step {
                let first = read_values::<Fp>(&message[..11])[0] + Fp::from_i64(shift);
                let low = write_values(&[first]);
                message[..5].copy_from_slice(&low[..5]);
                message[5] = message[5] & 0xf0 | low[5];
            }
        });
        assert!(
            sums.len() > 6 && sums.iter().all(|(signed, sums)| !signed && !opens(sums)),
            "{step} {shift}"
        );
    }
}

/// Whether party 2 sends zeros in round 4 of one phase on two attempts, and what it sent in round 3.
fn two_attempts(with: impl Fn(Hop, &mut Vec<u8>) + 'static) -> (bool, Vec<u8>) {
    let (mut world, _, task, mut ready) = ready();
    let (sent, mut meter, left) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3), ready.batch().left());
    let tap = sent.clone();
    meter.tamper(move |hop, mut message| {
        with(hop, &mut message);
        if hop.from_party && hop.party == 1 {
            tap.borrow_mut().push(message.clone());
        }
        Some(message)
    });
    world.sign_short(&mut meter, &mut ready, 0, &task, &left[..2], b"\0\0m").ok().unwrap();
    let sent = sent.borrow();
    assert_eq!(sent[3].len(), Vector::values(2_560).len());
    (sent[3].iter().all(|&x| x == 0), sent[2].clone())
}

#[test]
fn the_verdict_reads_each_attempt_and_coefficient_and_its_kept_share() {
    let verdicts = Vector::values(8).len();
    let (zeros, third) = two_attempts(|_, _| ());
    let sent = read_values::<Fq>(&third[verdicts..]);
    assert!(!zeros && (0..32).all(|k| (sent[k] == Fq::ZERO) == (k % 2 == 0)));
    // Party 3 lies on w of the second attempt alone, and then on the last coefficient of party 2's last verdict.
    for (step, byte) in [(0, Vector::values_q(1_536).len()), (2, verdicts + Vector::values_q(30).len())] {
        let lie = move |hop: Hop, message: &mut Vec<u8>| {
            if hop.from_party && hop.party == 2 && hop.step == step {
                message[byte] ^= 1;
            }
        };
        assert!(two_attempts(lie).0, "round {}", step + 1);
    }
    // It lies on w, and the coordinator reports 0 for all verdicts.
    let lie = move |hop: Hop, message: &mut Vec<u8>| {
        if hop.from_party && hop.party == 2 && hop.step == 0 {
            message[0] ^= 1;
        } else if !hop.from_party && hop.step == 3 {
            message[4 + verdicts..].fill(0);
        }
    };
    assert!(two_attempts(lie).0);
}

#[test]
fn a_false_w_or_a_false_verdict_makes_an_honest_signer_send_zeros() {
    // Party 3 lies on w in round 1, on the masked error of w in round 2, and on party 2's verdict in round 3.
    for (step, byte) in [(0, 0), (1, Vector::values(1).len()), (2, Vector::values(4).len()), (9, 0)] {
        let (mut world, shared, task, mut ready) = ready();
        let (zeros, mut meter) = (Rc::new(RefCell::new(Vec::new())), Meter::new(3));
        let tap = zeros.clone();
        meter.tamper(move |hop, mut message| {
            if hop.from_party && hop.party == 2 && hop.step == step {
                message[byte] ^= 1;
            }
            if hop.from_party && hop.party == 1 && hop.step == 3 {
                tap.borrow_mut().push(message.iter().all(|&x| x == 0));
            }
            Some(message)
        });
        let (signed, _) = spend(&mut world, &shared, &task, &mut ready, &mut meter);
        let (zeros, honest) = (zeros.borrow(), step == 9);
        assert!(
            zeros.len() >= 6 && zeros.iter().all(|&z| z != honest) && (signed > 0) == honest,
            "round {}",
            step + 1
        );
    }
}

#[test]
fn a_false_response_gives_no_signature() {
    let (mut world, shared, task, mut ready) = ready();
    let mut meter = flipping(3, |hop| (hop.from_party && hop.party == 2 && hop.step == 3).then_some(0));
    let (signed, passed) = spend(&mut world, &shared, &task, &mut ready, &mut meter);
    assert!(signed == 0 && passed.iter().all(|&p| p));
}

#[test]
fn unequal_replies_open_nothing() {
    for step in 1..4 {
        let sums = last_sums(move |hop, message| {
            if !hop.from_party && hop.party == 1 && hop.step == step {
                message[4] ^= 1;
            }
        });
        assert!(sums.len() > 6 && sums.iter().all(|(signed, sums)| !signed && !opens(sums)), "reply {step}");
    }
}

/// A batch at 2 of 3 whose deposit round passes through this function.
fn deposited(
    with: impl Fn(Vec<u8>) -> Option<Vec<u8>> + 'static,
) -> (World, Shared, Task, Result<Ready, Findings>) {
    let (mut world, shared) = keyed(2, 1, 3);
    let (task, mut meter) = (batch(&shared, &[1, 2, 3], &[2, 3], 12, 0, 0).unwrap(), Meter::new(3));
    meter.tamper(move |hop, message| {
        if hop.from_party && hop.step == 19 && hop.party == 0 { with(message) } else { Some(message) }
    });
    let ready = world.prepare(&mut meter, &shared, 0, &task);
    (world, shared, task, ready)
}

#[test]
fn a_false_term_spoils_short_phases_and_leaves_long_ones() {
    let (mut world, shared, task, ready) = deposited(|mut term| {
        term[0] ^= 1;
        Some(term)
    });
    let (mut ready, meter, message) = (ready.ok().unwrap(), &mut Meter::new(3), framed(b"", b"m"));
    let left = ready.batch().left();
    assert!(world.sign_short(meter, &mut ready, 0, &task, &left[..6], &message).ok().unwrap().is_empty());
    let long = world.sign_long(meter, &mut ready, 0, &task, &left[6..], &message).ok().unwrap();
    stock::assert_verifies(shared.key.bytes(), b"", b"m", &long[0]);
}

#[test]
fn a_missing_or_malformed_term_is_found() {
    assert_eq!(deposited(|_| None).3.err().unwrap().silent, [1]);
    assert_eq!(deposited(|term| Some(term[1..].to_vec())).3.err().unwrap().cheaters, [1]);
    assert_eq!(deposited(|_| Some(vec![2])).3.err().unwrap().disputes, [(1, 2)]);
    assert!(deposited(Some).3.is_ok());
}

#[test]
fn requests_are_refused_unless_they_name_free_attempts_the_message_and_the_kind() {
    let (mut world, _, _, ready) = ready();
    let (n, message) = (ready.batch().left()[0], framed(b"", b"m"));
    let (short, long) =
        (ready.batch().request(&[n], &message, &[SHORT]), ready.batch().request(&[n], &message, &[LONG]));
    let [helper, signer, other] = [0, 1, 2].map(|i| world.nodes[i].ready.take().unwrap());
    let (mut helper, mut signer, mut other) = (helper, signer, other);
    assert_eq!(helper.sign_short(&short, &message).err(), Some(Abort::Task));
    // Each role has its own call for six rounds, so a signer never starts with no approval.
    assert_eq!(helper.sign_long(&long, &message).err(), Some(Abort::Task));
    assert_eq!(other.help_long(&long, &message).err(), Some(Abort::Task));
    assert!(helper.help_long(&long, &message).is_ok());
    assert_eq!(signer.sign_short(&long, &message).err(), Some(Abort::Task));
    assert_eq!(signer.sign_short(&short, &framed(b"", b"n")).err(), Some(Abort::Task));
    assert!(signer.sign_short(&short, &message).is_ok());
    assert_eq!(signer.sign_short(&short, &message).err(), Some(Abort::Task));
    assert_eq!(signer.sign_long(&long, &message).err(), Some(Abort::Task));
    assert!(other.sign_long(&long, &message).is_ok());
    assert_eq!(other.sign_short(&short, &message).err(), Some(Abort::Task));
}

#[test]
fn a_signer_that_spoils_short_phases_is_left_out_after_a_long_one() {
    let (mut world, shared) = keyed(2, 1, 4);
    let cheat = |hop: Hop| {
        (hop.phase == Phase::Online && hop.from_party && hop.party == 0 && hop.step == 1).then_some(0)
    };
    let mut choice = selector(&shared.committee, 4);
    let stuck = world.serve(&mut flipping(4, cheat), &shared, 0, &mut choice, false, 99, 1).unwrap();
    assert_eq!(stuck, (0, 0), "short phases alone find nobody");
    let (signed, failures) =
        world.serve(&mut flipping(4, cheat), &shared, 0, &mut choice, false, 2, 2).unwrap();
    assert!(signed > 0 && failures > 0 && choice.named() == [1], "{signed} {failures}");
}

#[test]
fn false_tags_fail_key_generation() {
    let moved = Vector::values(WIDE).len() + 1;
    let moved_q = Vector::values(WIDE + KEY_EXTRA[1][0]).len() + Vector::values_q(WIDE).len() + 1;
    for byte in [moved + 11, moved_q + 23, usize::MAX] {
        let mut world = World::unsealed(3, Seeds::Fixed("tests"));
        let committee = world.committee(2, 1, 0, 3);
        let mut meter =
            flipping(3, move |hop| (hop.from_party && hop.party == 0 && hop.step == 23).then_some(byte));
        match world.keygen(&mut meter, &committee, 0) {
            Err(Failure::Abort(abort)) => assert!(abort == Abort::FalseRelation && byte != usize::MAX),
            done => assert!(done.is_ok() && byte == usize::MAX),
        }
    }
}

/// Resharing from parties 1 and 2 of a key at 2 of 3 to 3 of 5, after a change to party 1's share.
fn moved(change: impl Fn(&mut Share), meter: &mut Meter) -> (World, Result<Shared, Failure>) {
    let (mut world, shared) = keyed(2, 1, 3);
    change(world.nodes[0].share.as_mut().unwrap());
    let next = world.committee(3, 2, 3, 5);
    let moved = world.reshare(meter, &shared, 0, &[1, 2], &next, 3);
    (world, moved)
}

#[test]
fn t_old_parties_cannot_hand_on_a_false_share() {
    let refused = |moved| matches!(moved, Err(Failure::Abort(Abort::FalseRelation)));
    for k in [0, 2_943, 2_944, 2_944 + D, 2_944 + 2 * D, HELD[0] - 1] {
        assert!(
            refused(moved(|s| s.mod_p[k] = s.mod_p[k] + Fp::ONE, &mut Meter::new(8)).1),
            "place {k} mod P"
        );
    }
    for k in [0, 1_280, 1_280 + DQ, 1_280 + 2 * DQ, HELD[1] - 1] {
        assert!(
            refused(moved(|s| s.mod_q[k] = s.mod_q[k] + Fq::ONE, &mut Meter::new(8)).1),
            "place {k} mod q"
        );
    }
    let opposite = |s: &mut Share| (s.mod_p[0], s.mod_p[D]) = (s.mod_p[0] + Fp::ONE, s.mod_p[D] - Fp::ONE);
    assert!(refused(moved(opposite, &mut Meter::new(8)).1), "errors that cancel under equal weights");
    let (mut world, moved) = moved(|_| (), &mut Meter::new(8));
    let moved = moved.ok().unwrap();
    let (signed, _) =
        world.serve(&mut Meter::new(8), &moved, 3, &mut selector(&moved.committee, 8), false, 99, 1).unwrap();
    assert!(signed > 0);
    // The tags move with the key, so they guard the next resharing too.
    let last = world.committee(2, 1, 0, 3);
    assert!(
        world.reshare(&mut Meter::new(8), &moved, 3, &[1, 3, 5], &last, 0).is_err(),
        "no share is overwritten"
    );
    for falsify in [false, true] {
        world.nodes[..3].iter_mut().for_each(|node| node.share = None);
        let share = world.nodes[3].share.as_mut().unwrap();
        share.mod_p[5] = share.mod_p[5] + Fp::from_i64(falsify as i64);
        let next = world.reshare(&mut Meter::new(8), &moved, 3, &[1, 3, 5], &last, 0);
        assert!(if falsify { refused(next) } else { next.is_ok() });
    }
}

#[test]
fn each_altered_message_ends_a_resharing() {
    // An old dealer sends a point off its polynomial, and then each later message of a new party is altered.
    for (step, party) in [(1, 0), (2, 0), (2, 3), (3, 0), (3, 3), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3)] {
        let mut meter =
            flipping(8, move |hop| (hop.from_party && hop.party == party && hop.step == step).then_some(0));
        assert!(moved(|_| (), &mut meter).1.is_err(), "round {} of machine {party}", step + 1);
    }
}

#[test]
fn replies_of_false_length_end_each_session_without_a_panic() {
    let cut = |phase, step| {
        let mut meter = Meter::new(8);
        meter.tamper(move |hop, mut message| {
            if hop.phase == phase && !hop.from_party && hop.step == step {
                message.push(0);
            }
            Some(message)
        });
        meter
    };
    for step in 0..10 {
        assert!(moved(|_| (), &mut cut(Phase::Reshare, step)).1.is_err(), "resharing, reply {step}");
    }
    for step in 23..33 {
        let mut world = World::unsealed(3, Seeds::Fixed("tests"));
        let committee = world.committee(2, 1, 0, 3);
        assert!(
            world.keygen(&mut cut(Phase::Keygen, step), &committee, 0).is_err(),
            "key generation, reply {step}"
        );
    }
    for step in 0..4 {
        let (mut world, _, task, mut ready) = ready();
        let number = ready.batch().left()[0];
        let failed =
            world.sign_short(&mut cut(Phase::Online, step), &mut ready, 0, &task, &[number], b"\0\0m");
        assert_eq!(failed.err().unwrap().silent, [2, 3], "short phase, reply {step}");
    }
}

#[test]
fn committees_tasks_and_shares_have_their_forms() {
    let (world, shared) = keyed(2, 1, 3);
    let bytes = shared.committee.bytes().to_vec();
    let with = |at: usize, value| [&bytes[..at], &[value], &bytes[at + 1..]].concat();
    assert!(committee::read(&bytes).is_some() && Committee::read(&bytes).is_none());
    for bad in
        [with(3, 0), with(3, 2), with(2, 97), with(0, 4), with(1, 2), bytes[1..].to_vec(), vec![2, 3, 72]]
    {
        assert!(committee::read(&bad).is_none());
    }
    let keys: Vec<_> = (1..=3).map(|i| shared.committee.key(i).to_vec()).collect();
    assert!(committee::new(3, 2, &keys, &[0; 96]).is_none(), "f = 2 needs five parties");
    assert!(committee::new(3, 1, &keys, &[0; 96]).is_some());
    let five: Vec<_> = (0..5).map(|i| vec![i; 1_568]).collect();
    assert!(
        committee::new(2, 2, &five, &[0; 96]).is_none() && committee::new(3, 2, &five, &[0; 96]).is_some()
    );
    let wider = Shared { committee: committee::new(2, 1, &five, &[0; 96]).unwrap(), ..shared.clone() };
    assert!(
        batch(&wider, &[1, 2, 3], &[1, 4], 4, 0, 0).is_none()
            && batch(&wider, &[1, 2, 4], &[1, 4], 4, 0, 0).is_some()
    );
    let task = batch(&shared, &[1, 2, 3], &[1, 3], 4, 0, 0).unwrap().write();
    assert!(read_batch(&task, &shared).is_some() && Task::read_batch(&task, &shared).is_none());
    for (set, signers) in [
        (&[1, 2][..], &[1, 2][..]),
        (&[1, 2, 3], &[1]),
        (&[1, 2, 3], &[1, 2, 3]),
        (&[1, 2, 3], &[3, 1]),
        (&[1, 2, 3], &[2, 2]),
        (&[1, 2, 3], &[1, 4]),
    ] {
        assert!(batch(&shared, set, signers, 4, 0, 0).is_none());
    }
    for at in 0..task.len() {
        let mut altered = task.clone();
        altered[at] ^= 64;
        assert!(read_batch(&altered, &shared).is_none() && read_batch(&task[..at], &shared).is_none());
    }
    let stored = world.nodes[1].share.as_ref().unwrap().write();
    assert_eq!(*read_share(&stored).unwrap().write(), *stored);
    assert!(Share::read(&stored).is_none() && read_share(&stored[1..]).is_none());
}

#[test]
fn the_fallback_counts_in_all_and_for_each_message() {
    let mut rule = Fallback::new(3);
    assert_eq!([rule.next(&[b'a'; 64], 2, true), rule.next(&[b'b'; 64], 5, true)], [(2, SHORT), (1, SHORT)]);
    assert_eq!([rule.next(&[b'c'; 64], 5, true), rule.next(&[b'c'; 64], 5, false)], [(5, LONG), (5, SHORT)]);
    rule.signed(&[b'b'; 64]);
    assert_eq!([rule.next(&[b'b'; 64], 1, true), rule.next(&[b'a'; 64], 4, true)], [(1, SHORT), (1, SHORT)]);
    assert_eq!([rule.next(&[b'c'; 64], 1, true), rule.next(&[b'a'; 64], 1, true)], [(1, LONG), (1, LONG)]);
    // A signature also clears the count of its own message.
    let mut rule = Fallback::new(3);
    assert_eq!(rule.next(&[b'a'; 64], 3, true), (3, SHORT));
    rule.signed(&[b'a'; 64]);
    assert_eq!(rule.next(&[b'a'; 64], 3, true), (3, SHORT));
}

#[test]
fn signers_are_picked_outside_the_queue_of_silent_parties_first() {
    let mut choice = Selector::with(5, 5, 2, 4);
    assert_eq!(pick_signers(&choice, &[1, 2, 3, 4, 5], 3), [1, 2, 3]);
    for silent in [vec![2], vec![1, 4]] {
        choice.note(&Findings { silent, ..Findings::default() });
    }
    assert_eq!(pick_signers(&choice, &[1, 2, 3, 4, 5], 3), [2, 3, 5]);
}

#[test]
fn a_phase_refuses_another_batch() {
    let (mut world, shared, task, mut ready) = ready();
    let (n, message) = (ready.batch().left()[0], framed(b"", b"m"));
    let (mut desk, request) = FourRounds::start(&mut ready, &task.group.old, &[n], &message).unwrap();
    let mut first = [1, 2].map(|i| world.nodes[i].ready.take().unwrap());
    let [(mut a, x), (mut b, y)] = first.each_mut().map(|own| own.sign_short(&request, &message).unwrap());
    let other = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
    let messages = [None, Some(x), Some(y)];
    assert!(matches!(desk.round(&other, &messages), Err(Failure::Abort(Abort::OutOfTurn))));
    let Ok(Turn::Reply(reply)) = desk.round(&ready, &messages) else { panic!("the own batch serves") };
    assert!(matches!(desk.round(&ready, &[None, None, None]), Err(Failure::Found(_))));
    assert!(matches!(desk.round(&ready, &messages), Err(Failure::Abort(Abort::OutOfTurn))));
    assert_eq!(a.round(world.nodes[1].ready.as_mut().unwrap(), &reply.to(1)).err(), Some(Abort::Task));
    assert_eq!(a.round(&mut first[1], &reply.to(1)).err(), Some(Abort::Task));
    assert!(a.round(&mut first[0], &reply.to(1)).is_ok() && b.round(&mut first[1], &reply.to(2)).is_ok());
}

#[test]
fn a_party_may_sit_in_both_committees_of_a_resharing() {
    // Machine 3 plays the new role of machine 0, under the same ML-KEM key.
    let (mut world, shared) = keyed(2, 1, 3);
    world.nodes[3].kem = world.nodes[0].kem.clone();
    let next = world.committee(2, 1, 3, 3);
    let moved = world.reshare(&mut Meter::new(8), &shared, 0, &[1, 2], &next, 3).ok().unwrap();
    assert!(world.serve(&mut Meter::new(8), &moved, 3, &mut selector(&next, 8), false, 99, 1).unwrap().0 > 0);
}

#[test]
fn the_sums_of_a_resharing_enter_the_transcript() {
    // One new party gets another sum of shares, or another sum of triples, and then refuses the tags of the others.
    for byte in [4, 4 + Vector::values(HELD[0]).len() + Vector::values_q(HELD[1]).len()] {
        let mut meter =
            flipping(8, move |hop| (!hop.from_party && hop.party == 3 && hop.step == 4).then_some(byte));
        let (world, moved) = moved(|_| (), &mut meter);
        assert!(moved.is_err() && world.nodes[3].aborted == Some(Abort::FalseTag));
    }
}

#[test]
fn pads_hide_each_term_and_follow_the_transcript() {
    // The first messages of two phases, less the shares under them.
    let (mut world, _, _, ready) = ready();
    let (left, message, own) =
        (ready.batch().left(), framed(b"", b"m"), world.nodes[1].ready.as_mut().unwrap());
    let weight: Fq = own.batch().ch.group.weight(&[1, 2], 1);
    let pads = [left[0], left[1]].map(|n| {
        let share = image(&own.batch().key, &own.batch().attempts[n as usize].as_ref().unwrap().mask);
        let sent = own.sign_short(&ready.batch().request(&[n], &message, &[SHORT]), &message).unwrap().1;
        read_values::<Fq>(&sent).iter().zip(share.iter()).map(|(&x, &y)| x - weight * y).collect::<Vec<_>>()
    });
    assert!(pads[0][..8] != pads[1][..8] && pads[0][..8] != [Fq::ZERO; 8]);
    // Party 2 alone gets another sum at party 3's verdict, which it does not read.
    let (mut world, shared, task, mut ready) = self::ready();
    let other = 4 + Vector::values(4).len() + 3;
    let mut meter =
        flipping(3, move |hop| (!hop.from_party && hop.party == 1 && hop.step == 3).then_some(other));
    let (signed, passed) = spend(&mut world, &shared, &task, &mut ready, &mut meter);
    assert!(signed == 0 && passed.iter().all(|&p| p));
    // A helper outside the 2f + 1 least holders has weight 0, so its term is its pad alone.
    let (mut world, shared) = keyed(2, 1, 4);
    let (task, term, mut meter) = (
        batch(&shared, &[1, 2, 3, 4], &[1, 2], 4, 0, 0).unwrap(),
        Rc::new(RefCell::new(vec![])),
        Meter::new(4),
    );
    let tap = term.clone();
    meter.tamper(move |hop, message| {
        if hop.from_party && hop.step == 19 && hop.party == 3 {
            tap.replace(message.clone());
        }
        Some(message)
    });
    assert!(world.prepare(&mut meter, &shared, 0, &task).is_ok());
    let term = term.borrow();
    assert!(term[..16] != [0; 16] && term[term.len() - 16..] != [0; 16]);
}

#[test]
fn a_signer_answers_its_last_round_once() {
    let (mut world, _, task, mut ready) = ready();
    let left = ready.batch().left();
    world.sign_short(&mut Meter::new(3), &mut ready, 0, &task, &left[..2], b"\0\0m").ok().unwrap();
    let (mut phase, mut own) = (world.nodes[1].short.take().unwrap(), world.nodes[1].ready.take().unwrap());
    for length in [Vector::values(1_280).len(), Vector::values(2_560).len()] {
        assert_eq!(phase.round(&mut own, &vec![0; length]).err(), Some(Abort::OutOfTurn));
    }
}

#[test]
fn a_complaint_after_the_commit_point_may_name_a_helper() {
    let complaining = |phase, step| {
        let mut meter = Meter::new(3);
        meter.tamper(move |hop, message| {
            Some(if hop.phase == phase && hop.from_party && hop.step == step && hop.party == 1 {
                vec![1]
            } else {
                message
            })
        });
        meter
    };
    let (mut world, shared, task, mut ready) = ready();
    let left = ready.batch().left();
    let found =
        world.sign_short(&mut complaining(Phase::Online, 1), &mut ready, 0, &task, &left[..2], b"\0\0m");
    assert_eq!(found.err().unwrap().disputes, [(2, 1)]);
    assert_eq!(
        world.prepare(&mut complaining(Phase::Offline, 19), &shared, 0, &task).err().unwrap().disputes,
        [(2, 1)]
    );
}

#[test]
fn a_mask_off_its_polynomial_ends_a_resharing_at_the_test_of_degrees() {
    // Value 4,000 of the deal masks a tag, which no list before round 7 reads but the random sum of round 6.
    let (last, mut meter) = (Rc::new(RefCell::new(0)), Meter::new(8));
    let tap = last.clone();
    meter.tamper(move |hop, mut message| {
        if hop.from_party && hop.step == 1 && hop.party == 0 {
            message[Vector::values(4_000).len()] ^= 1;
        }
        tap.replace(hop.step);
        Some(message)
    });
    assert!(matches!(moved(|_| (), &mut meter).1, Err(Failure::Abort(Abort::Inconsistent))));
    assert_eq!(*last.borrow(), 5);
}

#[test]
fn sessions_refuse_another_place_and_an_early_confirmation() {
    let (world, shared) = keyed(2, 1, 3);
    let (next, seeds, kem) = (world.committee(2, 1, 3, 3), [[1; 64], [2; 64]], |i: usize| {
        world.nodes[i].kem[..].try_into().unwrap()
    });
    let (mut desk, task) = Keying::reshare(&shared, &[1, 2], &next).unwrap();
    let share = |i: usize| world.nodes[i].share.as_ref().unwrap();
    assert_eq!(Reshare::give(share(0), &next, kem(1), &task, &seeds).err(), Some(Abort::Task));
    let old = (0..2).map(|i| Reshare::give(share(i), &next, kem(i), &task, &seeds).unwrap());
    let (mut parties, first): (Vec<_>, Vec<_>) =
        old.chain((3..6).map(|i| Reshare::take(&shared, &next, kem(i), &task, &seeds).unwrap())).unzip();
    let Ok(Turn::Reply(reply)) = desk.round(&first.into_iter().map(Some).collect::<Vec<_>>()) else {
        panic!()
    };
    assert_eq!(parties.remove(4).confirm(&reply.to(4)), Err(Abort::OutOfTurn));
    let (mut desk, task) = Keying::keygen(&next).unwrap();
    let (mut parties, first): (Vec<_>, Vec<_>) =
        (3..6).map(|i| KeyGen::start(&next, kem(i), &task, &seeds).unwrap()).unzip();
    let Ok(Turn::Reply(reply)) = desk.round(&first.into_iter().map(Some).collect::<Vec<_>>()) else {
        panic!()
    };
    assert_eq!(parties.remove(0).confirm(&reply.to(0)), Err(Abort::OutOfTurn));
}

#[test]
fn both_kinds_of_phase_hash_their_kind() {
    let message = framed(b"", b"m");
    let [(mut a, ready), (mut b, _), (mut c, _)] = [0; 3].map(|_| {
        let (mut world, _, _, ready) = ready();
        (world.nodes[1].ready.take().unwrap(), ready)
    });
    let n = ready.batch().left()[0];
    let [short, long] = [SHORT, LONG].map(|kind| ready.batch().request(&[n], &message, &[kind]));
    let view = |kind: &[u8]| ready.batch().ch.branch(&[1, n], &message, kind).view;
    assert!(view(&[SHORT]) != view(&[LONG]) && view(&[LONG]) != view(&[]));
    assert_eq!(a.sign_short(&short, &message).unwrap().0.state().0, view(&[SHORT]));
    let spent = c.batch_mut().spend(&long, &message, &[LONG]).unwrap();
    assert_eq!(spent.ch.view, view(&[LONG]));
    assert_eq!(b.sign_long(&long, &message).unwrap().1, Signing::start(spent).1);
}

#[test]
fn pads_under_pair_keys_read_the_session() {
    let (world, ..) = ready();
    let mut ch = world.nodes[1].ready.as_ref().unwrap().batch().ch.branch(&[], &[], &[]);
    let (mut first, mut second) = ([Fp::ZERO; 4], [Fp::ZERO; 4]);
    ch.pad("", 0, &[0, 1, 2], &mut first);
    ch.session[0] ^= 1;
    ch.pad("", 0, &[0, 1, 2], &mut second);
    assert_ne!(first, second);
}

#[test]
fn each_holder_of_a_packed_batch_tests_tags() {
    // The last byte of the reply to the commit point is a tag of the last party of S.
    let (mut world, shared) = keyed(4, 3, 10);
    let task = batch(&shared, &Vec::from_iter(1..=10), &[2, 5, 9, 10], 4, 2, 7).unwrap();
    for (party, accused) in [(1, 10), (5, 10), (10, 9)] {
        let mut meter = Meter::new(10);
        meter.tamper(move |hop, mut message| {
            if !hop.from_party && hop.step == 18 && hop.party == party - 1 {
                *message.last_mut().unwrap() ^= 1;
            }
            Some(message)
        });
        assert_eq!(
            world.prepare(&mut meter, &shared, 0, &task).err().unwrap().disputes,
            [(party as u8, accused)]
        );
    }
}

#[test]
fn a_list_of_attempts_must_rise_in_both_kinds_of_phase() {
    let (mut world, _, _, ready) = ready();
    let (left, message, own) =
        (ready.batch().left(), framed(b"", b"m"), world.nodes[1].ready.as_mut().unwrap());
    let request =
        |numbers: [usize; 2], kind| ready.batch().request(&numbers.map(|i| left[i]), &message, &[kind]);
    for numbers in [[0, 0], [1, 0]] {
        assert_eq!(own.sign_short(&request(numbers, SHORT), &message).err(), Some(Abort::Task));
        assert_eq!(own.sign_long(&request(numbers, LONG), &message).err(), Some(Abort::Task));
    }
    assert!(own.sign_short(&request([0, 1], SHORT), &message).is_ok());
    assert!(own.sign_long(&request([2, 3], LONG), &message).is_ok());
}

#[test]
fn four_rounds_and_six_give_one_result_on_copies_of_a_batch() {
    let ((mut a, _, task, mut x), (mut b, _, _, mut y), meter) = (ready(), ready(), &mut Meter::new(3));
    for number in x.batch().left() {
        let four = a.sign_short(meter, &mut x, 0, &task, &[number], b"\0\0m").ok().unwrap();
        assert_eq!(four, b.sign_long(meter, &mut y, 0, &task, &[number], b"\0\0m").ok().unwrap());
    }
}

#[test]
fn the_tag_test_reads_each_coefficient() {
    // A new party shifts one coefficient of the second triple, mod P or mod q. The last list then opens 1 at this place
    // and 0 at all others.
    let (mut world, shared) = keyed(2, 1, 3);
    let (next, size) = (world.committee(3, 2, 3, 5), Vector::values(2 * D).len());
    for place in 0..D + DQ {
        let mut meter = Meter::new(8);
        meter.tamper(move |hop, message| {
            if !(hop.from_party && hop.party == 3 && hop.step == 3) {
                return Some(message);
            }
            let (mut p, mut q) = (read_values::<Fp>(&message[..size]), read_values::<Fq>(&message[size..]));
            if place < D {
                p[D + place] = p[D + place] + Fp::ONE;
            } else {
                q[DQ + place - D] = q[DQ + place - D] + Fq::ONE;
            }
            Some([&write_values(&p)[..], &write_values(&q)[..]].concat())
        });
        let moved = world.reshare(&mut meter, &shared, 0, &[1, 2], &next, 3);
        assert!(matches!(moved, Err(Failure::Abort(Abort::FalseRelation))), "place {place}");
    }
    assert!(world.reshare(&mut Meter::new(8), &shared, 0, &[1, 2], &next, 3).is_ok());
}

#[test]
fn a_new_party_of_weight_zero_sends_its_pad() {
    let (mut world, shared) = keyed(2, 1, 3);
    let (next, term, mut meter) = (world.committee(2, 1, 3, 4), Rc::new(RefCell::new(vec![])), Meter::new(8));
    let tap = term.clone();
    meter.tamper(move |hop, message| {
        if hop.from_party && hop.step == 3 && hop.party == 6 {
            tap.replace(message.clone());
        }
        Some(message)
    });
    assert!(world.reshare(&mut meter, &shared, 0, &[1, 2], &next, 3).is_ok());
    let term = term.borrow();
    assert!(term[..16] != [0; 16] && term[term.len() - 16..] != [0; 16]);
}

#[test]
fn parties_erase_what_they_no_longer_need() {
    let (mut world, shared, task, mut ready) = ready();
    let held = |world: &World, i: usize| world.nodes[i].ready.as_ref().unwrap().macs_held();
    let left = ready.batch().left();
    assert_eq!([held(&world, 0), held(&world, 1)], [[0, 0], [4 + 1_536 + 512, left.len()]]);
    world.sign_short(&mut Meter::new(3), &mut ready, 0, &task, &left[..2], b"\0\0m").ok().unwrap();
    world.sign_long(&mut Meter::new(3), &mut ready, 0, &task, &left[2..3], b"\0\0m").ok().unwrap();
    let phase = world.nodes[1].short.as_ref().unwrap();
    assert_eq!([phase.live(), phase.state().1, held(&world, 1)[1]], [0, 0, left.len() - 3]);
    // Sessions that stop before their last reply, so that the parties stay in place.
    let stop = |step| {
        let mut meter = Meter::new(8);
        meter.tamper(move |hop, message| (hop.from_party || hop.step != step).then_some(message));
        meter
    };
    let next = world.committee(2, 1, 3, 3);
    assert!(world.reshare(&mut stop(5), &shared, 0, &[1, 2], &next, 3).is_err());
    let left = |world: &World| [0, 3].map(|i| world.nodes[i].reshare.as_ref().unwrap().left());
    assert!(matches!(left(&world), [[0, 0], [dealt, 0]] if dealt > 0), "the second list reads the deal");
    world.sealed = true;
    assert!(world.reshare(&mut stop(6), &shared, 0, &[1, 2], &next, 3).is_err());
    assert_eq!(left(&world), [[0, 0]; 2]);
    assert!(world.keygen_once(&mut stop(29), &next, 3).is_err());
    assert_eq!(world.nodes[3].keygen.as_ref().unwrap().left(), 0);
}

#[test]
fn a_failed_test_drops_the_batch_and_a_failed_verdict_keeps_it() {
    let (mut world, _, task, mut ready) = ready();
    let (left, message) = (ready.batch().left(), framed(b"", b"m"));
    let mut meter = flipping(3, |hop| (hop.from_party && hop.party == 2 && hop.step == 0).then_some(0));
    world.sign_short(&mut meter, &mut ready, 0, &task, &left[..1], &message).ok().unwrap();
    assert_eq!(world.nodes[1].passed, Some(false));
    let [mut a, mut b] = [1, 2].map(|i| world.nodes[i].ready.take().unwrap());
    let request = |n: usize, kind| ready.batch().request(&[left[n]], &message, &[kind]);
    let (mut short, mut other) = (
        a.sign_short(&request(1, SHORT), &message).unwrap().0,
        a.sign_long(&request(2, LONG), &message).unwrap().0,
    );
    assert_eq!(short.round(&mut a, &[0]).err(), Some(Abort::Malformed));
    // The other phase goes at its next call.
    assert_eq!(other.held(), 1);
    assert_eq!((other.round(&mut a, &[0; 68]).err(), other.held()), (Some(Abort::Task), 0));
    let (mut long, mut other) = (
        b.sign_long(&request(1, LONG), &message).unwrap().0,
        b.sign_short(&request(2, SHORT), &message).unwrap().0,
    );
    // The phase in which the test fails goes with the batch, and a call out of place changes nothing.
    assert_eq!((long.round(&mut a, &[0; 68]).err(), long.held()), (Some(Abort::Task), 1));
    assert_eq!((long.round(&mut b, &[0; 68]).err(), long.held()), (Some(Abort::Complaint(1)), 0));
    assert!(other.held().iter().all(|&count| count > 0));
    assert_eq!((other.round(&mut b, &[0]).err(), other.held()), (Some(Abort::Task), [0; 3]));
    for own in [&mut a, &mut b] {
        assert!(
            own.sign_short(&request(3, SHORT), &message).is_err()
                && own.sign_long(&request(3, LONG), &message).is_err()
        );
        assert!(
            own.macs_held() == [0, 0] && own.batch().s1.is_empty() && own.batch().ch.pair_keys.is_empty()
        );
    }
}

#[test]
fn a_failed_test_erases_the_four_rounds_in_which_it_failed() {
    for failing in 0..3 {
        let (mut world, shared, task, mut desk) = ready();
        let (left, message) = (desk.batch().left(), framed(b"", b"m"));
        let mut own = [1, 2].map(|i| world.nodes[i].ready.take().unwrap());
        let later = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
        let mut next = world.nodes[2].ready.take().unwrap();
        let asked = later.batch().request(&later.batch().left()[..1], &message, &[SHORT]);
        assert!(next.sign_short(&asked, &message).unwrap().0.round(&mut next, &[0]).is_err());
        let (mut led, request) = FourRounds::start(&mut desk, &task.group.old, &left[..8], &message).unwrap();
        let [(mut a, x), (mut b, y)] = [0, 1].map(|k| own[k].sign_short(&request, &message).unwrap());
        let mut messages = [None, Some(x), Some(y)];
        for _ in 0..failing {
            let Ok(Turn::Reply(reply)) = led.round(&desk, &messages) else { panic!() };
            for (k, phase) in [&mut a, &mut b].into_iter().enumerate() {
                let Ok(Step::Send(next)) = phase.round(&mut own[k], &reply.to(k + 1)) else { panic!() };
                messages[k + 1] = Some(next);
            }
        }
        let held = [a.held(), b.held()];
        assert!(held.iter().flatten().all(|&count| count > 0));
        // A call on the batch of another party or session changes nothing, whether that batch lives or not.
        assert_eq!((b.round(&mut next, &[0]).err(), b.held()), (Some(Abort::Task), held[1]));
        assert_eq!((b.round(&mut own[0], &[0]).err(), b.held()), (Some(Abort::Task), held[1]));
        assert_eq!((a.round(&mut own[0], &[0]).err(), a.held()), (Some(Abort::Malformed), [0; 3]));
        assert_eq!((b.round(&mut own[0], &[0]).err(), b.held()), (Some(Abort::Task), held[1]));
        assert_eq!(a.round(&mut own[0], &[0]).err(), Some(Abort::Task));
    }
}

#[test]
fn a_false_form_erases_six_rounds_before_each_round() {
    for failing in 0..5 {
        let (mut world, _, task, mut desk) = ready();
        let (left, message) = (desk.batch().left(), framed(b"", b"m"));
        let mut own = [0, 1, 2].map(|i| world.nodes[i].ready.take().unwrap());
        let (mut led, request) = long(&mut desk, &task.group.old, &left, &message).unwrap();
        let start = |i: usize| {
            let call = if i == 0 { Ready::help_long } else { Ready::sign_long };
            call(&mut own[i], &request, &message).map(|(phase, first)| (phase, Some(first))).unwrap()
        };
        let (mut phases, mut messages): (Vec<_>, Vec<_>) = (0..3).map(start).unzip();
        for _ in 0..failing {
            let Ok(Turn::Reply(reply)) = led.round(desk.batch(), &messages) else { panic!() };
            for i in 0..3 {
                let Ok(Step::Send(next)) = phases[i].round(&mut own[i], &reply.to(i)) else { panic!() };
                messages[i] = Some(next);
            }
        }
        for i in 0..3 {
            // A call on the live batch of another party changes nothing.
            let held = phases[i].held();
            if i < 2 {
                assert_eq!(phases[i].round(&mut own[i + 1], &[0]).err(), Some(Abort::Task));
            }
            assert!(held > 0 && phases[i].held() == held);
            assert_eq!(
                (phases[i].round(&mut own[i], &[0]).err(), phases[i].held()),
                (Some(Abort::Malformed), 0)
            );
        }
    }
}

/// One batch at 2 of 3 on the calls with the layer off, where the function may change the messages of each round.
fn prepared(
    world: &mut World,
    on: &Shared,
    task: &Task,
    change: impl Fn(usize, &mut [Option<Vec<u8>>]),
) -> Result<Ready, Findings> {
    let (mut desk, bytes) = Batching::start(on, task, [[1; 64], [2; 64]]).unwrap();
    let start = |i: usize| Prepare::start(world.nodes[i].share.as_ref().unwrap(), &bytes, &[i as u8; 64]);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        (0..3).map(|i| start(i).map(|(party, first)| (party, Some(first))).unwrap()).unzip();
    assert_eq!(desk.group().old, task.group.old);
    for round in 1.. {
        change(round, &mut messages);
        let (reply, last) = match desk.round(&messages) {
            Ok(Turn::Reply(reply)) => (reply, None),
            Ok(Turn::Done(batch, reply)) => (reply, Some(batch)),
            Err(Failure::Found(found)) => return Err(found),
            Err(_) => return Err(desk.identify(&Vec::from_iter(parties.into_iter().map(Prepare::disclose)))),
        };
        for i in 0..3 {
            messages[i] = Some(match parties[i].round(&reply.to(i)).unwrap() {
                Step::Send(message) => message,
                Step::Done(ready, term) => {
                    world.nodes[i].ready = ready;
                    term
                }
            });
        }
        if let Some(batch) = last {
            change(0, &mut messages);
            let found = |failure| if let Failure::Found(found) = failure { found } else { panic!() };
            return batch.collect(&messages).map_err(found);
        }
    }
    unreachable!()
}

#[test]
fn a_batch_with_the_layer_off_collects_on_its_own_task() {
    let (mut world, shared) = keyed(2, 1, 3);
    for (signers, helper) in [([2, 3], 0), ([1, 2], 2)] {
        let task = batch(&shared, &[1, 2, 3], &signers, 12, 0, 0).unwrap();
        let mut ready = prepared(&mut world, &shared, &task, |_, _| ()).ok().unwrap();
        assert!(spend(&mut world, &shared, &task, &mut ready, &mut Meter::new(3)).0 > 0);
        // The helper alone owes a term.
        let none = |round, messages: &mut [Option<Vec<u8>>]| {
            if round == 0 {
                messages.fill(None);
            }
        };
        let found = prepared(&mut world, &shared, &task, none).err().unwrap();
        assert!(found.silent == [helper as u8 + 1] && found.cheaters.is_empty());
    }
    // A false product ends in disclosures, which name its sender.
    let task = batch(&shared, &[1, 2, 3], &[2, 3], 4, 0, 0).unwrap();
    let turn = |round, messages: &mut [Option<Vec<u8>>]| {
        if round == 6 {
            messages[1].as_mut().unwrap()[0] ^= 1;
        }
    };
    assert_eq!(prepared(&mut world, &shared, &task, turn).err().unwrap().cheaters, [2]);
}

#[test]
fn shares_and_committees_of_another_protocol_are_refused() {
    let (mut world, shared) = keyed(2, 1, 3);
    let (ours, seeds) = (world.committee(2, 1, 3, 3), [[1; 64], [2; 64]]);
    let keys: Vec<_> = (1..=3).map(|i| ours.key(i).to_vec()).collect();
    let theirs = Committee::new(3, &keys, &[3; 96]).unwrap();
    let kem = |i: usize| -> [u8; 64] { world.nodes[i].kem[..].try_into().unwrap() };
    let [old, new] = [kem(0), kem(3)];
    let olds = Vec::from_iter((1..=3).map(|i| shared.committee.key(i).to_vec()));
    let from = Shared { committee: Committee::new(3, &olds, &[3; 96]).unwrap(), ..shared.clone() };
    assert!(Keying::keygen(&theirs).is_none() && Keying::reshare(&shared, &[1, 2], &theirs).is_none());
    assert!(
        Keying::reshare(&from, &[1, 2, 3], &ours).is_none()
            && batch(&from, &[1, 2, 3], &[1, 2, 3], 4, 0, 0).is_none()
    );
    let share = world.nodes[0].share.as_mut().unwrap();
    for (to, fits) in [(&ours, true), (&theirs, false)] {
        let task = Task::reshare(&shared, &[1, 2], to).unwrap().write();
        assert_eq!(KeyGen::start(to, &new, &Task::keygen(to).write(), &seeds).is_ok(), fits);
        assert_eq!(Reshare::give(share, to, &old, &task, &seeds).is_ok(), fits);
        assert_eq!(Reshare::take(&shared, to, &new, &task, &seeds).is_ok(), fits);
        let ([seed, hedge], task) =
            (&seeds, sealed_task(Task::reshare(&shared, &[1, 2], to).unwrap()).write());
        let keygen = sealed_task(Task::keygen(to)).write();
        assert_eq!(sealed::KeyGen::start(to, &new, &keygen, &Source::new(seed, hedge, 0)).is_ok(), fits);
        assert_eq!(sealed::Reshare::give(share, to, &old, &task, &Source::new(seed, hedge, 0)).is_ok(), fits);
        assert_eq!(
            sealed::Reshare::take(&shared, to, &new, &task, &Source::new(seed, hedge, 0)).is_ok(),
            fits
        );
        assert_eq!(sealed::Keying::keygen(to, true).is_some(), fits);
        assert_eq!(sealed::Keying::reshare(&shared, &[1, 2], to, true).is_some(), fits);
    }
    let task = Task::reshare(&from, &[1, 2, 3], &ours).unwrap().write();
    assert_eq!(Reshare::take(&from, &ours, &new, &task, &seeds).err(), Some(Abort::Task));
    let task = batch(&shared, &[1, 2, 3], &[1, 2], 4, 0, 0).unwrap().write();
    let (source, layered) =
        (Source::new(&seeds[0], &seeds[1], 0), |task: Option<Task>| sealed_task(task.unwrap()).write());
    let taken =
        sealed::Reshare::take(&from, &ours, &new, &layered(Task::reshare(&from, &[1, 2, 3], &ours)), &source);
    assert_eq!(taken.err(), Some(Abort::Task));
    let (moving, inner) =
        (|| Task::reshare(&shared, &[1, 2], &ours), || batch(&shared, &[1, 2, 3], &[1, 2], 4, 0, 0));
    let stored = share.write();
    let spoils: [fn(&mut Share); 4] = [
        |_| {},
        |share| share.mod_p.truncate(2_944),
        |share| share.mod_q.truncate(1_280),
        |share| share.pair_keys = Default::default(),
    ];
    for (n, spoil) in spoils.iter().enumerate() {
        let (share, due) = (&mut read_share(&stored).unwrap(), (n > 0).then_some(Abort::Task));
        spoil(share);
        let starts = [
            Prepare::start(share, &task, &seeds[0]).err(),
            sealed::Prepare::start(share, &layered(inner()), &source).err(),
            sealed::Prepare::unsealed(share, &task, &seeds[0]).err(),
            Reshare::give(share, &ours, &old, &moving().unwrap().write(), &seeds).err(),
            sealed::Reshare::give(share, &ours, &old, &layered(moving()), &source).err(),
        ];
        assert_eq!(starts, [due; 5]);
    }
    // The same share under a committee of the other protocol that lists the same keys.
    share.public.committee = from.committee;
    let task = Task::reshare(&share.public, &[1, 2, 3], &ours).unwrap().write();
    assert_eq!(Reshare::give(share, &ours, &old, &task, &seeds).err(), Some(Abort::Task));
}

#[test]
fn each_attempt_has_its_own_mask_and_keys_of_verdicts() {
    let keys = ready().0.nodes[1].ready.as_ref().unwrap().verdict_keys().concat();
    let elements: Vec<_> = keys.chunks(8).collect();
    assert!(elements.len() > 24 && (1..elements.len()).all(|i| !elements[..i].contains(&elements[i])));
}

#[test]
fn the_last_reply_serves_confirm_alone_and_missing_signers_are_silent() {
    // Sessions stop before their last reply, which the test keeps.
    let held = |step| {
        let (kept, mut meter) = (Rc::new(RefCell::new(vec![])), Meter::new(8));
        let tap = kept.clone();
        meter.tamper(move |hop, message| {
            let last = !hop.from_party && hop.step == step;
            tap.borrow_mut().extend(last.then(|| message.clone()));
            (!last).then_some(message)
        });
        (kept, meter)
    };
    let (mut world, shared, task, mut ready) = ready();
    let ((kept, mut meter), next) = (held(9), world.committee(2, 1, 3, 3));
    assert!(world.reshare(&mut meter, &shared, 0, &[1, 2], &next, 3).is_err());
    let [mut a, b] = [3, 4].map(|i| world.nodes[i].reshare.take().unwrap());
    assert!(
        a.round(&kept.borrow()[0]).is_err()
            && a.confirm(&kept.borrow()[0]).is_err()
            && b.confirm(&kept.borrow()[1]).is_ok()
    );
    let (mut fresh, (kept, mut meter)) = (World::unsealed(3, Seeds::Fixed("tests")), held(32));
    // The first run on these seeds refuses its key.
    fresh.count = 1;
    assert!(fresh.keygen_once(&mut meter, &shared.committee, 0).is_err());
    let [mut a, b] = [0, 1].map(|i| fresh.nodes[i].keygen.take().unwrap());
    assert!(
        a.round(&kept.borrow()[0]).is_err()
            && a.confirm(&kept.borrow()[0]).is_err()
            && b.confirm(&kept.borrow()[1]).is_ok()
    );
    let left = ready.batch().left();
    let mut desk = FourRounds::start(&mut ready, &task.group.old, &left[..1], b"\0\0m").unwrap().0;
    let Err(Failure::Found(found)) = desk.round(&ready, &[]) else { panic!() };
    assert_eq!(found.silent, [2, 3]);
}

/// The first values of the two signers' messages in a round, summed. Party 2 may differ from party 3 in its batch or
/// its picks. All get the replies of an honest phase. Pads that cancel leave the same sum under other pair keys.
fn summed(round: usize, label: u8, batch: fn(&mut Ready), phase: fn(usize, &mut Short)) -> Fp {
    let prepared = || {
        let (mut world, shared) = keyed(2, 1, 3);
        let task = self::batch(&shared, &[1, 2, 3], &[2, 3], 4, 0, 0).unwrap();
        let ready = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
        ([1, 2].map(|i| world.nodes[i].ready.take().unwrap()), task, ready)
    };
    let ((mut honest, task, mut ready), mut own, message) = (prepared(), prepared().0, framed(b"", b"m"));
    let left = ready.batch().left();
    let (mut desk, request) = FourRounds::start(&mut ready, &task.group.old, &left[..2], &message).unwrap();
    batch(&mut own[0]);
    own.iter_mut().for_each(|x| x.batch_mut().ch.pair_keys.iter_mut().for_each(|k| *k ^= label));
    let start = |all: &mut [Ready; 2]| all.each_mut().map(|x| x.sign_short(&request, &message).unwrap());
    let ([(mut a, x), (mut b, y)], mut phases) = (start(&mut honest), start(&mut own));
    let (mut messages, bytes) = ([None, Some(x), Some(y)], |step| match step {
        Ok(Step::Send(message) | Step::Done(_, message)) => message,
        Err(abort) => panic!("{abort:?}"),
    });
    phases.iter_mut().enumerate().for_each(|(i, party)| phase(i, &mut party.0));
    for _ in 1..round {
        let Ok(Turn::Reply(reply)) = desk.round(&ready, &messages) else { panic!() };
        let [first, second] = &mut honest;
        messages =
            [None, Some(bytes(a.round(first, &reply.to(1)))), Some(bytes(b.round(second, &reply.to(2))))];
        phases.iter_mut().zip(&mut own).for_each(|(p, x)| p.1 = bytes(p.0.round(x, &reply.to(1))));
    }
    read_values::<Fp>(&phases[0].1[..11])[0] + read_values::<Fp>(&phases[1].1[..11])[0]
}

#[test]
fn pads_do_not_cancel_between_builds_that_differ() {
    let cancel = |round, batch, phase| summed(round, 0, batch, phase) == summed(round, 1, batch, phase);
    let same: fn(&mut Ready) = |_| ();
    let all: fn(usize, &mut Short) = |_, _| ();
    let difference: fn(&mut Ready) = |x| x.batch_mut().difference[9] = Fp::ONE;
    let cells: fn(&mut Ready) = |x| x.batch_mut().params.window = [0, 0];
    let challenge: fn(&mut Ready) = |x| {
        x.batch_mut()
            .attempts
            .iter_mut()
            .flatten()
            .for_each(|a| a.image[0] = a.image[0] + Fq::from_i64(Q as i64 / 2))
    };
    assert!(cancel(2, same, all) && cancel(3, same, all) && cancel(2, cells, all));
    assert_eq!([cancel(2, same, |i, phase| phase.lose(i)), cancel(2, challenge, all)], [false; 2]);
    assert_eq!([cancel(2, difference, all), cancel(3, difference, all)], [false; 2]);
    assert!(!cancel(3, cells, all));
    let mut own = ready().0.nodes[1].ready.take().unwrap();
    let context = own.deposit_context();
    difference(&mut own);
    assert!(own.deposit_context() != context);
}

/// The request for a phase of this kind on the key file of a sharing.
fn asks(ready: &Ready, numbers: &[u8], on: &Shared, old: &[u8], kind: u8) -> Vec<u8> {
    ready.batch().request(numbers, &key_file::message(&key_file::report(on, old)), &[kind])
}

type Started<T> = Result<(T, Vec<u8>), Abort>;

/// A start on the request that fits the batch, the share and the old name, so that only other tests can refuse.
fn file_four(ready: &mut Ready, numbers: &[u8], share: &Share, old: &[u8]) -> Started<Short> {
    ready.sign_own_file(&asks(ready, numbers, &share.public, old, SHORT), share, old)
}

/// The same in six rounds at a signer.
fn file_six(ready: &mut Ready, numbers: &[u8], share: &Share, old: &[u8]) -> Started<Long> {
    ready.sign_own_file_long(&asks(ready, numbers, &share.public, old, LONG), share, old)
}

/// The same at a helper.
fn file_help(ready: &mut Ready, numbers: &[u8], share: &Share, old: &[u8]) -> Started<Long> {
    ready.help_own_file_long(&asks(ready, numbers, &share.public, old, LONG), share, old)
}

#[test]
fn a_key_file_in_four_rounds_is_one_of_the_batch_key() {
    let (mut world, shared, _, mut desk) = ready();
    let other =
        Shared { key: PublicKey::new(Matrix::expand(&[0; 32]), shared.key.t().to_vec()), ..shared.clone() };
    // The coordinator takes the batch's key alone, and a helper has no part in four rounds.
    let (left, helper) = (desk.batch().left(), &mut world.nodes[0]);
    assert_eq!(desk.sign_key_file(&left, &other, &[]).err(), Some(Abort::Task));
    let own = file_four(helper.ready.as_mut().unwrap(), &left, helper.share.as_ref().unwrap(), &[]);
    assert_eq!(own.err(), Some(Abort::Task));
    let mut says =
        |i: usize, on: &Shared| world.nodes[i].ready.as_mut().unwrap().sign_key_file(&[0], on, &[]).err();
    // A party names no sharing by itself, since another sharing may have the same key.
    assert_eq!([says(1, &other), says(0, &shared), says(1, &shared)], [Some(Abort::Task); 3]);
}

#[test]
fn a_signer_signs_the_key_file_of_the_sharing_of_its_batch_alone() {
    let (mut world, shared, task, mut desk) = ready();
    let next = world.committee(2, 1, 3, 3);
    world.reshare(&mut Meter::new(8), &shared, 0, &[1, 2], &next, 3).ok().unwrap();
    let (olds, news) = world.nodes.split_at_mut(3);
    let share = |node: &run::Node| read_share(&node.share.as_ref().unwrap().write()).unwrap();
    let (own, left) = ([share(&olds[1]), share(&olds[2])], desk.batch().left());
    let [_, a, b] = olds else { panic!() };
    let mut batches = [a.ready.take().unwrap(), b.ready.take().unwrap()];
    // A share of the same key on another committee, and the share of another party.
    for foreign in [share(&news[1]), share(b)] {
        assert_eq!(file_four(&mut batches[0], &left, &foreign, &[]).err(), Some(Abort::Task));
    }
    // The coordinator starts on its own batch and the set of its task alone.
    let refused = Some(Abort::Task);
    assert_eq!(FourRounds::key_file(&mut batches[0], &task.group.old, &left, &shared, &[]).err(), refused);
    for set in [&[1, 2][..], &[1, 2, 3, 4], &[]] {
        assert_eq!(FourRounds::key_file(&mut desk, set, &left, &shared, &[]).err(), refused);
    }
    // Its rounds read a complaint on that set.
    let mut coordinator =
        FourRounds::key_file(&mut desk, &task.group.old, &left[..1], &shared, &[]).unwrap().0;
    let Err(Failure::Found(found)) = coordinator.round(&desk, &[None, Some(vec![1]), None]) else { panic!() };
    assert!(found.disputes == [(2, 1)] && found.cheaters.is_empty());
    let (mut coordinator, request) =
        FourRounds::key_file(&mut desk, &task.group.old, &left[1..], &shared, &[]).unwrap();
    let (mut phases, mut messages) = (Vec::new(), vec![None; 3]);
    for k in 0..2 {
        let (phase, first) = batches[k].sign_own_file(&request, &own[k], &[]).unwrap();
        phases.push(phase);
        messages[k + 1] = Some(first);
    }
    let signatures = loop {
        match coordinator.round(&desk, &messages).ok().unwrap() {
            Turn::Done(signatures, _) => break signatures,
            Turn::Reply(reply) => (0..2).for_each(|k| {
                let (Step::Send(message) | Step::Done(_, message)) =
                    phases[k].round(&mut batches[k], &reply.to(k + 1)).unwrap();
                messages[k + 1] = Some(message);
            }),
        }
    };
    let file = moulin_majority::key_file::write(&shared, &[], &signatures[0]);
    assert!(moulin_majority::key_file::read_on(&file, shared.committee.clone()).is_some());
}

#[test]
fn a_moved_key_signs_its_key_file_in_six_rounds() {
    for sealed in [false, true] {
        let (mut world, shared) = keyed(2, 1, 3);
        world.sealed = sealed;
        let (next, meter) = (world.committee(2, 1, 3, 3), &mut Meter::new(8));
        let moved = world.reshare(meter, &shared, 0, &[1, 2], &next, 3).ok().unwrap();
        let task = batch(&moved, &[1, 2, 3], &[1, 3], 12, 0, 0).unwrap();
        let mut ready = world.prepare(meter, &moved, 3, &task).ok().unwrap();
        let left = ready.batch().left();
        let signed = world.sign_file_long(meter, &mut ready, 3, &task, &left, &moved, &shared.name);
        let file = key_file::write(&moved, &shared.name, &signed.ok().unwrap()[0]);
        let (on, old) = key_file::read_on(&file, next).unwrap();
        assert!(on.name == moved.name && old == shared.name);
    }
}

#[test]
fn six_rounds_name_a_signer_that_spoils_the_key_file() {
    let (mut world, shared) = keyed(2, 1, 4);
    let mut file = |set: &[u8], cheat: usize| {
        let task = batch(&shared, set, &set[..2], 8, 0, 0).unwrap();
        let mut ready = world.prepare(&mut Meter::new(4), &shared, 0, &task).ok().unwrap();
        let left = ready.batch().left();
        let mut meter =
            flipping(4, move |hop| (hop.from_party && hop.party == cheat && hop.step == 1).then_some(0));
        world.sign_file_long(&mut meter, &mut ready, 0, &task, &left, &shared, &[]).map_err(Box::new)
    };
    assert!(!file(&[1, 2, 3, 4], 9).ok().unwrap().is_empty());
    let mut choice = selector(&shared.committee, 4);
    choice.note(&file(&[1, 2, 3, 4], 0).err().unwrap());
    assert_eq!(choice.named(), [1]);
    assert!(!file(&[2, 3, 4], 0).ok().unwrap().is_empty());
}

#[test]
fn each_call_on_a_key_file_in_six_rounds_takes_its_role_its_share_and_free_attempts() {
    let (mut world, shared, task, mut desk) = ready();
    let next = world.committee(2, 1, 3, 3);
    world.reshare(&mut Meter::new(8), &shared, 0, &[1, 2], &next, 3).ok().unwrap();
    let share = |i: usize| read_share(&world.nodes[i].share.as_ref().unwrap().write()).unwrap();
    let (own, foreign, refused) = ([0, 1, 2].map(share), [3, 4].map(share), Some(Abort::Task));
    let [mut helper, mut signer, mut other] = [0, 1, 2].map(|i| world.nodes[i].ready.take().unwrap());
    let (left, set) = (desk.batch().left(), &task.group.old);
    let n = |i: usize| &left[i..i + 1];
    // The other role, and the coordinator in each role.
    assert_eq!(file_six(&mut helper, n(0), &own[0], &[]).err(), refused);
    assert_eq!(file_help(&mut signer, n(0), &own[1], &[]).err(), refused);
    assert_eq!(file_six(&mut desk, n(0), &own[1], &[]).err(), refused);
    assert_eq!(file_help(&mut desk, n(0), &own[0], &[]).err(), refused);
    // A share of the same key on another committee, of another party, with a part cut off, of a larger threshold, and of
    // another key.
    let changed = |i: usize, change: &dyn Fn(&mut Share)| {
        let mut share = read_share(&own[i].write()).unwrap();
        change(&mut share);
        share
    };
    let (key, large) = (
        PublicKey::new(Matrix::expand(&[0; 32]), shared.key.t().to_vec()),
        committee::new(4, 1, &Vec::from_iter((1..=4).map(|i| vec![i; 1_568])), &[0; 96]).unwrap(),
    );
    for i in 0..2 {
        let short = changed(i, &|share| share.mod_q.truncate(1));
        let above = changed(i, &|share| {
            share.public.committee = large.clone();
            share.pair_keys.extend_from_slice(&[0; 64]);
        });
        let keyed = changed(i, &|share| share.public.key = key.clone());
        for share in [&foreign[i], &own[2], &short, &above, &keyed] {
            let started = match i {
                0 => file_help(&mut helper, n(0), share, &[]),
                _ => file_six(&mut signer, n(0), share, &[]),
            };
            assert_eq!(started.err(), refused);
        }
    }
    // The coordinator takes its own batch, the set of the holders and the key of the batch.
    let another = Shared { key, ..shared.clone() };
    assert_eq!(long_key_file(&mut signer, set, n(0), &shared, &[]).err(), refused);
    assert_eq!(long_key_file(&mut desk, &[1, 2, 4], n(0), &shared, &[]).err(), refused);
    assert_eq!(long_key_file(&mut desk, set, n(0), &another, &[]).err(), refused);
    // Six rounds need 2f + 1 holders.
    for ready in [&mut desk, &mut other] {
        ready.batch_mut().ch.group.f = 2;
    }
    assert_eq!(long_key_file(&mut desk, set, n(0), &shared, &[]).err(), refused);
    assert_eq!(file_six(&mut other, n(0), &own[2], &[]).err(), refused);
    for ready in [&mut desk, &mut other] {
        ready.batch_mut().ch.group.f = 1;
    }
    // Lists that are empty, do not rise or pass the batch.
    for numbers in [&[][..], &[left[0], left[0]], &[left[1], left[0]], &[12]] {
        assert_eq!(file_six(&mut signer, numbers, &own[1], &[]).err(), refused);
    }
    assert!([&helper, &signer, &other, &desk].iter().all(|ready| ready.batch().left() == left));
    // Each call starts once on an attempt, and a signer's MAC material goes with it.
    assert!(file_help(&mut helper, n(1), &own[0], &[]).is_ok());
    assert!(file_six(&mut signer, n(1), &own[1], &[]).is_ok());
    assert!(long_key_file(&mut desk, set, n(1), &shared, &[]).is_ok());
    assert_eq!([signer.macs_held()[1], desk.macs_held()[1]], [left.len() - 1; 2]);
    assert_eq!(file_help(&mut helper, n(1), &own[0], &[]).err(), refused);
    assert_eq!(file_six(&mut signer, n(1), &own[1], &[]).err(), refused);
    assert_eq!(long_key_file(&mut desk, set, n(1), &shared, &[]).err(), refused);
    // An attempt meets one kind of phase, and the attempts beside it keep their material.
    assert_eq!(file_four(&mut signer, n(1), &own[1], &[]).err(), refused);
    assert!(file_four(&mut signer, n(0), &own[1], &[]).is_ok());
    assert_eq!(file_six(&mut signer, n(0), &own[1], &[]).err(), refused);
    assert_eq!(signer.macs_held()[1], left.len() - 2);
    // The first message is the echo on the key file's string, under the kind of six rounds.
    let message = key_file::message(&key_file::report(&shared, &[7; 64]));
    let first = file_six(&mut other, n(2), &own[2], &[7; 64]).unwrap().1;
    let view = |kind| other.batch().ch.branch(&[1, left[2]], &message, &[kind]);
    let echo = |mut ch: Channel| ch.send(single(Field::echo(&ch.group, SIGN_ECHO, &[]), empty()));
    assert!(first == echo(view(LONG)) && first != echo(view(SHORT)));
    // The calls for other messages still refuse this string.
    let request = desk.batch().request(n(3), &message, &[LONG]);
    assert_eq!(other.sign_long(&request, &message).err(), refused);
    assert_eq!(helper.help_long(&request, &message).err(), refused);
    // A call on several attempts erases the material of each, and an attempt between them keeps its own.
    let apart = [left[4], left[6], left[8]];
    assert!(file_six(&mut signer, &apart, &own[1], &[]).is_ok());
    assert!(long_key_file(&mut desk, set, &apart, &shared, &[]).is_ok());
    assert_eq!([signer.macs_held()[1], desk.macs_held()[1]], [left.len() - 5, left.len() - 4]);
    assert!(file_four(&mut signer, n(5), &own[1], &[]).is_ok());
    assert_eq!(signer.macs_held()[1], left.len() - 6);
}

#[test]
fn six_rounds_on_a_key_file_refuse_2f_holders() {
    let (mut world, shared) = keyed(2, 1, 4);
    let task = batch(&shared, &[1, 2, 3, 4], &[1, 2], 4, 0, 0).unwrap();
    let mut desk = world.prepare(&mut Meter::new(4), &shared, 0, &task).ok().unwrap();
    let left = desk.batch().left();
    for (f, refused) in [(2, Some(Abort::Task)), (1, None)] {
        desk.batch_mut().ch.group.f = f;
        assert_eq!(long_key_file(&mut desk, &task.group.old, &left, &shared, &[]).err(), refused);
        for i in [0, 3] {
            let call = if i == 0 { file_six } else { file_help };
            let node = &mut world.nodes[i];
            let ready = node.ready.as_mut().unwrap();
            ready.batch_mut().ch.group.f = f;
            assert_eq!(call(ready, &left, node.share.as_ref().unwrap(), &[]).err(), refused);
        }
    }
}

#[test]
fn a_helper_sends_no_share_on_a_key_file_that_a_signer_has_not_begun() {
    for old in [&[][..], &[7; 64]] {
        let (mut world, shared, task, mut desk) = ready();
        let left = desk.batch().left();
        let mut follower = long_key_file(&mut desk, &task.group.old, &left, &shared, &[]).unwrap().0;
        // The helper and party 3 stand on the coordinator's file, and party 2 gets a request on its own old name.
        let mut start = |i: usize, old: &[u8]| {
            let node = &mut world.nodes[i];
            let call = if i == 0 { file_help } else { file_six };
            call(node.ready.as_mut().unwrap(), &left, node.share.as_ref().unwrap(), old).unwrap()
        };
        let [(mut helper, a), (_, b), (_, c)] = [start(0, &[]), start(1, old), start(2, &[])];
        let Ok(Turn::Reply(reply)) = follower.round(desk.batch(), &[Some(a), Some(b), Some(c)]) else {
            panic!()
        };
        let step = helper.round(world.nodes[0].ready.as_mut().unwrap(), &reply.to(0));
        assert_eq!(step.err(), (!old.is_empty()).then_some(Abort::Complaint(2)));
        // The coordinator reads the helper's complaint as a dispute, and names nobody for its form.
        let Err(Failure::Found(found)) = follower.round(desk.batch(), &[Some(vec![2]), None, None]) else {
            panic!()
        };
        assert!(found.disputes == [(1, 2)] && found.cheaters.is_empty());
    }
}

#[test]
fn each_key_of_a_committee_has_its_own_place() {
    let keys = Vec::from_iter((1..=5).map(|i| vec![i; 1_568]));
    let shifted =
        [[&keys[0][..], &keys[1]].concat(), keys[2].clone(), keys[3].clone(), keys[4].clone(), vec![]];
    let made = |keys: &[Vec<u8>]| committee::new(3, 2, keys, &[0; 96]).is_some();
    assert!(made(&keys) && !made(&shifted));
}

#[test]
fn the_coordinator_takes_its_own_batch_and_the_set_of_its_task() {
    let (mut world, _, _, mut desk) = ready();
    let (left, message, own) =
        (desk.batch().left(), framed(b"", b"m"), world.nodes[1].ready.as_mut().unwrap());
    let starts = |ready: &mut Ready, set: &[u8]| {
        let short = FourRounds::start(ready, set, &left[..1], &message).err();
        [short, long(ready, set, &left[1..2], &message).err()]
    };
    assert_eq!(starts(own, &[1, 2, 3]), [Some(Abort::Task); 2]);
    assert_eq!(starts(own, &[]), [Some(Abort::Task); 2]);
    for set in [&[1, 2, 4][..], &[4, 2, 3], &[1, 4, 3], &[1, 2, 3, 4], &[1, 2, 3, 3], &[1, 2], &[]] {
        assert_eq!(starts(&mut desk, set), [Some(Abort::Task); 2]);
    }
    let [four, six] = [SHORT, LONG].map(|kind| desk.batch().request(&left[..1], &message, &[kind]));
    assert!(desk.sign_short(&four, &message).is_err() && desk.help_long(&six, &message).is_err());
    // Six rounds need 2f + 1 holders.
    desk.batch_mut().ch.group.f = 2;
    assert!(long(&mut desk, &[1, 2, 3], &left[..1], &message).is_err());
    desk.batch_mut().ch.group.f = 1;
    assert!(own.batch().left() == left && starts(&mut desk, &[1, 2, 3]) == [None; 2]);
}

#[test]
fn a_key_file_names_the_sharing_and_the_committee_of_its_batch() {
    let (mut world, shared, task, mut desk) = ready();
    let (left, set, refused) = (desk.batch().left(), &task.group.old, Some(Abort::Task));
    // The same points and pair keys under another name, a committee with other free bytes, and another low part of t.
    let keys = Vec::from_iter((1..=3).map(|i| shared.committee.key(i).to_vec()));
    let mut moved = (0..LEN_K).map(|k| {
        let mut t = shared.key.t().to_vec();
        t[k] = t[k] + Fq::ONE;
        PublicKey::new(Matrix::expand(shared.key.matrix().rho()), t)
    });
    let low = moved.find(|key| key.bytes() == shared.key.bytes()).unwrap();
    let others = [
        Shared { key: low, ..shared.clone() },
        Shared { name: [9; 64], ..shared.clone() },
        Shared { committee: committee::new(2, 1, &keys, &[9; 96]).unwrap(), ..shared.clone() },
    ];
    for on in &others {
        assert_eq!(FourRounds::key_file(&mut desk, set, &left, on, &[]).err(), refused);
        assert_eq!(long_key_file(&mut desk, set, &left, on, &[]).err(), refused);
        for (i, node) in world.nodes[..2].iter_mut().enumerate() {
            let mut share = read_share(&node.share.as_ref().unwrap().write()).unwrap();
            share.public = on.clone();
            let own = node.ready.as_mut().unwrap();
            let call = if i == 0 { file_help } else { file_six };
            assert_eq!(
                [call(own, &left, &share, &[]).err(), file_four(own, &left, &share, &[]).err()],
                [refused; 2]
            );
            assert_eq!(own.batch().left(), left);
        }
    }
    assert_eq!(desk.batch().left(), left);
    // A share that lacks a part, and one of a committee that has no place for a holder.
    let small = committee::new(2, 1, &keys, &[9; 96]).unwrap();
    let (mut wide, on) = keyed(2, 1, 4);
    let four = batch(&on, &[1, 2, 3, 4], &[2, 3], 4, 0, 0).unwrap();
    let left = wide.prepare(&mut Meter::new(4), &on, 0, &four).ok().unwrap().batch().left();
    for (i, node) in wide.nodes[..2].iter_mut().enumerate() {
        let [mut cut, mut short] =
            [(); 2].map(|_| read_share(&node.share.as_ref().unwrap().write()).unwrap());
        cut.mod_q.pop();
        (short.public.committee, _) = (small.clone(), short.pair_keys.truncate(3 * 64));
        let (own, call) = (node.ready.as_mut().unwrap(), if i == 0 { file_help } else { file_six });
        for share in [&cut, &short] {
            assert_eq!(
                [call(own, &left, share, &[]).err(), file_four(own, &left, share, &[]).err()],
                [refused; 2]
            );
        }
    }
    // Each way to a ready batch keeps the names: the layer on and off, and the calls with no layer.
    for way in 0..3 {
        world.sealed = way == 1;
        let mut desk = match way {
            2 => prepared(&mut world, &shared, &task, |_, _| ()).ok().unwrap(),
            _ => world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap(),
        };
        let (left, meter) = (desk.batch().left(), &mut Meter::new(3));
        let four = world.sign_file_short(meter, &mut desk, 0, &task, &left[..6], &shared, &[]).ok().unwrap();
        let six = world.sign_file_long(meter, &mut desk, 0, &task, &left[6..], &shared, &[]).ok().unwrap();
        let reads =
            |s: &Vec<u8>| key_file::read_on(&key_file::write(&shared, &[], s), shared.committee.clone());
        assert!(!four.is_empty() && !six.is_empty() && four.iter().chain(&six).all(|s| reads(s).is_some()));
    }
}

#[test]
fn a_request_for_a_key_file_names_batch_attempts_file_and_kind() {
    let (mut world, shared, task, earlier) = ready();
    let mut desk = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
    let left = desk.batch().left();
    for (i, kind) in [(0, LONG), (1, LONG), (1, SHORT)] {
        let node = &mut world.nodes[i];
        let (own, share) = (node.ready.as_mut().unwrap(), node.share.as_ref().unwrap());
        let (before, due) =
            (own.batch().left(), asks(&desk, &left[i + kind as usize..][..1], &shared, &[], kind));
        let mut start = |request: &[u8]| match (i, kind) {
            (0, _) => own.help_own_file_long(request, share, &[]).err(),
            (_, LONG) => own.sign_own_file_long(request, share, &[]).err(),
            _ => own.sign_own_file(request, share, &[]).err(),
        };
        let n = &left[..1];
        let mut others = vec![
            asks(&earlier, n, &shared, &[], kind),
            asks(&desk, n, &shared, &[7; 64], kind),
            asks(&desk, n, &Shared { name: [9; 64], ..shared.clone() }, &[], kind),
            asks(&desk, n, &shared, &[], SHORT + LONG - kind),
            desk.batch().request(n, &key_file::message(&key_file::report(&shared, &[])), &[]),
            desk.batch().request(n, &framed(b"", b"m"), &[kind]),
            encode(&[&desk.batch().ch.session, &[], &[], &[kind]]).to_vec(),
            [&due[..], &[0]].concat(),
            n.to_vec(),
            vec![],
        ];
        others.extend((0..due.len()).step_by(7).map(|at| due[..at].to_vec()));
        others.iter().for_each(|request| assert_eq!(start(request), Some(Abort::Task)));
        assert_eq!(start(&due), None);
        assert_eq!(own.batch().left().len(), before.len() - 1);
    }
    // The coordinator's starts give these requests.
    let set = &task.group.old;
    let four = FourRounds::key_file(&mut desk, set, &left[5..7], &shared, &[7; 64]).unwrap().1;
    let six = long_key_file(&mut desk, set, &left[7..8], &shared, &[8; 64]).unwrap().1;
    assert_eq!(four, asks(&desk, &left[5..7], &shared, &[7; 64], SHORT));
    assert_eq!(six, asks(&desk, &left[7..8], &shared, &[8; 64], LONG));
}

#[test]
fn a_holder_on_another_batch_is_silent_on_a_key_file() {
    let (mut world, shared) = keyed(2, 1, 4);
    let task = batch(&shared, &[1, 2, 3, 4], &[1, 2], 8, 0, 0).unwrap();
    world.prepare(&mut Meter::new(4), &shared, 0, &task).ok().unwrap();
    let earlier = world.nodes[3].ready.take();
    let mut desk = world.prepare(&mut Meter::new(4), &shared, 0, &task).ok().unwrap();
    world.nodes[3].ready = earlier;
    let left = desk.batch().left();
    let found =
        world.sign_file_long(&mut Meter::new(4), &mut desk, 0, &task, &left, &shared, &[]).err().unwrap();
    assert!(found.silent == [4] && found.disputes.is_empty() && found.cheaters.is_empty());
}

#[test]
fn the_coordinator_starts_a_batch_on_a_task_of_its_sharing_alone() {
    let (world, shared) = keyed(2, 1, 3);
    let (set, next) = ([1, 2, 3], world.committee(2, 1, 3, 3));
    let task = batch(&shared, &set, &[2, 3], 4, 0, 0).unwrap();
    let key = PublicKey::new(Matrix::expand(&[0; 32]), shared.key.t().to_vec());
    let on = |other: Shared| batch(&other, &set, &[2, 3], 4, 0, 0).unwrap();
    let others = [
        Task::keygen(&shared.committee),
        Task::reshare(&shared, &[1, 2], &next).unwrap(),
        Task::batch(&shared, &set, 4, 0, 0).unwrap(),
        sealed_task(task.clone()),
        on(Shared { name: [9; 64], ..shared.clone() }),
        on(Shared { key, ..shared.clone() }),
        on(Shared { committee: next, ..shared.clone() }),
    ];
    for other in &others {
        assert!(Batching::start(&shared, other, [[0; 64]; 2]).is_none());
        assert!(
            [false, true].iter().all(|&on| sealed::Desk::start(&shared, other, [[0; 64]; 2], on).is_none())
        );
    }
    // The fields beside the bytes come from the bytes.
    let mut changed = task.clone();
    (changed.group.old, changed.group.f) = (vec![1, 2], 0);
    let (plain, bytes) = Batching::start(&shared, &changed, [[0; 64]; 2]).unwrap();
    let wrapped = sealed::Desk::start(&shared, &changed, [[0; 64]; 2], true).unwrap().0;
    assert!(
        bytes == task.write() && [plain.group(), wrapped.group()].iter().all(|g| g.old == set && g.f == 1)
    );
}

#[test]
fn late_complaints_and_answers_to_handed_tags_name_parties_of_the_task() {
    // The holders of this packed batch are parties 1, 4 and 5, and its task lists five of six parties.
    let (mut world, shared) = keyed(2, 1, 6);
    let task = batch(&shared, &[1, 2, 3, 4, 5], &[4, 5], 4, 2, 3).unwrap();
    let ready = world.prepare(&mut Meter::new(6), &shared, 0, &task).ok().unwrap();
    let found = ready.complaints(&[Some(vec![2]), Some(vec![6]), Some(vec![1])]);
    assert!(found.disputes == [(1, 2), (5, 1)] && found.cheaters.is_empty() && found.silent.is_empty());
    let own = world.nodes[0].ready.as_ref().unwrap();
    assert!(own.complaints(&[None, Some(vec![1]), None]).disputes.is_empty());
    // A desk that has handed no tags finds nothing.
    let desk = sealed::Desk::start(&shared, &task, [[0; 64]; 2], true).unwrap().0;
    let found = desk.handed(&[Some(vec![5]), Some(vec![6]), None, Some(vec![1]), None]);
    assert!(found.disputes.is_empty() && found.cheaters.is_empty() && found.silent.is_empty());
    // Past the commit point a false tag of party 1 shuts the message of party 4, which gets its tags. Its answer names
    // party 1, or is changed to name a party of the task that holds nothing, or one outside the task.
    world.sealed = true;
    for (named, disputes, cheaters) in
        [(1, vec![(4, 1)], vec![]), (2, vec![(4, 2)], vec![]), (6, vec![], vec![4])]
    {
        let mut meter = Meter::new(6);
        meter.tamper(move |hop, mut bytes| {
            match (hop.from_party, hop.party, hop.step) {
                (true, 0, 18) => bytes[0] ^= 1,
                (true, 3, _) if bytes.len() == 1 => bytes[0] = named,
                _ => (),
            }
            Some(bytes)
        });
        let found = world.prepare(&mut meter, &shared, 0, &task).err().unwrap();
        assert_eq!((found.disputes, found.cheaters, found.silent), (disputes, cheaters, vec![]));
    }
}

#[test]
fn a_phase_that_ends_keeps_no_pair_key() {
    let (mut world, shared, task, mut desk) = ready();
    let (left, message) = (desk.batch().left(), framed(b"", b"m"));
    world.sign_short(&mut Meter::new(3), &mut desk, 0, &task, &left[..2], &message).ok().unwrap();
    world.sign_long(&mut Meter::new(3), &mut desk, 0, &task, &left[2..8], &message).ok().unwrap();
    assert_eq!([1, 2].map(|i| world.nodes[i].short.as_ref().unwrap().held()), [[0; 3]; 2]);
    assert_eq!([0, 1, 2].map(|i| world.nodes[i].long.take().unwrap().keys()), [0; 3]);
    // The same after a failed verdict, and where no attempt has a challenge.
    let mut meter = flipping(3, |hop| (hop.from_party && hop.party == 2 && hop.step == 0).then_some(0));
    world.sign_short(&mut meter, &mut desk, 0, &task, &left[8..9], &message).ok().unwrap();
    assert_eq!((world.nodes[1].passed, world.nodes[1].short.as_ref().unwrap().held()), (Some(false), [0; 3]));
    let (mut led, request) = FourRounds::start(&mut desk, &task.group.old, &left[9..10], &message).unwrap();
    let mut own = [1, 2].map(|i| world.nodes[i].ready.take().unwrap());
    let [(mut a, x), (_, y)] = own.each_mut().map(|ready| ready.sign_short(&request, &message).unwrap());
    let Ok(Turn::Reply(reply)) = led.round(&desk, &[None, Some(x), Some(y)]) else { panic!() };
    a.lose(0);
    assert!(matches!(a.round(&mut own[0], &reply.to(1)), Ok(Step::Done(true, last)) if last.is_empty()));
    assert_eq!((a.held(), a.round(&mut own[0], &reply.to(1)).err()), ([0; 3], Some(Abort::OutOfTurn)));
    assert!(!own[0].batch().ch.pair_keys.is_empty());
    // Six rounds that end early, with an empty last message, on an attempt that misses.
    let mut desk = world.prepare(&mut Meter::new(3), &shared, 0, &task).ok().unwrap();
    let mut misses = desk.batch().left().into_iter().filter(|&n| {
        let signed = world.sign_long(&mut Meter::new(3), &mut desk, 0, &task, &[n], &message).ok().unwrap();
        assert_eq!([0, 1, 2].map(|i| world.nodes[i].long.take().unwrap().keys()), [0; 3]);
        signed.is_empty()
    });
    assert!(misses.next().is_some());
}

#[test]
fn no_task_is_formed_on_a_committee_of_another_protocol() {
    let (_, shared) = keyed(2, 1, 3);
    let keys = Vec::from_iter((1..=3).map(|i| shared.committee.key(i).to_vec()));
    let other = Shared { committee: Committee::new(3, &keys, &[0; 96]).unwrap(), ..shared };
    assert!(batch(&other, &[1, 2, 3], &[1, 2, 3], 4, usize::MAX, 3).is_none());
}
