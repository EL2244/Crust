//! The rules that tie sessions together: tasks, the commit point, and the single use of attempts.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::{Meter, Phase};
use moulin_core::field::{Fp, Fq};
use moulin_core::gauss::{sample, widths::WIDE_MASK};
use moulin_core::hash::g_under;
use moulin_core::pack::read_values;
use moulin_core::shamir::Fit;
use moulin_majority::channel::source;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Preparing, Turn};
use moulin_majority::keygen::KeyGen;
use moulin_majority::prepare::Prepare;
use moulin_majority::reshare::Reshare;
use moulin_majority::suite::{DRAW, FOR_BATCH, FOR_KEM, FOR_NONCE, FOR_WIDE};
use moulin_majority::{Abort, Step, sealed};

#[test]
fn a_party_discloses_between_round_1_and_the_commit_point_alone() {
    let (world, shared) = keyed("sessions", 3, 3);
    for (last, discloses) in [(0, false), (1, true), (15, true), (16, false), (17, false), (19, false)] {
        let shown = relay(&world, &shared, last, &|_, _, _| {}).remove(0).party.disclose();
        assert_eq!(shown.map(|bytes| bytes.len()), discloses.then_some(64 * (8 + 2)), "after reply {last}");
    }
    let mut refused = relay(&world, &shared, 5, &|r, i, bytes| {
        if r == 5 && i == 0 {
            bytes.push(0)
        }
    })
    .remove(0);
    assert_eq!(refused.party.round(&[]).err(), Some(Abort::OutOfTurn));
    assert!(refused.party.disclose().is_none(), "a party that has refused sends nothing more");
}

#[test]
fn no_message_reads_the_key_before_all_have_committed() {
    let (mut world, shared) = keyed("sessions", 3, 3);
    let sent = |world: &run::World, last| relay(world, &shared, last, &|_, _, _| {}).remove(0).sent;
    let before = [sent(&world, 3), sent(&world, 15), sent(&world, 16), sent(&world, 17)];
    shift_share(&mut world, 0, false);
    shift_share(&mut world, 0, true);
    let after = [sent(&world, 3), sent(&world, 15), sent(&world, 16), sent(&world, 17)];
    assert!(before[..3] == after[..3] && before[3] != after[3]);
    // One missing tag on the commit point keeps the key out.
    let held = relay(&world, &shared, 17, &|r, i, bytes| {
        if r == 17 && i == 0 {
            bytes[4] ^= 1
        }
    })
    .remove(0);
    assert!(held.sent.is_empty() && matches!(held.end, Some(Err(Abort::Complaint(2)))));
}

#[test]
fn an_attempt_meets_one_message() {
    let (mut world, shared) = keyed("sessions", 3, 3);
    let other = world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    let desk = world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    let batch = world.nodes[0].batch.as_mut().unwrap();
    assert_eq!(batch.left(), [0, 1, 2, 3]);
    for numbers in [&[][..], &[1, 1], &[2, 1], &[4], &[0, 200]] {
        assert_eq!(
            batch.sign(&desk.request(numbers, b"a", &[]), b"a").err(),
            Some(Abort::Task),
            "{numbers:?}"
        );
    }
    assert_eq!(batch.sign(&desk.request(&[1], b"a", &[]), b"b").err(), Some(Abort::Task), "another message");
    assert_eq!(batch.sign(&other.request(&[1], b"a", &[]), b"a").err(), Some(Abort::Task), "another batch");
    assert_eq!(batch.sign(&desk.request(&[1], &[255], &[]), &[255]).err(), Some(Abort::Task), "a key file");
    assert_eq!(batch.left(), [0, 1, 2, 3]);
    assert!(batch.sign(&desk.request(&[1, 3], b"a", &[]), b"a").is_ok());
    assert_eq!(batch.left(), [0, 2]);
    for message in [b"a", b"b"] {
        assert_eq!(batch.sign(&desk.request(&[0, 1], message, &[]), message).err(), Some(Abort::Task));
    }
}

/// A request numbers its attempts by bytes, so a crate above cuts a larger batch into blocks before it signs.
#[test]
fn a_batch_of_over_256_attempts_opens_no_phase() {
    let (mut world, shared) = keyed("sessions", 3, 3);
    let desk = world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    let (batch, request) = (world.nodes[0].batch.as_mut().unwrap(), desk.request(&[1], b"a", &[]));
    batch.attempts.resize_with(257, || None);
    assert_eq!(batch.sign(&request, b"a").err(), Some(Abort::Task));
    assert_eq!(batch.left(), [0, 1, 2, 3], "a refusal spends nothing");
    batch.attempts.truncate(256);
    assert!(batch.sign(&request, b"a").is_ok(), "the twin");
}

#[test]
fn an_online_phase_keeps_to_its_batch_and_ends() {
    let (mut world, shared) = keyed("sessions", 3, 3);
    let task = plain(&shared, &[1, 2, 3]);
    let first = world.prepare(&mut Meter::new(6), &shared, 0, task.clone()).ok().unwrap();
    let (mut kept, neighbour) = (world.nodes[0].batch.take().unwrap(), world.nodes[1].batch.take().unwrap());
    let mut second = world.prepare(&mut Meter::new(6), &shared, 0, task.clone()).ok().unwrap();
    let start = |batch: &mut moulin_majority::sign::Batch, number| {
        batch.sign(&first.request(&[number], b"a", &[]), b"a").ok().unwrap().0
    };
    let (mut phase, mut twin) = (start(&mut kept, 0), start(&mut kept, 1));
    assert_eq!(phase.round(world.nodes[0].batch.as_ref().unwrap(), &[0; 64]).err(), Some(Abort::Task));
    assert_eq!(phase.round(&neighbour, &[0; 64]).err(), Some(Abort::Task), "the same batch at another party");
    assert_eq!(
        twin.round(&kept, &[0; 68]).err(),
        Some(Abort::Complaint(2)),
        "with its own batch it reads the reply"
    );
    let signed =
        world.sign(&mut Meter::new(6), &mut second, 0, &task, &[0, 1, 2, 3], &run::framed(b"", b"m"));
    let node = &mut world.nodes[0];
    assert!(
        !signed.ok().unwrap().is_empty() && node.signing.as_ref().unwrap().live() == 0,
        "attempts go after round 6"
    );
    assert_eq!(
        node.signing.as_mut().unwrap().round(node.batch.as_ref().unwrap(), &[]).err(),
        Some(Abort::OutOfTurn)
    );
}

#[test]
fn parties_of_a_phase_agree_on_message_and_attempts() {
    let (mut world, shared) = keyed("sessions", 3, 3);
    let desk = world.prepare(&mut Meter::new(6), &shared, 0, plain(&shared, &[1, 2, 3])).ok().unwrap();
    let mut start = |i: usize, number, message: &[u8]| {
        world.nodes[i]
            .batch
            .as_mut()
            .unwrap()
            .sign(&desk.request(&[number], message, &[]), message)
            .ok()
            .unwrap()
    };
    // Party 1 gets the first tags of parties 2 and 3, where party 3 may hold another request.
    let phases = [(0, 0, b"a"), (1, 1, b"b"), (2, 3, b"a")].map(|(number, theirs, message)| {
        (
            start(0, number, b"a").0,
            [&[0; 4], &start(1, number, b"a").1[..32], &start(2, theirs, message).1[..32]].concat(),
        )
    });
    let ends =
        phases.map(|(mut phase, tags)| phase.round(world.nodes[0].batch.as_ref().unwrap(), &tags).err());
    assert_eq!(ends, [None, Some(Abort::Complaint(3)), Some(Abort::Complaint(3))]);
}

fn with(on: &Shared, change: impl FnOnce(&mut Shared)) -> Shared {
    let mut other = on.clone();
    change(&mut other);
    other
}

#[test]
fn tasks_are_held_against_the_stored_share() {
    let (world, shared) = keyed("tasks", 5, 5);
    let (share, key) = (world.nodes[0].share.as_ref().unwrap(), keyed("other key", 3, 3).1.key);
    let (lower, next, all) = (world.committee(3, 0, 5), world.committee(3, 5, 5), [1, 2, 3, 4, 5]);
    let others = [
        with(&shared, |s| s.committee = lower),
        with(&shared, |s| s.name[0] ^= 1),
        with(&shared, |s| s.key = key),
    ];
    let (kem, seeds) = (|i: usize| world.nodes[i].kem[..].try_into().unwrap(), [[1; 64], [2; 64]]);
    let batch = |on| Prepare::start(share, &plain(on, &all).write(), &[0; 64]).err();
    let task = |on| Task::reshare(on, &all, &next).unwrap().write();
    let give = |on| Reshare::give(share, &next, kem(0), &task(on), &seeds).err();
    let take = |on| Reshare::take(on, &next, kem(5), &task(&shared), &seeds).err();
    assert_eq!([batch(&shared), give(&shared), take(&shared)], [None; 3]);
    for other in &others {
        assert_eq!([batch(other), give(other), take(other)], [Some(Abort::Task); 3]);
    }
    assert_eq!(
        Prepare::start(share, &plain(&others[0], &[1, 2, 3]).write(), &[0; 64]).err(),
        Some(Abort::Task)
    );
    let on = |task| <Prepare>::start_on(share, task, &[0; 64]).err();
    assert_eq!(on(plain(&shared, &all)), None);
    assert_eq!([on(plain(&others[0], &all)), on(plain(&others[1], &all))], [Some(Abort::Task); 2]);
    let (mut low, mut few) = (plain(&shared, &all), plain(&shared, &all));
    low.group.f = 1;
    few.group.holders.truncate(4);
    assert_eq!([on(low), on(few)], [Some(Abort::Task); 2]);
    // A set with a point outside the committee, and another committee of the same sizes.
    let (mut outside, four) =
        (plain(&shared, &all), with(&shared, |s| s.committee = world.committee(5, 5, 5)));
    outside.group.old[4] = 6;
    assert_eq!([on(outside), on(plain(&four, &all))], [Some(Abort::Task); 2]);
    assert_eq!(
        Reshare::give(share, &world.committee(4, 5, 5), kem(0), &task(&shared), &seeds).err(),
        Some(Abort::Task)
    );
    assert_eq!(Reshare::give(share, &next, kem(1), &task(&shared), &seeds).err(), Some(Abort::Task));
    let keygen = |committee, i| {
        KeyGen::start(&shared.committee, kem(i), &Task::keygen(committee).write(), &seeds).err()
    };
    assert_eq!(
        [keygen(&shared.committee, 0), keygen(&next, 0), keygen(&shared.committee, 5)],
        [None, Some(Abort::Task), Some(Abort::Task)]
    );
}

#[test]
fn committees_of_another_form_are_refused() {
    let (world, shared) = keyed("forms", 3, 3);
    let other = |committee: &Committee| {
        let mut form = committee.form().clone();
        form.version = b"another".to_vec();
        Committee::with(committee.bytes(), form).unwrap()
    };
    let (stored, next, all) =
        (world.nodes[0].share.as_ref().unwrap().write(), world.committee(3, 3, 3), [1, 2, 3]);
    let (kem, seeds) = (|i: usize| world.nodes[i].kem[..].try_into().unwrap(), [[1; 64], [2; 64]]);
    let source = sealed::Source::new(&[1; 64], &[2; 64], 0);
    for (old, new) in [(false, false), (true, false), (false, true)] {
        let share =
            Share::read_on(&stored, if old { other(&shared.committee) } else { shared.committee.clone() })
                .unwrap();
        let (on, to) = (&share.public, if new { other(&next) } else { next.clone() });
        let (batch, moving) = (plain(on, &all), Task::reshare(on, &all, &to).unwrap());
        let making = sealed::sealed_task(Task::keygen(&to)).write();
        assert_eq!(sealed::KeyGen::start(&to, kem(3), &making, &source).is_ok(), !new);
        let starts = [
            Prepare::start(&share, &batch.write(), &[0; 64]).is_ok(),
            sealed::Prepare::start(&share, &sealed::sealed_task(batch).write(), &source).is_ok(),
        ];
        let moves = [
            Reshare::give(&share, &to, kem(0), &moving.write(), &seeds).is_ok(),
            Reshare::take(on, &to, kem(3), &moving.write(), &seeds).is_ok(),
            sealed::Reshare::take(on, &to, kem(3), &sealed::sealed_task(moving).write(), &source).is_ok(),
        ];
        assert_eq!((starts, moves), ([!old; 2], [!old && !new; 3]), "{old} {new}");
    }
}

/// More further values mod q than values mod P.
#[test]
fn a_plain_batch_bears_many_further_values() {
    let (world, shared) = keyed("sessions", 3, 3);
    let mut task = plain(&shared, &[1, 2, 3]);
    task.extra = [0, 6_000];
    let (mut desk, _): (Preparing, _) = Preparing::start_on(&shared, task.clone(), [[1; 64], [2; 64]]);
    let start =
        |i: usize| Prepare::start_on(world.nodes[i].share.as_ref().unwrap(), task.clone(), &[i as u8; 64]);
    let (mut parties, mut messages): (Vec<Prepare>, Vec<_>) = (0..3).map(|i| start(i).unwrap()).unzip();
    for _ in 1..6 {
        let Ok(Turn::Reply(reply)) = desk.round(&Vec::from_iter(messages.drain(..).map(Some))) else {
            panic!()
        };
        for (j, party) in parties.iter_mut().enumerate() {
            let Ok(Step::Send(message)) = party.round(&reply.to(j)) else { panic!() };
            messages.push(message);
        }
    }
}

#[test]
fn tasks_have_their_ranges() {
    let (world, on) = keyed("tasks", 5, 7);
    let all = [1, 2, 3, 4, 5, 6, 7];
    let batch = |set: &[u8], attempts, k, w| Task::batch(&on, set, attempts, k, w).is_some();
    assert!(
        batch(&all[..5], 4, 0, 0) && batch(&all, 32, 0, 0) && batch(&all, 4, 2, 5) && batch(&all, 4, 2, 7)
    );
    assert!(
        !batch(&all[..4], 4, 0, 0) && !batch(&[1, 2, 3, 4, 4], 4, 0, 0) && !batch(&[1, 2, 3, 4, 8], 4, 0, 0)
    );
    assert!(!batch(&[0, 1, 2, 3, 4], 4, 0, 0) && !batch(&[2, 1, 3, 4, 5], 4, 0, 0));
    assert!(!batch(&all, 0, 0, 0) && !batch(&all, 6, 0, 0) && !batch(&all, 36, 0, 0));
    assert!(!batch(&all, 4, 1, 5) && !batch(&all, 4, 3, 5) && !batch(&all[..6], 4, 2, 5));
    assert!(!batch(&all, 4, 2, 4) && !batch(&all, 4, 2, 8));
    let next = world.committee(3, 7, 3);
    assert!(Task::reshare(&on, &all[..5], &next).is_some() && Task::reshare(&on, &all[..4], &next).is_none());
    assert!(Task::reshare(&on, &all, &on.committee).is_none());
    let outside = Task::batch(&on, &all[1..], 4, 0, 0).unwrap().write();
    assert_eq!(
        Prepare::start(world.nodes[0].share.as_ref().unwrap(), &outside, &[0; 64]).err(),
        Some(Abort::Task)
    );
}

#[test]
fn committees_and_shares_are_read_strictly() {
    let (world, on) = keyed("sessions", 3, 3);
    let keys = |n: usize| Vec::from_iter((0..n).map(|i| vec![i as u8; 1_568]));
    let new = |t, keys: Vec<Vec<u8>>| Committee::new(t, &keys, &[0; 96]).is_some();
    assert!(
        new(3, keys(3)) && new(128, keys(128)) && !new(2, keys(3)) && !new(4, keys(3)) && !new(3, keys(129))
    );
    assert!(!new(3, [keys(3), keys(1)].concat()), "keys are distinct");
    let read =
        |n: usize| Committee::read(&[&[3, n as u8, 97][..], &keys(n).concat(), &[0; 96]].concat()).is_some();
    assert!(read(128) && !read(129));
    let bytes = on.committee.bytes();
    assert!(
        Committee::read(bytes).is_some()
            && Committee::read(&bytes[1..]).is_none()
            && Committee::read(&[]).is_none()
    );
    let ones = |key: &[u8]| key.iter().map(|byte| byte.count_ones()).sum::<u32>();
    let pair_keys = &world.nodes[0].share.as_ref().unwrap().pair_keys;
    assert!(pair_keys[64..].chunks(64).all(|key| (200..312).contains(&ones(key))), "pair keys are balanced");
    let stored = world.nodes[1].share.as_ref().unwrap().write();
    assert!(Share::read(&stored).unwrap().write()[..] == stored[..]);
    assert!((0..stored.len()).step_by(997).all(|cut| Share::read(&stored[..cut]).is_none()));
    for at in (0..stored.len()).step_by(499) {
        let mut damaged = stored.to_vec();
        damaged[at] ^= 4;
        assert!(Share::read(&damaged).is_none(), "byte {at}");
    }
    assert!(Committee::with(&[3], on.committee.form().clone()).is_none());
    // A key that fails the check of FIPS 203 stops key generation.
    let mut bad = bytes.to_vec();
    bad[3 + 1_568..3 + 1_570].fill(255);
    let bad = Committee::read(&bad).unwrap();
    let start = KeyGen::start(
        &bad,
        world.nodes[0].kem[..].try_into().unwrap(),
        &Task::keygen(&bad).write(),
        &[[0; 64]; 2],
    );
    assert_eq!(start.err(), Some(Abort::Task));
}

#[test]
fn one_key_in_both_committees_is_refused_under_the_layer_and_takes_two_roles_without_it() {
    both_roles(false);
    both_roles(true);
}

fn both_roles(sealed: bool) {
    let (mut world, shared) = keyed("both", 3, 3);
    world.sealed = sealed;
    (world.nodes[3].kem, world.nodes[4].kem) = (world.nodes[0].kem.clone(), world.nodes[1].kem.clone());
    let next = world.committee(3, 3, 3);
    assert!(next.key(1) == shared.committee.key(1) && next.key(3) != shared.committee.key(3));
    // In each role it gets as many bytes as a party that has this role alone.
    let mut meter = Meter::new(6);
    let moved = world.reshare(&mut meter, &shared, 0, &[1, 2, 3], &next, 3).ok();
    assert_eq!(moved.is_none(), sealed);
    let Some(moved) = moved else { return };
    let got = &meter.of(Phase::Reshare).received;
    assert!(got[0] == got[2] && got[3] == got[5]);
    let (old, new) = (world.nodes[0].share.as_ref().unwrap(), world.nodes[3].share.as_ref().unwrap());
    assert!(old.mod_p[..] != new.mod_p[..] && old.pair_keys[64..128] != new.pair_keys[64..128]);
    let signed = world.serve(
        &mut Meter::new(6),
        &moved,
        3,
        &mut moulin_majority::select::Selector::new(3, 3, 8),
        false,
        1,
    );
    assert!(signed.unwrap().0 > 0);
}

#[test]
fn early_secrets_go_at_the_commit_point() {
    let (world, shared) = keyed("sessions", 3, 3);
    let held = |last| {
        let one = relay(&world, &shared, last, &|_, _, _| {}).remove(0);
        (one.party.early().seeds.len(), one.party.early().ch.session_keys().len())
    };
    assert_eq!((held(15), held(16)), ((512, 128), (0, 0)));
    let mut failed = relay(&world, &shared, 5, &|_, _, _| {}).remove(0);
    assert!(failed.party.round(&[]).is_err());
    assert!(failed.party.early().seeds.is_empty() && failed.party.early().ch.session_keys().is_empty());
}

/// The message of this machine at this step of a run.
fn heard(machine: usize, step: usize, run: impl FnOnce(&mut Meter)) -> Vec<u8> {
    let (mut meter, kept) = (Meter::new(8), std::rc::Rc::new(std::cell::RefCell::new(Vec::new())));
    let log = kept.clone();
    meter.tamper(move |hop, message| {
        if (hop.step, hop.party, hop.from_party) == (step, machine, true) {
            *log.borrow_mut() = message.clone();
        }
        Some(message)
    });
    run(&mut meter);
    kept.take()
}

#[test]
fn terms_of_sums_leave_under_pads() {
    let (mut world, shared) = keyed("pads", 3, 4);
    // Round 10 of a batch opens values of degree 1. Bare terms over their weights 3, -3 and 1 would lie on lines.
    let terms = relay(&world, &shared, 9, &|_, _, _| {}).into_iter().zip([3, -3, 1]);
    let rows = terms.flat_map(|(one, w)| {
        read_values::<Fp>(&one.sent[..44]).into_iter().map(move |x| x * Fp::from_i64(w).inv())
    });
    let rows = Vec::from_iter(rows);
    assert!(
        (0..8).all(|k| Fit::at_zero(&[1, 2, 3], 1).open(&[rows[k], rows[8 + k], rows[16 + k]]).is_none())
    );
    // In resharing a bare term of party 2 would be its share times -3, less parts x and 2 x in turn.
    let (next, share) = (world.committee(3, 4, 4), world.nodes[1].share.as_ref().unwrap().mod_p.to_vec());
    let term = heard(1, 3, |meter| assert!(world.reshare(meter, &shared, 0, &[1, 2, 3], &next, 4).is_ok()));
    let term = read_values::<Fp>(&term[..44]);
    let part = |k: usize| Fp::from_i64(-3) * share[k] - term[k];
    assert!((0..4).all(|g| part(2 * g + 1) != part(2 * g) + part(2 * g)));
    // In round 24 of key generation the bare terms of party 4 would be its wide masks, mod P and mod q.
    let terms = [0, 1, 2, 3].map(|i| {
        let mut world = run::World::unsealed(4, world.seeds);
        let term = heard(i, 23, |meter| drop(world.keygen_once(meter, &shared.committee, 0)));
        let key = source(&world.seeds.get("keygen", i, 3 * world.count + 2), FOR_WIDE).bytes::<64>();
        let wide = sample([0, 1, 2, 3].map(|j| g_under(&key, DRAW, &[b"wide", &[j, 0]])), WIDE_MASK, 8);
        (
            read_values::<Fp>(&term[..44]),
            read_values::<Fq>(&term[(1_301 * 44usize).div_ceil(8)..][..23]),
            wide,
        )
    });
    let (x, y, wide) = &terms[3];
    assert!((0..8).all(|k| x[k] != Fp::from_i64(-wide[k]) && y[k] != Fq::from_i64(wide[k])));
    let s1 = |k: usize| terms.iter().fold(Fp::ZERO, |sum, (x, _, wide)| sum + x[k] + Fp::from_i64(wide[k]));
    assert!(
        (0..8).all(|k| s1(k).centred().abs() <= 4),
        "these are the masks, since terms and masks add up to s1"
    );
}

#[test]
fn coordinators_end_with_their_session() {
    use moulin_majority::coordinator::{Failure, Keying, Preparing};
    let (mut world, shared) = keyed("sessions", 3, 3);
    let mut desk = Preparing::start(&shared, &[1, 2, 3], [4, 0, 0], [[0; 64]; 2]).unwrap().0;
    assert!(
        matches!(desk.round(&[None, None, None]), Err(Failure::Found(found)) if found.silent == [1, 2, 3])
    );
    assert!(matches!(desk.round(&[None, None, None]), Err(Failure::Abort(Abort::OutOfTurn))));
    let mut keying = Keying::keygen(&shared.committee).0;
    assert_eq!(keying.round(&[None, None, None]).err(), Some(Abort::Missing));
    assert_eq!(keying.round(&[None, None, None]).err(), Some(Abort::OutOfTurn));
    let out =
        forget(&mut world, 0..3).keygen_once(&mut silencing(6, Phase::Keygen, 27, 1), &shared.committee, 0);
    assert!(world.nodes[0].share.is_some(), "the run reached its last round");
    assert!(
        matches!(out, Err(Failure::Abort(Abort::Missing))),
        "no key is reported unless all have stored it"
    );
}

#[test]
fn sealed_sessions_make_the_same_tests_at_their_start() {
    use moulin_majority::sealed::{self, Source, sealed_task};
    let (world, on) = keyed("tasks", 3, 3);
    let (share, next, other) =
        (world.nodes[0].share.as_ref().unwrap(), world.committee(3, 3, 3), with(&on, |s| s.name[0] ^= 1));
    let (kem, z, refused) = (
        |i: usize| world.nodes[i].kem[..].try_into().unwrap(),
        Source::new(&[0; 64], &[0; 64], 0),
        Some(Abort::Task),
    );
    let keygen = |on: &Committee, task: Task, i| sealed::KeyGen::start(on, kem(i), &task.write(), &z).err();
    let mut bad = next.bytes().to_vec();
    bad[3 + 1_568..3 + 1_570].fill(255);
    let (bad, task) = (Committee::read(&bad).unwrap(), |on| sealed_task(Task::keygen(on)));
    assert_eq!(keygen(&next, task(&next), 3), None);
    let others = [
        keygen(&next, Task::keygen(&next), 3),
        keygen(&next, task(&bad), 3),
        keygen(&bad, task(&bad), 3),
        keygen(&next, task(&next), 0),
    ];
    assert_eq!(others, [refused; 4]);
    let task = |on| sealed_task(Task::reshare(on, &[1, 2, 3], &next).unwrap()).write();
    let give = |on, i| sealed::Reshare::give(share, &next, kem(i), &task(on), &z).err();
    let take = |from, i| sealed::Reshare::take(from, &next, kem(i), &task(&on), &z).err();
    assert_eq!([give(&on, 0), take(&on, 3)], [None; 2]);
    assert_eq!([give(&other, 0), give(&on, 1), give(&on, 3), take(&other, 3), take(&on, 0)], [refused; 5]);
    let batch = |task: Task| sealed::Prepare::start(share, &task.write(), &z).err();
    let set = [1, 2, 3];
    assert_eq!(
        [
            batch(sealed_task(plain(&on, &set))),
            batch(plain(&on, &set)),
            batch(sealed_task(plain(&other, &set)))
        ],
        [None, refused, refused]
    );
    assert_eq!(<sealed::Prepare>::start_on(share, plain(&other, &set), &z).err(), refused);
}

#[test]
fn a_seed_gives_other_bytes_for_each_purpose() {
    let (world, on) = keyed("sessions", 3, 3);
    let (seed, next) = ([5; 64], world.committee(3, 3, 3));
    let bytes = [FOR_KEM, FOR_NONCE, FOR_BATCH, FOR_WIDE].map(|purpose| source(&seed, purpose).bytes::<64>());
    assert!((0..4).all(|i| !bytes[..i].contains(&bytes[i])));
    let batch =
        Prepare::start(world.nodes[0].share.as_ref().unwrap(), &plain(&on, &[1, 2, 3]).write(), &seed)
            .unwrap()
            .1;
    let keygen = KeyGen::start(
        &next,
        world.nodes[3].kem[..].try_into().unwrap(),
        &Task::keygen(&next).write(),
        &[seed; 2],
    )
    .unwrap()
    .1;
    let sent = moulin_majority::ext::encapsulate(next.key(2), bytes[0][..32].try_into().unwrap()).unwrap().0;
    assert!(batch[..64] == bytes[2] && keygen[..64] == bytes[1] && keygen[64..64 + 1_568] == sent);
}

#[test]
fn key_generation_keeps_no_second_copy_of_the_share() {
    let world = run::World::unsealed(3, harness::seed::Seeds::Fixed("copy"));
    let committee = world.committee(3, 0, 3);
    let (mut desk, task) = moulin_majority::coordinator::Keying::keygen(&committee);
    let start = |i: usize| {
        KeyGen::start(&committee, world.nodes[i].kem[..].try_into().unwrap(), &task, &[[i as u8; 64]; 2])
            .unwrap()
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..3).map(start).map(|(p, m)| (p, Some(m))).unzip();
    while let Ok(Turn::Reply(reply)) = desk.round(&messages) {
        for (i, party) in parties.iter_mut().enumerate() {
            let before = party.held().0.len();
            messages[i] = Some(match party.round(&reply.to(i), &[9; 64]).unwrap() {
                Step::Send(message) => message,
                Step::Done(..) => {
                    assert!(before > 0 && party.held().0.is_empty() && party.held().1.is_empty());
                    return;
                }
            });
        }
    }
    panic!("these seeds give a key");
}
