//! A coordinator or a party that cheats, on the engine in the clear. Each refusal has a twin that passes, so that no
//! test can pass for the wrong reason.
mod common;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::coordinator;
use graupel::dealer::{Dealt, Secrets, deal_secrets, deal_with};
use graupel::gate::{P4, refused_cells};
use graupel::party::{self, Batch};
use graupel::table::Table;
use graupel::wire;
use harness::seed::fixed;
use std::sync::OnceLock;

fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let dealt = deal_with(2, 3, &fixed("graupel/cheating key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        let table = Table::load_with(&dealt.table, Clear::load).unwrap();
        (dealt, table)
    })
}

const SIGNERS: [u8; 2] = [1, 3];

/// Each signer's step on one message.
fn round<S, T>(
    states: Vec<S>,
    message: &[u8],
    mut step: impl FnMut(S, &[u8]) -> Result<(T, Vec<u8>), Abort>,
) -> Result<(Vec<T>, Vec<Vec<u8>>), Abort> {
    let (mut next, mut replies) = (Vec::new(), Vec::new());
    for state in states {
        let (state, reply) = step(state, message)?;
        next.push(state);
        replies.push(reply);
    }
    Ok((next, replies))
}

/// A batch of one block, the same on each call.
fn prepare() -> (Vec<Batch<Clear>>, coordinator::Batch) {
    let (dealt, table) = key();
    let shares: Vec<_> = SIGNERS.iter().map(|&p| &dealt.shares[p as usize - 1]).collect();
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let (states, replies) = round(shares, &task, |share, task| {
        party::start(share, table, task, &fixed("fresh", share.party() as u64))
    })
    .unwrap();
    let (listed, commitments) = started.list_commitments(&replies).unwrap();
    let (states, replies) = round(states, &commitments, |s, m| s.open_coin(m)).unwrap();
    let (listed, openers) = listed.list_openers(&replies).unwrap();
    let (states, replies) = round(states, &openers, |s, m| s.commit_nonces(table, m)).unwrap();
    let (batch, reply) = listed.collect(&replies).unwrap();
    (states.into_iter().map(|s| s.finish(&reply).unwrap()).collect(), batch)
}

/// The size that a coefficient of a true z never reaches: gamma1 - beta.
const BOUND: i64 = (1 << 19) - 196;

fn large(z: &[i64]) -> usize {
    z.iter().filter(|&&x| x.abs() >= BOUND).count()
}

/// One session on one attempt, with a change to the returned values of v. Gives each z that the coordinator reads.
fn session(attempt: u8, change_v: u64) -> Vec<Vec<i64>> {
    let (_, table) = key();
    let (parties, batch) = prepare();
    let message = b"a message";
    let (requested, request) = batch.request(&[attempt], b"", message).unwrap();
    let (states, replies) = round(parties, &request, |b, r| {
        {
            let approval = common::approve(&b, b"", message);
            b.open_w(r, &approval)
        }
        .map_err(|r| r.abort)
    })
    .unwrap();
    let (picked, openers) = requested.list_openers(&replies).unwrap();
    let (states, replies) = round(states, &openers, |s, m| s.share_statistic(table, m)).unwrap();
    let (returned, mut values) = picked.return_v(&replies).unwrap();
    if !values.is_empty() {
        let v = wire::read(&values, 1, P4).unwrap()[0];
        values.clear();
        wire::write(&mut values, &[(v + change_v) % P4], P4);
    }
    let (_, replies) = round(states, &values, |s, m| s.respond(table, m)).unwrap();
    returned.responses(&replies).unwrap()
}

#[test]
fn a_lock_opens_on_a_passed_attempt_alone() {
    // Over the seven attempts of one batch, each z is small or uniform, and both kinds occur.
    let (mut passed, mut refused) = (0, 0);
    for attempt in 0..7 {
        for z in session(attempt, 0) {
            match large(&z) {
                0 => passed += 1,
                count => {
                    assert!(
                        count > 1_000,
                        "a shut lock leaves z uniform, with {count} large values of 1,280"
                    );
                    refused += 1;
                }
            }
        }
    }
    assert!(passed > 0 && refused > 0, "{passed} passed and {refused} refused");
}

#[test]
fn a_false_v_keeps_the_lock_shut() {
    // The twin with the true v: find an attempt that passes.
    let attempt = (0..7).find(|&a| session(a, 0).iter().any(|z| large(z) == 0)).expect("an attempt passes");
    for change in [1, 769, 769 * 769, 769 * 769 * 769, P4 - 1] {
        for z in session(attempt, change) {
            assert!(large(&z) > 1_000);
        }
    }
}

/// The steps of preprocessing up to round 3, with a change to the list of openers that the coordinator sends.
fn prepare_with_openers(change: impl Fn(&mut Vec<u8>)) -> Result<(), Abort> {
    let (dealt, table) = key();
    let shares: Vec<_> = SIGNERS.iter().map(|&p| &dealt.shares[p as usize - 1]).collect();
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS)?;
    let (states, replies) =
        round(shares, &task, |share, task| party::start(share, table, task, &fixed("fresh", 9)))?;
    let (listed, commitments) = started.list_commitments(&replies)?;
    let (states, mut replies) = round(states, &commitments, |s, m| s.open_coin(m))?;
    change(&mut replies[1]);
    let openers = replies.concat();
    round(states, &openers, |s, m| s.commit_nonces(table, m))?;
    listed.list_openers(&replies)?;
    Ok(())
}

#[test]
fn a_false_opener_stops_the_batch() {
    assert_eq!(prepare_with_openers(|_| {}), Ok(()));
    assert_eq!(prepare_with_openers(|opener| opener[0] ^= 1), Err(Abort::BadOpening));
}

#[test]
fn a_changed_own_entry_is_refused() {
    let (dealt, table) = key();
    let (_, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let start = || party::start(&dealt.shares[0], table, &task, &fixed("fresh", 1)).unwrap();
    let (state, own) = start();
    let listed = [own.clone(), vec![7; 64]].concat();
    assert!(state.open_coin(&listed).is_ok());
    let (state, _) = start();
    let changed = [vec![8; 64], own].concat();
    assert_eq!(state.open_coin(&changed).err(), Some(Abort::OwnEntryChanged));
}

#[test]
fn an_attempt_serves_once() {
    for (second, expected) in [(3, None), (2, Some(Abort::AttemptUsed))] {
        let (parties, batch) = prepare();
        let first = batch.request(&[2], b"", b"m").unwrap().1;
        let party = parties.into_iter().next().unwrap();
        let party = {
            let approval = common::approve(&party, b"", b"m");
            party.open_w(&first, &approval)
        }
        .unwrap()
        .0
        .abandon();
        let mut again = first.clone();
        let last = again.len() - 1;
        again[last] = second;
        assert_eq!(
            {
                let approval = common::approve(&party, b"", b"m");
                party.open_w(&again, &approval)
            }
            .err()
            .map(|r| r.abort),
            expected
        );
    }
}

#[test]
fn a_request_for_another_batch_is_refused() {
    for (change, expected) in [(0, None), (1, Some(Abort::WrongBatch))] {
        let (parties, batch) = prepare();
        let mut request = batch.request(&[0], b"", b"m").unwrap().1;
        request[0] ^= change;
        let party = parties.into_iter().next().unwrap();
        assert_eq!(
            {
                let approval = common::approve(&party, b"", b"m");
                party.open_w(&request, &approval)
            }
            .err()
            .map(|r| r.abort),
            expected
        );
    }
}

#[test]
fn signers_with_different_messages_cannot_open_w() {
    let (dealt, table) = key();
    for same in [true, false] {
        let (parties, batch) = prepare();
        let (requested, request) = batch.request(&[0], b"", b"m").unwrap();
        let mut states = Vec::new();
        let mut replies = Vec::new();
        for (k, party) in parties.into_iter().enumerate() {
            let message: &[u8] = if same || k == 0 { b"m" } else { b"another" };
            let (state, reply) = {
                let approval = common::approve(&party, b"", message);
                party.open_w(&request, &approval)
            }
            .unwrap();
            states.push(state);
            replies.push(reply);
        }
        let listed = requested.list_openers(&replies);
        assert_eq!(listed.is_ok(), same);
        let _ = (dealt, table);
    }
}

#[test]
fn an_opener_needs_the_gate_value_on_its_own_message() {
    let reply = |k: usize, message: &[u8]| {
        let (parties, batch) = prepare();
        let request = batch.request(&[0], b"", b"m").unwrap().1;
        let party = parties.into_iter().nth(k).unwrap();
        let approval = common::approve(&party, b"", message);
        party.open_w(&request, &approval).unwrap().1
    };
    let (first, second, other) = (reply(0, b"m"), reply(1, b"m"), reply(1, b"another"));
    for (gate, opens) in [(&second, true), (&other, false)] {
        let joined = [&second[..48], &gate[48..]].concat();
        let requested = prepare().1.request(&[0], b"", b"m").unwrap().0;
        assert_eq!(requested.list_openers(&[first.clone(), joined]).is_ok(), opens);
    }
}

#[test]
fn malformed_input_never_panics() {
    let (dealt, table) = key();
    let (_, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    for length in [0, 1, 63, 65, 200] {
        let bytes = vec![0xff; length];
        assert!(party::start(&dealt.shares[0], table, &bytes, &[0; 48]).is_err());
        let (state, _) = party::start(&dealt.shares[0], table, &task, &[0; 48]).unwrap();
        assert_eq!(state.open_coin(&bytes).err(), Some(Abort::Malformed));
    }
    let (parties, _) = prepare();
    for bytes in [vec![], vec![0; 63], vec![0; 64], vec![0; 70]] {
        let party = prepare().0.into_iter().next().unwrap();
        assert!(
            {
                let approval = common::approve(&party, b"", b"m");
                party.open_w(&bytes, &approval)
            }
            .is_err()
        );
    }
    drop(parties);
}

/// A key of this test's own, so that no other test reads the cells that its engine records. With zero_lock, its lock
/// keys are all zero, so that its lock fails open.
fn own_key(zero_lock: bool) -> (Dealt, Table<Clear>) {
    let seed = fixed("graupel/cheating key", 0);
    let mut secrets = Secrets::draw(&seed);
    if zero_lock {
        secrets.lock_keys.iter_mut().for_each(|x| *x = 0);
    }
    let dealt = deal_secrets(2, 3, &seed, secrets, &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table)
}

/// For each attempt of one batch that has a pick: whether the gate refused it, and how many values of z are large.
fn verdicts(dealt: &Dealt, table: &Table<Clear>) -> Vec<(bool, usize)> {
    table.engine().cells.lock().unwrap().clear();
    let shares: Vec<_> = SIGNERS.iter().map(|&p| &dealt.shares[p as usize - 1]).collect();
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let (states, replies) = round(shares, &task, |share, task| {
        party::start(share, table, task, &fixed("fresh", share.party() as u64))
    })
    .unwrap();
    let (listed, commitments) = started.list_commitments(&replies).unwrap();
    let (states, replies) = round(states, &commitments, |s, m| s.open_coin(m)).unwrap();
    let (listed, openers) = listed.list_openers(&replies).unwrap();
    let (states, replies) = round(states, &openers, |s, m| s.commit_nonces(table, m)).unwrap();
    let (mut batch, reply) = listed.collect(&replies).unwrap();
    let mut parties: Vec<_> = states.into_iter().map(|s| s.finish(&reply).unwrap()).collect();
    let cells = table.engine().cells.lock().unwrap()[..7].to_vec();
    let (message, mut out) = (b"a message", Vec::new());
    for attempt in 0..7u8 {
        let (requested, request) = batch.request(&[attempt], b"", message).unwrap();
        let (states, replies) = round(parties, &request, |b, r| {
            {
                let approval = common::approve(&b, b"", message);
                b.open_w(r, &approval)
            }
            .map_err(|r| r.abort)
        })
        .unwrap();
        let (picked, openers) = requested.list_openers(&replies).unwrap();
        let (states, replies) = round(states, &openers, |s, m| s.share_statistic(table, m)).unwrap();
        let (returned, values) = picked.return_v(&replies).unwrap();
        let (states, replies) = round(states, &values, |s, m| s.respond(table, m)).unwrap();
        for z in returned.responses(&replies).unwrap() {
            let v = wire::read(&values, 1, P4).unwrap()[0];
            out.push((refused_cells(v)[cells[attempt as usize]], large(&z)));
        }
        let (next, _) = returned.finish(&replies).unwrap();
        (batch, parties) = (next, states);
    }
    out
}

#[test]
fn the_lock_rests_on_its_keys() {
    // With its keys, the lock of each refused attempt stays shut and that of each passed one opens.
    let (dealt, table) = own_key(false);
    let with_keys = verdicts(&dealt, &table);
    assert!(with_keys.iter().any(|v| v.0) && with_keys.iter().any(|v| !v.0));
    assert!(with_keys.iter().all(|&(refused, large)| if refused { large > 1_000 } else { large == 0 }));
    // With zero lock keys, the lock of a refused attempt opens too: the control that shows what the keys do.
    let (dealt, table) = own_key(true);
    let without = verdicts(&dealt, &table);
    assert!(without.iter().any(|v| v.0));
    assert!(without.iter().all(|&(_, large)| large == 0));
}

#[test]
fn an_approval_of_other_signers_is_refused() {
    // The caller approved the key with other signers, or another key: the party refuses and keeps its batch.
    let (dealt, _) = key();
    for (signers, key, expected) in [
        (SIGNERS.to_vec(), dealt.group.id(), None),
        (vec![1, 2], dealt.group.id(), Some(Abort::NotApproved)),
        (SIGNERS.to_vec(), [7; 64], Some(Abort::NotApproved)),
    ] {
        let (parties, batch) = prepare();
        let request = batch.request(&[0], b"", b"m").unwrap().1;
        let party = parties.into_iter().next().unwrap();
        let approval = graupel::party::Approval::message(&key, &signers, b"", b"m").unwrap();
        assert_eq!(party.open_w(&request, &approval).err().map(|r| r.abort), expected);
    }
}

#[test]
fn a_spent_batch_says_so_and_the_coordinator_keeps_its_batch() {
    let (parties, batch) = prepare();
    assert_eq!(batch.refusal(&[0, 6], b""), None);
    assert_eq!(batch.refusal(&[7], b""), Some(Abort::Malformed));
    assert_eq!(batch.refusal(&[0], &[0; 256]), Some(Abort::Malformed));
    let (requested, first) = batch.request(&[0, 1, 2], b"", b"m").unwrap();
    let batch = requested.abandon();
    assert_eq!(batch.refusal(&[2], b""), Some(Abort::AttemptUsed));
    let rest = batch.request(&[3, 4, 5, 6], b"", b"m").unwrap().1;
    let mut party = parties.into_iter().next().unwrap();
    for (request, spent) in [(first, false), (rest, true)] {
        let approval = common::approve(&party, b"", b"m");
        party = party.open_w(&request, &approval).unwrap().0.abandon();
        assert_eq!(party.spent(), spent);
    }
}

/// Preprocessing, with a change to the task, to the reply of one round to the first signer, or to the table.
#[derive(Clone, Copy)]
enum Change {
    None,
    /// The task's bytes.
    Task(fn(&mut Vec<u8>)),
    /// The reply of round 3 (openers), of the last delivery, as the first signer sees it.
    Openers(fn(&mut Vec<u8>)),
    Delivery(fn(&mut Vec<u8>)),
}

fn preprocess(table: &Table<Clear>, change: Change) -> Result<Vec<Batch<Clear>>, Abort> {
    let (dealt, _) = key();
    let shares: Vec<_> = SIGNERS.iter().map(|&p| &dealt.shares[p as usize - 1]).collect();
    let (started, mut task) = coordinator::start(&dealt.group, 1, &SIGNERS)?;
    if let Change::Task(f) = change {
        f(&mut task);
    }
    let (states, replies) = round(shares, &task, |share, task| {
        party::start(share, table, task, &fixed("fresh", share.party() as u64))
    })?;
    let (listed, commitments) = started.list_commitments(&replies)?;
    let (states, replies) = round(states, &commitments, |s, m| s.open_coin(m))?;
    let (listed, openers) = listed.list_openers(&replies)?;
    let mut first = true;
    let (states, replies) = round(states, &openers, |s, m| {
        let mut m = m.to_vec();
        if let (Change::Openers(f), true) = (change, first) {
            f(&mut m);
        }
        first = false;
        s.commit_nonces(table, &m)
    })?;
    let (_, reply) = listed.collect(&replies)?;
    let mut out = Vec::new();
    for (k, state) in states.into_iter().enumerate() {
        let mut reply = reply.clone();
        if let (Change::Delivery(f), 0) = (change, k) {
            f(&mut reply);
        }
        out.push(state.finish(&reply)?);
    }
    Ok(out)
}

#[test]
fn each_check_of_preprocessing_refuses_with_a_twin_that_passes() {
    let (dealt, table) = key();
    assert!(preprocess(table, Change::None).is_ok());
    // C0: a table that the key does not name.
    let other =
        deal_with(2, 3, &fixed("graupel/other key", 0), &mut |s, t| t.extend_from_slice(&clear::part(s)));
    let other = Table::load_with(&other.table, Clear::load).unwrap();
    assert_eq!(preprocess(&other, Change::None).err(), Some(Abort::WrongTable));
    // C1: another key, too few signers, too many blocks, or a party outside the list.
    let tasks: [fn(&mut Vec<u8>); 4] = [
        |t| t[0] ^= 1,
        |t| {
            t.pop();
        },
        |t| t[64] = 9,
        |t| t[66] = 2,
    ];
    for f in tasks {
        assert_eq!(preprocess(table, Change::Task(f)).err(), Some(Abort::BadTask));
    }
    // C1 again, at one party alone: a task with T - 1 signers, all of which the party could serve. The twin lists T.
    let (_, full) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    assert!(party::start(&dealt.shares[0], table, &full, &[0; 48]).is_ok());
    let short = [&full[..65], &[1]].concat();
    assert_eq!(party::start(&dealt.shares[0], table, &short, &[0; 48]).err(), Some(Abort::BadTask));
    // And lists that repeat a signer, fall, or leave 1 to N.
    for list in [&[1, 1][..], &[1, 3, 1], &[1, 2, 2], &[1, 3, 2], &[3, 1], &[0, 1], &[1, 4]] {
        let task = [&full[..65], list].concat();
        assert_eq!(party::start(&dealt.shares[0], table, &task, &[0; 48]).err(), Some(Abort::BadTask));
    }
    // C3: the first signer's own opener changed in the list, or another's.
    assert_eq!(preprocess(table, Change::Openers(|m| m[0] ^= 1)).err(), Some(Abort::OwnEntryChanged));
    assert_eq!(preprocess(table, Change::Openers(|m| m[48] ^= 1)).err(), Some(Abort::BadOpening));
    // C4: a block whose certified noise is too large.
    let loose = Table::load_with(&dealt.table, |r| Clear::load(r).map(|c| c.loose(1e9))).unwrap();
    assert_eq!(preprocess(&loose, Change::None).err(), Some(Abort::NoiseTooLarge));
    // C6: the first signer's own commitment changed in the last delivery.
    assert_eq!(preprocess(table, Change::Delivery(|r| r[0] ^= 1)).err(), Some(Abort::OwnEntryChanged));
}

#[test]
fn each_check_of_a_session_refuses_with_a_twin_that_passes() {
    let (_, table) = key();
    // C7: a context of 256 bytes; the twin has 255.
    for (length, expected) in [(255, None), (256, Some(Abort::Malformed))] {
        assert_eq!(
            graupel::party::Approval::message(&[0; 64], &SIGNERS, &vec![0; length], b"m").err(),
            expected
        );
    }
    // C8: lists that are empty, out of range, falling or repeated; the twin asks for attempt 6.
    for (list, expected) in [
        (vec![6], None),
        (vec![], Some(Abort::Malformed)),
        (vec![7], Some(Abort::Malformed)),
        (vec![3, 2], Some(Abort::Malformed)),
        (vec![1, 1], Some(Abort::Malformed)),
        (vec![0, 1, 1], Some(Abort::Malformed)),
        (vec![0, 2, 1], Some(Abort::Malformed)),
    ] {
        let (parties, batch) = prepare();
        let mut request = batch.request(&[0], b"", b"m").unwrap().1;
        request.truncate(64);
        request.extend_from_slice(&list);
        let party = parties.into_iter().next().unwrap();
        let approval = common::approve(&party, b"", b"m");
        assert_eq!(party.open_w(&request, &approval).err().map(|r| r.abort), expected);
    }
    // C9: the own opener, or another's, changed in the list of R2. The twins return v' = 0 and p^4 - 1.
    for case in 0..4 {
        let (parties, batch) = prepare();
        let (requested, request) = batch.request(&[0], b"", b"m").unwrap();
        let (states, replies) = round(parties, &request, |b, r| {
            let approval = common::approve(&b, b"", b"m");
            b.open_w(r, &approval).map_err(|r| r.abort)
        })
        .unwrap();
        let (picked, mut openers) = requested.list_openers(&replies).unwrap();
        match case {
            1 => openers[0] ^= 1,
            2 => openers[48] ^= 1,
            _ => {}
        }
        let first = states.into_iter().next().unwrap();
        let shared = first.share_statistic(table, &openers);
        match case {
            1 => assert_eq!(shared.err(), Some(Abort::OwnEntryChanged)),
            2 => assert_eq!(shared.err(), Some(Abort::BadOpening)),
            _ => {
                let (state, reply) = shared.unwrap();
                if reply.is_empty() {
                    continue;
                }
                let mut values = Vec::new();
                wire::write(&mut values, &[if case == 3 { P4 - 1 } else { 0 }], P4);
                assert!(state.respond(table, &values).is_ok());
                let _ = picked;
            }
        }
    }
}

#[test]
fn a_returned_value_out_of_range_is_refused() {
    // C10: the returned v' must lie below p^4; its bytes can hold p^4 itself. The twin returns p^4 - 1.
    let (_, table) = key();
    for (value, expected) in [(P4 - 1, None), (P4, Some(Abort::Malformed))] {
        let (parties, batch) = prepare();
        let (requested, request) = batch.request(&[0], b"", b"m").unwrap();
        let (states, replies) = round(parties, &request, |b, r| {
            let approval = common::approve(&b, b"", b"m");
            b.open_w(r, &approval).map_err(|r| r.abort)
        })
        .unwrap();
        let (_, openers) = requested.list_openers(&replies).unwrap();
        let (state, reply) = states.into_iter().next().unwrap().share_statistic(table, &openers).unwrap();
        assert!(!reply.is_empty(), "attempt 0 has a pick");
        let mut values = Vec::new();
        wire::write(&mut values, &[value], 1 << 40);
        values.truncate(5);
        assert_eq!(state.respond(table, &values).err(), expected);
    }
}

/// The signatures of one batch at 2 of 4 with all four signing, where signers 2 and 3 may run a build whose lock
/// products differ by one. Their weighted shares sum to -2 times the opening key, so the difference itself is small.
fn signatures_with(unequal: bool) -> usize {
    let dealt = deal_with(2, 4, &fixed("graupel/unequal builds", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let exact = Table::load_with(&dealt.table, Clear::load).unwrap();
    let other = Table::load_with(&dealt.table, |r| Clear::load(r).map(Clear::skewed)).unwrap();
    let (signers, message) = ([1, 2, 3, 4], b"a message");
    let (started, task) = coordinator::start(&dealt.group, 1, &signers).unwrap();
    let (states, replies) = round(dealt.shares.iter().collect(), &task, |share, task| {
        party::start(share, &exact, task, &fixed("fresh", share.party() as u64))
    })
    .unwrap();
    let (listed, commitments) = started.list_commitments(&replies).unwrap();
    let (states, replies) = round(states, &commitments, |s, m| s.open_coin(m)).unwrap();
    let (listed, openers) = listed.list_openers(&replies).unwrap();
    let (states, replies) = round(states, &openers, |s, m| s.commit_nonces(&exact, m)).unwrap();
    let (mut batch, reply) = listed.collect(&replies).unwrap();
    let mut parties: Vec<_> = states.into_iter().map(|s| s.finish(&reply).unwrap()).collect();
    let mut signed = 0;
    for attempt in 0..7u8 {
        let (requested, request) = batch.request(&[attempt], b"", message).unwrap();
        let (states, replies) = round(parties, &request, |b, r| {
            let approval = common::approve(&b, b"", message);
            b.open_w(r, &approval).map_err(|r| r.abort)
        })
        .unwrap();
        let (picked, openers) = requested.list_openers(&replies).unwrap();
        let (states, replies) = round(states, &openers, |s, m| s.share_statistic(&exact, m)).unwrap();
        let (returned, values) = picked.return_v(&replies).unwrap();
        let mut place = 0;
        let (states, replies) = round(states, &values, |s, m| {
            place += 1;
            s.respond(if unequal && (place == 2 || place == 3) { &other } else { &exact }, m)
        })
        .unwrap();
        let (next, signatures) = returned.finish(&replies).unwrap();
        signed += signatures.len();
        (batch, parties) = (next, states);
    }
    signed
}

#[test]
fn unequal_lock_products_keep_the_lock_shut() {
    // The pads read the products, so they cancel only among equal builds. Pads on the statistic alone would cancel
    // here, the batch would sign, and the sum of the locks would show a multiple of the opening key.
    assert!(signatures_with(false) > 0);
    assert_eq!(signatures_with(true), 0);
}
