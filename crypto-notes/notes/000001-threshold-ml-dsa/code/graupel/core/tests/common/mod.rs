//! What the tests and the benchmark share: runs of batches and sessions, with every message carried by the meter.
#![allow(dead_code)]
pub mod clear;
pub mod memo;

use graupel::Abort;
use graupel::coordinator;
use graupel::dealer::Dealt;
use graupel::engine::Engine;
use graupel::party::{self, Batch};
use graupel::table::Table;
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use harness::stock::assert_verifies;

/// The ids of the meter, which counts parties from 0, for party numbers from 1.
fn ids(signers: &[u8]) -> Vec<usize> {
    signers.iter().map(|&p| p as usize - 1).collect()
}

fn fail<T>(step: &str, replies: Result<T, (usize, Silence<Abort>)>) -> Result<T, String> {
    replies.map_err(|(at, why)| format!("{step}: party at {at}: {why:?}"))
}

/// An approval that a test forms from the batch's own key and signers. A real caller forms it from what it chose.
pub fn approve<E: Engine>(batch: &Batch<E>, context: &[u8], message: &[u8]) -> graupel::party::Approval {
    graupel::party::Approval::message(batch.key(), batch.signers(), context, message)
        .expect("a short context")
}

/// A prepared batch at each signer and at the coordinator.
pub struct Prepared<E: Engine> {
    pub parties: Vec<Batch<E>>,
    pub coordinator: coordinator::Batch,
}

/// Prepares one batch of this many blocks on these signers.
pub fn prepare<E: Engine + Sync>(
    meter: &mut Meter,
    dealt: &Dealt,
    table: &Table<E>,
    signers: &[u8],
    blocks: u8,
    seeds: Seeds,
    counter: u64,
) -> Result<Prepared<E>, String>
where
    E::Block: Send,
    E::Attempt: Send + Sync,
{
    let ids = ids(signers);
    meter.begin(Phase::Offline);
    let (started, task) = meter
        .coordinator(|| coordinator::start(&dealt.group, blocks, signers))
        .map_err(|e| format!("{e:?}"))?;
    let shares: Vec<_> = ids.iter().map(|&i| &dealt.shares[i]).collect();
    let moves = meter.round_by_value(&ids, shares, To::All(&task), |i, share, task| {
        party::start(share, table, task, &seeds.get("batch", i, counter))
    });
    let (states, replies): (Vec<_>, Vec<_>) = fail("round 1", all(moves))?.into_iter().unzip();
    let (listed, commitments) =
        meter.coordinator(|| started.list_commitments(&replies)).map_err(|e| format!("{e:?}"))?;
    let moves =
        meter.round_by_value(&ids, states, To::All(&commitments), |_, state, reply| state.open_coin(reply));
    let (states, replies): (Vec<_>, Vec<_>) = fail("round 2", all(moves))?.into_iter().unzip();
    let (listed, openers) =
        meter.coordinator(|| listed.list_openers(&replies)).map_err(|e| format!("{e:?}"))?;
    let moves = meter
        .round_by_value(&ids, states, To::All(&openers), |_, state, reply| state.commit_nonces(table, reply));
    let (states, replies): (Vec<_>, Vec<_>) = fail("round 3", all(moves))?.into_iter().unzip();
    let (coordinator, reply) =
        meter.coordinator(|| listed.collect(&replies)).map_err(|e| format!("{e:?}"))?;
    let done = meter.deliver_by_value(&ids, states, To::All(&reply), |_, state, reply| state.finish(reply));
    Ok(Prepared { parties: fail("delivery", all(done))?, coordinator })
}

/// One session on one attempt. Gives the batches back with the signature, if the attempt passed.
pub fn session<E: Engine + Sync>(
    meter: &mut Meter,
    table: &Table<E>,
    signers: &[u8],
    prepared: Prepared<E>,
    attempt: u8,
    message: &[u8],
) -> Result<(Prepared<E>, Option<Vec<u8>>), String>
where
    E::Attempt: Send + Sync,
{
    let request = |batch: coordinator::Batch| batch.request(&[attempt], b"", message);
    session_on(meter, table, signers, prepared, request, &|_, batch: &Batch<E>| {
        Ok(approve(batch, b"", message))
    })
}

/// The approval that a party's caller gives, by the party's number less one.
pub type Approve<'a, E> = dyn Fn(usize, &Batch<E>) -> Result<graupel::party::Approval, Abort> + Sync + 'a;

/// One session with a request and approvals of the caller's choice.
pub fn session_on<E: Engine + Sync>(
    meter: &mut Meter,
    table: &Table<E>,
    signers: &[u8],
    prepared: Prepared<E>,
    request: impl FnOnce(coordinator::Batch) -> Result<(coordinator::Requested, Vec<u8>), Abort>,
    approve: &Approve<E>,
) -> Result<(Prepared<E>, Option<Vec<u8>>), String>
where
    E::Attempt: Send + Sync,
{
    let ids = ids(signers);
    meter.begin(Phase::Online);
    let (requested, request) =
        meter.coordinator(|| request(prepared.coordinator)).map_err(|e| format!("{e:?}"))?;
    let moves = meter.round_by_value(&ids, prepared.parties, To::All(&request), |i, batch, request| {
        let approval = approve(i, &batch)?;
        batch.open_w(request, &approval).map_err(|r| r.abort)
    });
    let (states, replies): (Vec<_>, Vec<_>) = fail("online round 1", all(moves))?.into_iter().unzip();
    let (picked, openers) =
        meter.coordinator(|| requested.list_openers(&replies)).map_err(|e| format!("{e:?}"))?;
    let moves = meter.round_by_value(&ids, states, To::All(&openers), |_, state, reply| {
        state.share_statistic(table, reply)
    });
    let (states, replies): (Vec<_>, Vec<_>) = fail("online round 2", all(moves))?.into_iter().unzip();
    let (returned, values) = meter.coordinator(|| picked.return_v(&replies)).map_err(|e| format!("{e:?}"))?;
    *LAST_V.lock().unwrap() =
        graupel::session::read_values(&values, values.len() / 5).map_err(|e| format!("{e:?}"))?;
    let moves =
        meter.round_by_value(&ids, states, To::All(&values), |_, state, reply| state.respond(table, reply));
    let (parties, replies): (Vec<_>, Vec<_>) = fail("online round 3", all(moves))?.into_iter().unzip();
    // The outcome's cause is read outside the meter, as no party or coordinator needs it.
    let responses = returned.responses(&replies).map_err(|e| format!("{e:?}"))?;
    let (coordinator, signatures) =
        meter.coordinator(|| returned.finish(&replies)).map_err(|e| format!("{e:?}"))?;
    meter.attempts(1, signatures.len() as u64);
    let outcome = match (responses.first(), signatures.is_empty()) {
        (None, _) => Outcome::NoPick,
        (Some(_), false) => Outcome::Signed,
        (Some(z), true) if large(z) > 1_000 => Outcome::LockShut,
        (Some(_), true) => Outcome::OutOfBounds,
    };
    OUTCOMES.lock().unwrap()[outcome as usize] += 1;
    Ok((Prepared { parties, coordinator }, signatures.into_iter().next()))
}

/// How an attempt ended: with a signature, with no pick, with a lock that stayed shut (the gate refused, or the lock
/// failed), or with z open but the signature's bounds or hints out of range.
#[derive(Clone, Copy, Debug)]
pub enum Outcome {
    Signed,
    NoPick,
    LockShut,
    OutOfBounds,
}

/// The values v' that the coordinator returned in the last session, one for each live attempt.
pub static LAST_V: std::sync::Mutex<Vec<u64>> = std::sync::Mutex::new(Vec::new());

/// The count of each outcome in this process.
pub static OUTCOMES: std::sync::Mutex<[u64; 4]> = std::sync::Mutex::new([0; 4]);

/// The values of z of size gamma1 - beta or more, which a true z never has and a uniform one mostly has.
pub fn large(z: &[i64]) -> usize {
    z.iter().filter(|&&x| x.abs() >= (1 << 19) - 196).count()
}

/// Signs at least this many messages on whole batches of one block, one attempt a session, and checks each signature
/// with the stock verifiers. Each batch runs to its last attempt, so that the counts cover whole batches.
pub fn run<E: Engine + Sync>(
    meter: &mut Meter,
    dealt: &Dealt,
    table: &Table<E>,
    signers: &[u8],
    signatures: u64,
    seeds: Seeds,
) -> Result<Vec<Vec<u8>>, String>
where
    E::Block: Send,
    E::Attempt: Send + Sync,
{
    let (mut out, mut batches) = (Vec::new(), 0);
    while (out.len() as u64) < signatures {
        // About half of all attempts pass, so honest runs stay far below this cap.
        if batches == 8 + signatures {
            return Err("too few signatures".into());
        }
        let mut prepared = prepare(meter, dealt, table, signers, 1, seeds, batches)?;
        batches += 1;
        for attempt in 0..graupel_fhe::ATTEMPTS as u8 {
            let message = format!("message {}", out.len());
            let (next, signature) = session(meter, table, signers, prepared, attempt, message.as_bytes())?;
            prepared = next;
            if let Some(signature) = signature {
                assert_verifies(&dealt.group.public_key, b"", message.as_bytes(), &signature);
                meter.signed();
                out.push(signature);
            }
        }
    }
    Ok(out)
}
