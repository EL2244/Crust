//! After a signature the coordinator asks for the same attempt again, on a second approved message. No signer is
//! corrupt, and the engine is the one in the clear. The variants drop the test on used attempts, alone and with the
//! wipes of an attempt's opener and share of the nonce. A wipe empties its vector, so a later read of it panics.
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use attacks_graupel::{forges, report};
use common::clear::{self, Clear};
use graupel::coordinator;
use graupel::dealer::{Dealt, deal_with};
use graupel::party::Batch;
use graupel::table::Table;
use harness::Meter;
use harness::seed::{Seeds, fixed};
use resets::algebra::from_signatures;
use std::panic::{AssertUnwindSafe, catch_unwind};

/// A batch on fixed seeds. A second call serves only to give the coordinator its public state again.
fn prepare(dealt: &Dealt, table: &Table<Clear>) -> common::Prepared<Clear> {
    common::prepare(&mut Meter::new(3), dealt, table, &[1, 2], 1, Seeds::Fixed("mark"), 0).unwrap()
}

/// One step at each party. A refusal or a panic sends nothing.
fn each<S, T>(
    round: &str,
    states: Vec<S>,
    step: impl Fn(S) -> Result<T, graupel::Abort>,
) -> Result<Vec<T>, String> {
    let run = |s| match catch_unwind(AssertUnwindSafe(|| step(s))) {
        Ok(result) => result.map_err(|abort| format!("{round} refuses: {abort:?}")),
        Err(_) => Err(format!("{round} panics and sends nothing")),
    };
    states.into_iter().map(run).collect()
}

type Signed = (Vec<Batch<Clear>>, Option<Vec<u8>>);

fn session(
    table: &Table<Clear>,
    parties: Vec<Batch<Clear>>,
    coordinator: coordinator::Batch,
    attempt: u8,
    message: &[u8],
) -> Result<Signed, String> {
    let (requested, request) = coordinator.request(&[attempt], b"", message).unwrap();
    let open = |b: Batch<Clear>| {
        let approval = common::approve(&b, b"", message);
        b.open_w(&request, &approval).map_err(|r| r.abort)
    };
    let (states, replies): (Vec<_>, Vec<_>) = each("R1", parties, open)?.into_iter().unzip();
    let (picked, openers) = requested.list_openers(&replies).unwrap();
    let (states, shares): (Vec<_>, Vec<_>) =
        each("R2", states, |s| s.share_statistic(table, &openers))?.into_iter().unzip();
    let (returned, values) = picked.return_v(&shares).unwrap();
    let (parties, responses): (Vec<_>, Vec<_>) =
        each("v opens on this challenge, then R3", states, |s| s.respond(table, &values))?
            .into_iter()
            .unzip();
    Ok((parties, returned.finish(&responses).unwrap().1.pop()))
}

#[test]
fn a_used_attempt_is_asked_for_again() {
    let dealt = deal_with(2, 3, &fixed("mark", 0), &mut |s, table| table.extend_from_slice(&clear::part(s)));
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let again = |attempt| {
        let (first, kept) = (prepare(&dealt, &table), prepare(&dealt, &table).coordinator);
        let (parties, one) = session(&table, first.parties, first.coordinator, attempt, b"one").unwrap();
        let one = one?;
        Some(match session(&table, parties, kept, attempt, b"two") {
            Ok((_, two)) => match from_signatures(&one, &two?) {
                Some(s1) if forges(&dealt.group.public_key, &s1) => {
                    "two signatures give s1, and a forgery passes".into()
                }
                _ => "no key".into(),
            },
            Err(stop) => stop,
        })
    };
    report("a second request for a used attempt", (0..6).find_map(again).unwrap(), "R1 refuses: AttemptUsed");
}
