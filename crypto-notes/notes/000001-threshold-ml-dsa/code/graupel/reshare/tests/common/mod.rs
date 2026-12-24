//! A resharing with every message carried by the meter, for tests and the benchmark. The meter counts the old parties
//! of the key as 0 to N - 1 and the new parties as N to N + N' - 1.
#![allow(dead_code)]
use graupel::Abort;
use graupel::dealer::Dealt;
use graupel::key::{GroupKey, KeyShare};
use graupel::table::Table;
use graupel_reshare::{self as reshare, Committee, Coordinator};
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;

/// What a participant starts from.
enum Start<'a> {
    Old(&'a KeyShare, &'a [u8; 64]),
    New(&'a [u8; 64], u8),
}

enum Greeted {
    Old(Box<reshare::OldGreeted>),
    New(Box<reshare::NewGreeted>),
}

enum Joined {
    Old(Box<reshare::OldJoined>),
    New(Box<reshare::NewJoined>),
}

fn fail<T>(step: &str, replies: Result<T, (usize, Silence<Abort>)>) -> Result<T, String> {
    replies.map_err(|(at, why)| format!("{step}: party at {at}: {why:?}"))
}

fn coordinator<T>(step: &str, result: Result<T, Abort>) -> Result<T, String> {
    result.map_err(|why| format!("{step}: coordinator: {why:?}"))
}

/// Moves the key from these old signers to a new committee. hosts holds the seeds of the ML-KEM keys of the
/// old committee and then of the new one.
pub fn run<E: Sync>(
    meter: &mut Meter,
    dealt: &Dealt,
    table: &Table<E>,
    hosts: &[[u8; 64]],
    signers: &[u8],
    new: &Committee,
    seeds: Seeds,
    counter: u64,
) -> Result<(Vec<KeyShare>, GroupKey), String> {
    let n_old = dealt.group.parties as usize;
    let old = Committee {
        threshold: dealt.group.threshold,
        order: 0,
        keys: hosts[..n_old].iter().map(reshare::kem_public_key).collect(),
    };
    let n = new.keys.len();
    let old_ids: Vec<usize> = signers.iter().map(|&p| p as usize - 1).collect();
    let new_ids: Vec<usize> = (n_old..n_old + n).collect();
    let all_ids: Vec<usize> = old_ids.iter().chain(&new_ids).copied().collect();
    meter.begin(Phase::Reshare);
    let (mut coord, task) =
        meter.coordinator(|| coordinator("request", Coordinator::start(&dealt.group, &old, new, signers)))?;
    let mut starts = Vec::new();
    for &p in signers {
        starts.push(Start::Old(&dealt.shares[p as usize - 1], &hosts[p as usize - 1]));
    }
    for i in 1..=n {
        starts.push(Start::New(&hosts[n_old + i - 1], i as u8));
    }
    let moves = meter.round_by_value(&all_ids, starts, To::All(&task), |id, start, task| match start {
        Start::Old(share, host) => {
            reshare::start_old(share, host, &old, new, task, &seeds.get("reshare", id, counter))
                .map(|(s, m)| (Greeted::Old(Box::new(s)), m))
        }
        Start::New(host, i) => reshare::start_new(
            host,
            &seeds.get("lasting", id, counter),
            i,
            &[],
            &dealt.group,
            table,
            &old,
            new,
            task,
            &seeds.get("reshare", id, counter),
        )
        .map(|(s, m)| (Greeted::New(Box::new(s)), m)),
    });
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 1", all(moves))?.into_iter().unzip();
    let replies = meter.coordinator(|| coordinator("round 1", coord.greetings(&messages)))?;
    let moves = meter.round_by_value(&all_ids, states, To::Each(&replies), |_, state, reply| match state {
        Greeted::Old(s) => s.join(reply).map(|(s, m)| (Joined::Old(Box::new(s)), m)),
        Greeted::New(s) => s.join(reply).map(|(s, m)| (Joined::New(Box::new(s)), m)),
    });
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 2", all(moves))?.into_iter().unzip();
    let replies = meter.coordinator(|| coordinator("round 2", coord.joined(&messages)))?;
    let (mut olds, mut news) = (Vec::new(), Vec::new());
    for state in states {
        match state {
            Joined::Old(s) => olds.push(*s),
            Joined::New(s) => news.push(*s),
        }
    }
    let moves = meter.round_by_value(&old_ids, olds, To::Each(&replies), |_, s, reply| {
        s.deal(table.ring(), reply).map(|m| ((), m))
    });
    let (_, messages): (Vec<_>, Vec<_>) = fail("round 3", all(moves))?.into_iter().unzip();
    let replies = meter.coordinator(|| coordinator("round 3", coord.dealt(&messages)))?;
    let moves =
        meter.round_by_value(&new_ids, news, To::Each(&replies), |_, s, reply| s.add(table.ring(), reply));
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 4", all(moves))?.into_iter().unzip();
    let list = meter.coordinator(|| coordinator("round 4", coord.fresh(&messages)))?;
    let moves = meter.round_by_value(&new_ids, states, To::All(&list), |_, s, reply| s.weigh(reply));
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 5", all(moves))?.into_iter().unzip();
    let replies = meter.coordinator(|| coordinator("round 5", coord.weighed(&messages)))?;
    let moves =
        meter.round_by_value(&new_ids, states, To::Each(&replies), |_, s, reply| s.list(table, reply));
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 6", all(moves))?.into_iter().unzip();
    let (lists, group) = meter.coordinator(|| coordinator("round 6", coord.lists(&messages)))?;
    let moves = meter.round_by_value(&new_ids, states, To::All(&lists), |_, s, reply| {
        s.store(table.ring(), &[], reply).map(|(share, next, tags)| ((share, next), tags.to_vec()))
    });
    let (states, messages): (Vec<_>, Vec<_>) = fail("round 7", all(moves))?.into_iter().unzip();
    let replies = meter.coordinator(|| coordinator("round 7", coord.stored(&messages)))?;
    let done = meter.deliver_by_value(&new_ids, states, To::Each(&replies), |_, (mut share, s), reply| {
        s.finish(&mut share, reply).map(|()| share)
    });
    Ok((fail("delivery", all(done))?, group))
}
