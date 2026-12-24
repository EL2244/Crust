//! A batch comes back from a session with no secret of a used attempt, and with no fresh bytes, coin key, pair key or
//! weighted share once no attempt is left.
mod common;
#[path = "common/live.rs"]
mod live;

use common::clear::{self, Clear};
use graupel::dealer::{Dealt, deal_with};
use graupel::engine::{Engine, NONCE, public_vectors};
use graupel::fips::{LEN_L, Q};
use graupel::party::{self, Batch};
use graupel::sampler::{self, DITHER_Y, round_noisily};
use graupel::session::Task;
use graupel::sharing::Weighted;
use graupel::table::Table;
use graupel::{Abort, coordinator, hash};
use harness::seed::fixed;
use live::{Live, in_live_heap, in_live_or_freed_heap};

#[global_allocator]
static LIVE: Live = Live;

/// The call that ends a session.
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    AbandonAfterR1,
    AbandonAfterR2,
    Respond,
}

/// One batch by parties 1 and 3.
fn prepared(
    dealt: &Dealt,
    table: &Table<Clear>,
    fresh: &[[u8; 48]],
) -> (coordinator::Batch, Vec<Batch<Clear>>) {
    let (started, task) = coordinator::start(&dealt.group, 1, &[1, 3]).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        (0..2).map(|i| party::start(&dealt.shares[2 * i], table, &task, &fresh[i]).unwrap()).unzip();
    let (listed, reply) = started.list_commitments(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.open_coin(&reply).unwrap()).unzip();
    let (listed, reply) = listed.list_openers(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.commit_nonces(table, &reply).unwrap()).unzip();
    let (batch, reply) = listed.collect(&replies).unwrap();
    (batch, states.into_iter().map(|s| s.finish(&reply).unwrap()).collect())
}

/// The same, with one session for each list of attempts. The last one ends as named.
fn batch(
    dealt: &Dealt,
    table: &Table<Clear>,
    fresh: &[[u8; 48]],
    lists: &[&[u8]],
    end: End,
) -> Vec<Batch<Clear>> {
    let (mut batch, mut parties) = prepared(dealt, table, fresh);
    let approval = common::approve(&parties[0], b"", b"m");
    for (k, list) in lists.iter().enumerate() {
        let end = if k + 1 == lists.len() { end } else { End::Respond };
        let (requested, request) = batch.request(list, b"", b"m").unwrap();
        let (states, replies): (Vec<_>, Vec<_>) =
            parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
        if end == End::AbandonAfterR1 {
            return states.into_iter().map(|s| s.abandon()).collect();
        }
        let (picked, reply) = requested.list_openers(&replies).unwrap();
        let (states, replies): (Vec<_>, Vec<_>) =
            states.into_iter().map(|s| s.share_statistic(table, &reply).unwrap()).unzip();
        if end == End::AbandonAfterR2 {
            return states.into_iter().map(|s| s.abandon()).collect();
        }
        let (returned, reply) = picked.return_v(&replies).unwrap();
        let (back, replies): (Vec<_>, Vec<_>) =
            states.into_iter().map(|s| s.respond(table, &reply).unwrap()).unzip();
        (parties, batch) = (back, returned.finish(&replies).unwrap().0);
    }
    parties
}

fn key() -> (Dealt, Table<Clear>, [[u8; 48]; 2]) {
    let dealt = deal_with(2, 3, &fixed("graupel/spent key", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    (dealt, table, [fixed("fresh", 1), fixed("fresh", 3)])
}

/// The first bytes of party 3's share of y and its opener in each attempt, formed as the party forms them.
fn secrets_of_attempts(dealt: &Dealt, table: &Table<Clear>, fresh: &[[u8; 48]]) -> Vec<Vec<u8>> {
    let (started, task) = coordinator::start(&dealt.group, 1, &[1, 3]).unwrap();
    let start = |i: usize| party::start(&dealt.shares[2 * i], table, &task, &fresh[i]).unwrap();
    let (listed, commitments) = started.list_commitments(&[start(0).1, start(1).1]).unwrap();
    let open = |i: usize| start(i).0.open_coin(&commitments).unwrap();
    let openers = listed.list_openers(&[open(0).1, open(1).1]).unwrap().1;
    let id: [u8; 64] = open(1).0.commit_nonces(table, &openers).unwrap().1[..64].try_into().unwrap();
    let coin = Task::decode(&dealt.group, &task).unwrap().coin(&commitments, &openers).unwrap();
    let block = table.engine().evaluate(&public_vectors(&hash::block_id(&coin, 0)));
    let (share, mut out) = (&dealt.shares[2], Vec::new());
    let weighted = Weighted::new(table.ring(), share.share(), &[1, 3], 3);
    let x = table.engine().nonce_shares(&block, weighted.slots(), weighted.first());
    for k in 0..7 {
        let draw = |purpose: &[u8], length| {
            hash::draw(share.coin_key(), 3, &fresh[1], purpose, k, &id, None, length)
        };
        let y =
            round_noisily(&draw(b"y", sampler::BYTES * LEN_L), DITHER_Y, &x[k * NONCE..k * NONCE + LEN_L], Q);
        out.push(y[..2].iter().flat_map(|y| y.to_le_bytes()).collect());
        out.push(draw(b"opener", 48).to_vec());
    }
    out
}

#[test]
fn a_batch_holds_no_secret_of_a_used_attempt() {
    let (dealt, table, fresh) = key();
    let secrets = secrets_of_attempts(&dealt, &table, &fresh);
    let values: [&[u8]; 14] = std::array::from_fn(|k| &secrets[k][..]);
    for end in [End::AbandonAfterR1, End::AbandonAfterR2, End::Respond] {
        // The unused attempts are the control.
        for (last, unused) in [(&[2, 4][..], &[3, 5, 6][..]), (&[2, 3, 4, 5, 6], &[])] {
            let found = in_live_heap(values, || batch(&dealt, &table, &fresh, &[&[0, 1], last], end)).0;
            assert_eq!(found, std::array::from_fn(|k| unused.contains(&(k / 2)) as u32), "{end:?}");
        }
    }
}

/// On this message no offset of attempt 3 gives a challenge that passes the filters. About one message in 2^27 does so
/// for a given attempt, and a search over decimal numbers found this one.
const NO_PICK: &[u8] = b"13601724";

#[test]
fn an_attempt_with_no_pick_is_erased_at_once() {
    let (dealt, table, fresh) = key();
    let secrets = secrets_of_attempts(&dealt, &table, &fresh);
    let values: [&[u8]; 14] = std::array::from_fn(|k| &secrets[k][..]);
    // The twin has a pick on both attempts, and keeps both until its last round.
    for (message, live) in [(NO_PICK, 1), (b"m", 2)] {
        let second_round = || {
            let (batch, parties) = prepared(&dealt, &table, &fresh);
            let approval = common::approve(&parties[0], b"", message);
            let (requested, request) = batch.request(&[3, 4], b"", message).unwrap();
            let (states, replies): (Vec<_>, Vec<_>) =
                parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
            let reply = requested.list_openers(&replies).unwrap().1;
            let share = |s: party::WOpened<Clear>| s.share_statistic(&table, &reply).unwrap();
            states.into_iter().map(share).collect::<Vec<_>>()
        };
        let (found, states) = in_live_heap(values, second_round);
        assert!(states.iter().all(|(_, shares)| shares.len() == 6 * live));
        assert_eq!(found, std::array::from_fn(|k| (k / 2 != 3 || live == 2) as u32));
    }
}

#[test]
fn a_batch_holds_its_secrets_until_no_attempt_is_left() {
    let (dealt, table, fresh) = key();
    let share = &dealt.shares[2];
    let weighted = Weighted::new(table.ring(), share.share(), &[1, 3], 3);
    let word = |at: usize| -> Vec<u8> {
        weighted.slots()[at..at + 4].iter().flat_map(|x| x.to_le_bytes()).collect()
    };
    let (first, last) = (word(0), word(weighted.slots().len() - 4));
    // Party 3's values, each at its start and its end. Party 1 holds the pair key too.
    let (coin, pair) = (share.coin_key(), share.pair_keys());
    let values = [&fresh[1][..], &fresh[1][32..], &coin[..], &coin[16..], pair, &pair[16..], &first, &last];
    // The control of the search in freed blocks.
    assert_eq!(in_live_or_freed_heap([pair], || drop(std::hint::black_box(pair.to_vec()))).0, [1]);
    for end in [End::AbandonAfterR1, End::AbandonAfterR2, End::Respond] {
        let run = |lists: [&[u8]; 2]| in_live_heap(values, || batch(&dealt, &table, &fresh, &lists, end));
        // The controls: with one attempt left, each value is found.
        for lists in [[&[1, 2][..], &[3, 4, 5, 6]], [&[0, 1], &[2, 3, 4, 6]], [&[0, 1], &[2, 3, 4, 5]]] {
            let (found, parties) = run(lists);
            assert_eq!(found, [1, 1, 1, 1, 2, 2, 1, 1], "{end:?}");
            assert!(parties.iter().all(|p| !p.spent()));
        }
        assert_eq!(run([&[5, 6], &[0, 1, 2, 3, 4]]).0, [0; 8], "{end:?}");
        let work = || batch(&dealt, &table, &fresh, &[&[0, 1], &[2, 3, 4, 5, 6]], end);
        let (found, parties) = in_live_or_freed_heap(values, work);
        assert_eq!(found, [0; 8], "{end:?}");
        // What the caller reads stays, and each request is refused as before.
        for mut party in parties {
            assert!(party.spent() && *party.key() == dealt.group.id() && party.signers() == [1, 3]);
            let (id, approval) = (*party.id(), common::approve(&party, b"", b"m"));
            let other = common::approve(&party, b"", b"other");
            let requests = [
                ([&id[..], &[5]].concat(), Abort::AttemptUsed),
                ([&id[..], &[7]].concat(), Abort::Malformed),
                (id.to_vec(), Abort::Malformed),
                (vec![0; 65], Abort::WrongBatch),
            ];
            for (request, abort) in requests {
                for approval in [&approval, &other] {
                    let refused = *party.open_w(&request, approval).err().unwrap();
                    assert_eq!(refused.abort, abort);
                    party = refused.batch;
                }
            }
        }
    }
}
