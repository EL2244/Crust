//! Each test on a list reads all its places, and each cause of a refusal is met alone.
mod common;

use common::clear::{self, Clear};
use graupel::Abort::{AttemptUsed, BadOpening, Disagreement, Malformed, OwnEntryChanged};
use graupel::commit::{COMMITMENT, OPENER};
use graupel::dealer::{Dealt, deal_with};
use graupel::key::{GroupKey, KeyShare};
use graupel::session::Task;
use graupel::table::{Table, zero_rows_bind};
use graupel::{coordinator, ext, gate, party, sharing, stored, wire};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use std::sync::OnceLock;

const SIGNERS: [u8; 3] = [1, 2, 3];

fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let dealt = deal_with(2, 3, &fixed("graupel/slips key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        let table = Table::load_with(&dealt.table, Clear::load).unwrap();
        (dealt, table)
    })
}

fn prepared() -> common::Prepared<Clear> {
    let (dealt, table) = key();
    common::prepare(&mut Meter::new(3), dealt, table, &SIGNERS, 1, Seeds::Fixed("graupel/slips"), 0).unwrap()
}

/// The bytes with one more, and with one less.
fn near(bytes: &[u8]) -> [Vec<u8>; 2] {
    [[bytes, &[0]].concat(), bytes[..bytes.len() - 1].to_vec()]
}

#[test]
fn readers_take_one_length_alone() {
    let (dealt, table) = key();
    let (group, record) = (dealt.group.encode(), dealt.shares[0].encode());
    let task = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap().1;
    let task = Task::decode(&dealt.group, &task).unwrap();
    for k in 0..2 {
        assert!(wire::read(&near(&[0; 2])[k], 2, 256).is_err());
        assert!(sharing::read(&near(&[0; 42])[k], 2).is_err());
        assert!(GroupKey::decode(&near(&group)[k]).is_err() && KeyShare::decode(&near(&record)[k]).is_err());
        assert!(!gate::bounds_pass(&near(&[0; gate::BOUND_BYTES])[k]));
        let (commitments, openers) = ([0; 3 * COMMITMENT], [0; 3 * OPENER]);
        assert_eq!(task.coin(&near(&commitments)[k], &openers).err(), Some(Malformed));
        assert_eq!(task.coin(&commitments, &near(&openers)[k]).err(), Some(Malformed));
    }
    assert!(wire::read(&[0; 2], 2, 256).is_ok() && sharing::read(&[0; 42], 2).is_ok());
    assert!(gate::bounds_pass(&[0; gate::BOUND_BYTES]));
    assert!(KeyShare::decode(&group[1..]).is_err());
    assert!(!ext::key_file_holds(&dealt.group.public_key, table.hash(), &[0; 64]));
}

#[test]
fn two_faults_do_not_cancel() {
    let (dealt, table) = key();
    // Two zero pair keys in the record of party 2, and a mark that is neither 0 nor 1.
    let record = dealt.shares[1].encode();
    let (mut zeros, mut mark, keys) = (record.to_vec(), record.to_vec(), record.len() - 137 - 4 * 32);
    zeros[keys..keys + 3 * 32].fill(0);
    *mark.last_mut().unwrap() = 2;
    assert!(KeyShare::decode(&zeros).is_err() && KeyShare::decode(&mark).is_err());
    // A checksum that is false in its first byte, or by one difference in two bytes.
    for places in [&[0][..], &[0, 1]] {
        let mut sealed = stored::seal(&record);
        places.iter().for_each(|k| sealed[record.len() + k] ^= 1);
        assert_eq!(stored::open(&sealed).err(), Some(Malformed));
    }
    // The own entry of a list, changed by one difference in two bytes.
    let (started, task) = coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let start = |share| party::start(share, table, &task, &[7; 48]).unwrap();
    let (mut states, replies): (Vec<_>, Vec<_>) = dealt.shares.iter().map(start).unzip();
    let mut listed = started.list_commitments(&replies).unwrap().1;
    (listed[0], listed[1]) = (listed[0] ^ 1, listed[1] ^ 1);
    assert_eq!(states.remove(0).open_coin(&listed).err(), Some(OwnEntryChanged));
    // Encryptions of zero whose second halves are all zero at the first point.
    let mut rows = table.zero_rows().clone();
    assert!(zero_rows_bind(&rows));
    rows.iter_mut().for_each(|row| row.c1[0] = 0);
    assert!(!zero_rows_bind(&rows));
}

#[test]
fn a_used_attempt_is_refused_at_each_place_of_a_request() {
    let common::Prepared { mut parties, coordinator } = prepared();
    let (requested, first) = coordinator.request(&[1], b"", b"m").unwrap();
    let approval = common::approve(&parties[0], b"", b"m");
    let mut party = parties.remove(0).open_w(&first, &approval).unwrap().0.abandon();
    let batch = requested.abandon();
    for list in [[0, 1], [1, 2]] {
        assert_eq!(batch.refusal(&list, b""), Some(AttemptUsed));
        let refused = party.open_w(&[&first[..64], &list].concat(), &approval).err().unwrap();
        assert_eq!(refused.abort, AttemptUsed);
        party = refused.batch;
    }
    assert_eq!(batch.request(&[1, 2], b"", b"m").err(), Some(AttemptUsed));
    assert_eq!(prepared().coordinator.request(&[2, 1], b"", b"m").err(), Some(Malformed));
}

#[test]
fn the_coordinator_tests_each_reply_of_preprocessing() {
    let (dealt, table) = key();
    let start = || coordinator::start(&dealt.group, 1, &SIGNERS).unwrap();
    let task = start().1;
    let join = |share| party::start(share, table, &task, &[7; 48]).unwrap();
    let (states, first): (Vec<_>, Vec<_>) = dealt.shares.iter().map(join).unzip();
    // Too few replies, and a first reply of another length.
    assert_eq!(start().0.list_commitments(&first[1..]).err(), Some(Malformed));
    let short = [first[0][1..].to_vec(), first[1].clone(), first[2].clone()];
    assert_eq!(start().0.list_commitments(&short).err(), Some(Malformed));
    let (listed, reply) = start().0.list_commitments(&first).unwrap();
    let (states, second): (Vec<_>, Vec<_>) = states.into_iter().map(|s| s.open_coin(&reply).unwrap()).unzip();
    let (listed, reply) = listed.list_openers(&second).unwrap();
    let mut third = Vec::from_iter(states.into_iter().map(|s| s.commit_nonces(table, &reply).unwrap().1));
    // The second of three signers names another batch.
    third[1][0] ^= 1;
    assert_eq!(listed.collect(&third).err(), Some(Disagreement));
}

#[test]
fn the_coordinator_tests_each_reply_of_a_session() {
    let table = &key().1;
    // The first signer's reply is false on the first of two attempts, in round 1, 2 or 3. The twin changes none.
    for round in 0..4 {
        let common::Prepared { parties, coordinator } = prepared();
        let approval = common::approve(&parties[0], b"", b"m");
        let (requested, request) = coordinator.request(&[0, 1], b"", b"m").unwrap();
        let (states, mut replies): (Vec<_>, Vec<_>) =
            parties.into_iter().map(|p| p.open_w(&request, &approval).unwrap()).unzip();
        if round == 1 {
            replies[0][0] ^= 1;
            assert_eq!(requested.list_openers(&replies).err(), Some(BadOpening));
            continue;
        }
        let (picked, openers) = requested.list_openers(&replies).unwrap();
        let (states, mut replies): (Vec<_>, Vec<_>) =
            states.into_iter().map(|s| s.share_statistic(table, &openers).unwrap()).unzip();
        if round == 2 {
            (replies[0][4], replies[0][5]) = (0xff, 0x7f);
            assert_eq!(picked.return_v(&replies).err(), Some(Malformed));
            continue;
        }
        let (returned, values) = picked.return_v(&replies).unwrap();
        let mut replies = Vec::from_iter(states.into_iter().map(|s| s.respond(table, &values).unwrap().1));
        let half = replies[0].len() / 2;
        if round == 3 {
            replies[0][half - 31..half].fill(0xff);
        }
        assert_eq!(returned.responses(&replies).err(), (round == 3).then_some(Malformed));
    }
}
