//! Resharing on the engine in the clear: an honest move from 2 of 3 to 3 of 5 after which the new committee signs, and
//! refusals, each with a twin that passes.
// A change may drop bytes, so it takes the whole vector.
#![allow(clippy::ptr_arg)]
#[path = "../../core/tests/common/mod.rs"]
mod common;
#[path = "common/mod.rs"]
mod resharing;

use common::clear::{self, Clear};
use graupel::Abort;
use graupel::dealer::{Dealt, deal_with};
use graupel::key::{GroupKey, KeyShare};
use graupel::mark;
use graupel::sharing::{self, lagrange};
use graupel::table::Table;
use graupel_fhe::opening::{DEGREE, PRIMES, Ring, Words};
use graupel_reshare::{self as reshare, Committee, Coordinator};
use harness::meter::Meter;
use harness::seed::{Seeds, fixed};
use std::sync::{Mutex, OnceLock};

fn key() -> &'static (Dealt, Table<Clear>) {
    static KEY: OnceLock<(Dealt, Table<Clear>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let mut dealt = deal_with(2, 3, &fixed("graupel/reshare key", 0), &mut |secrets, table| {
            table.extend_from_slice(&clear::part(secrets))
        });
        committee(2, 1, 3).register(&mut dealt).unwrap();
        let table = Table::load_with(&dealt.table, Clear::load).unwrap();
        (dealt, table)
    })
}

/// The seeds of the parties' ML-KEM keys: old parties by number, new ones from 101 on.
fn host(number: usize) -> [u8; 64] {
    fixed("graupel/host", number as u64)
}

fn committee(threshold: u8, first: usize, count: usize) -> Committee {
    let keys = (first..first + count).map(|k| reshare::kem_public_key(&host(k))).collect();
    Committee { threshold, order: if first == 1 { 0 } else { 1 }, keys }
}

/// What a test may change: a message on its way, by round, sender and bytes.
type Change = fn(round: usize, from: usize, message: &mut Vec<u8>);

/// Applies the change to each message of a round.
fn changed(round: usize, mut messages: Vec<Vec<u8>>, change: Change) -> Vec<Vec<u8>> {
    for (from, message) in messages.iter_mut().enumerate() {
        change(round, from, message);
    }
    messages
}

/// Each state's step on its reply.
fn step<S, T>(
    states: Vec<S>,
    replies: &[Vec<u8>],
    f: impl Fn(S, &[u8]) -> Result<(T, Vec<u8>), Abort>,
) -> Result<(Vec<T>, Vec<Vec<u8>>), Abort> {
    let (mut next, mut messages) = (Vec::new(), Vec::new());
    for (state, reply) in states.into_iter().zip(replies) {
        let (state, message) = f(state, reply)?;
        next.push(state);
        messages.push(message);
    }
    Ok((next, messages))
}

/// A resharing of the shares of these old signers to a new committee of t of n. Each new party's share, or the first
/// refusal.
fn reshare(
    shares: &[KeyShare],
    signers: &[u8],
    t: u8,
    n: usize,
    change: Change,
) -> Result<(Vec<KeyShare>, GroupKey), Abort> {
    reshare_with(shares, signers, t, n, change, |_, _| {})
}

/// The same, with a change to the list of lists that one new party gets.
fn reshare_with(
    shares: &[KeyShare],
    signers: &[u8],
    t: u8,
    n: usize,
    change: Change,
    change_lists: fn(to: usize, lists: &mut Vec<u8>),
) -> Result<(Vec<KeyShare>, GroupKey), Abort> {
    let (dealt, table) = key();
    let (old, new) =
        (committee(dealt.group.threshold, 1, dealt.group.parties as usize), committee(t, 101, n));
    let (mut coordinator, task) = Coordinator::start(&dealt.group, &old, &new, signers)?;
    let (mut olds, mut news, mut messages) = (Vec::new(), Vec::new(), Vec::new());
    for &p in signers {
        let (state, message) = reshare::start_old(
            &shares[p as usize - 1],
            &host(p as usize),
            &old,
            &new,
            &task,
            &fixed("fresh", p as u64),
        )?;
        olds.push(state);
        messages.push(message);
    }
    for i in 1..=n {
        let (state, message) = reshare::start_new(
            &host(100 + i),
            &fixed("lasting", i as u64),
            i as u8,
            &[],
            &dealt.group,
            table,
            &old,
            &new,
            &task,
            &fixed("fresh", 100 + i as u64),
        )?;
        news.push(state);
        messages.push(message);
    }
    let m = signers.len();
    let replies = coordinator.greetings(&changed(1, messages, change))?;
    let (olds, mut messages) = step(olds, &replies[..m], |s, r| s.join(r))?;
    let (news, more) = step(news, &replies[m..], |s, r| s.join(r))?;
    messages.extend(more);
    let replies = coordinator.joined(&changed(2, messages, change))?;
    let mut seals = Vec::new();
    for (state, reply) in olds.into_iter().zip(&replies) {
        seals.push(state.deal(table.ring(), reply)?);
    }
    let replies = coordinator.dealt(&changed(3, seals, change))?;
    let (news, fresh) = step(news, &replies, |s, r| s.add(table.ring(), r))?;
    let list = coordinator.fresh(&changed(4, fresh, change))?;
    let (news, tags) = step(news, &vec![list; n], |s, r| s.weigh(r))?;
    let replies = coordinator.weighed(&changed(5, tags, change))?;
    let (news, lists) = step(news, &replies, |s, r| s.list(table, r))?;
    let (all_lists, group) = coordinator.lists(&changed(6, lists, change))?;
    let mut shown = vec![all_lists; n];
    for (to, lists) in shown.iter_mut().enumerate() {
        change_lists(to, lists);
    }
    let (mut shares, mut stored, mut tags) = (Vec::new(), Vec::new(), Vec::new());
    for (state, reply) in news.into_iter().zip(&shown) {
        let (share, next, message) = state.store(table.ring(), &[], reply)?;
        shares.push(share);
        stored.push(next);
        tags.push(message.to_vec());
    }
    let replies = coordinator.stored(&changed(7, tags, change))?;
    for k in 0..n {
        assert!(!shares[k].marked());
        // What a party keeps beside its share passes through its encoding, as over a restart.
        reshare::NewStored::decode(&stored[k].encode())?.finish(&mut shares[k], &replies[k])?;
    }
    Ok((shares, group))
}

fn honest(_: usize, _: usize, _: &mut Vec<u8>) {}

/// Adds x (x - 2) to each value of each new party's list: a polynomial of degree 2, below the new threshold 3, that is
/// 0 at the point 0 and at new party 2. So new party 2's own list and the value at 0 stay, and the lists still pass
/// both of party 2's tests.
fn forge(to: usize, lists: &mut Vec<u8>) {
    if to != 1 {
        return;
    }
    let size = graupel::sharing::length(40);
    for i in 1..=5usize {
        let at = size * (i - 1);
        let mut values = graupel::sharing::read(&lists[at..at + size], 40).unwrap();
        for limb in 0..6 {
            let p = graupel_fhe::opening::PRIMES[limb];
            let shift = (i as u64 * (i as u64 + p - 2)) % p;
            for k in 0..40 {
                let x = &mut values[limb * 40 + k];
                *x = ((*x as u64 + shift) % p) as u32;
            }
        }
        lists[at..at + size].copy_from_slice(&graupel::sharing::write(&values));
    }
}

#[test]
fn lists_that_differ_between_new_parties_give_no_mark() {
    // A coordinator that shows new party 2 lists through other points than the others see: each party's own tests
    // pass, and the tags on the handle stop them all.
    let dealt = key();
    assert!(reshare_with(&dealt.0.shares, &[1, 3], 3, 5, honest, |_, _| {}).is_ok());
    assert_eq!(reshare_with(&dealt.0.shares, &[1, 3], 3, 5, honest, forge).err(), Some(Abort::BadTag));
}

#[test]
fn a_false_stored_tag_gives_no_mark() {
    // A tag on another handle, as a new party sends when it saw other lists, stops the party that gets it.
    let (dealt, _) = key();
    let false_tag: Change = |round, from, message| {
        if round == 7 && from == 0 {
            message[0] ^= 1;
        }
    };
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, false_tag).err(), Some(Abort::BadTag));
}

#[test]
fn a_new_committee_signs_after_resharing() {
    let (dealt, table) = key();
    let (shares, group) = reshare(&dealt.shares, &[1, 3], 3, 5, honest).unwrap();
    assert_eq!((group.threshold, group.parties, group.public_key), (3, 5, dealt.group.public_key));
    assert!(shares.iter().all(|s| s.group() == &group));
    let moved = Dealt { group, shares, table: Vec::new() };
    let signatures =
        common::run(&mut Meter::new(5), &moved, table, &[2, 4, 5], 2, Seeds::Fixed("after resharing"))
            .unwrap();
    assert!(signatures.len() >= 2);
}

fn changed_share(share: &KeyShare) -> KeyShare {
    let mut bytes = share.encode().to_vec();
    // The first residue of the share, modulo the first prime, moves by one.
    let at = GroupKey::BYTES + 1;
    bytes[at] ^= 1;
    KeyShare::decode(&bytes).unwrap()
}

#[test]
fn a_false_share_is_caught() {
    let (dealt, _) = key();
    let false_shares: Vec<KeyShare> = dealt.shares.iter().map(changed_share).collect();
    assert_eq!(reshare(&false_shares, &[1, 3], 3, 5, honest).err(), Some(Abort::SharesFalse));
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
}

#[test]
fn lists_of_the_coordinators_own_making_are_refused() {
    // Lists of zeros pass both tests on the polynomial, so each party must find its own list among them.
    let (dealt, _) = key();
    fn zeros(round: usize, _: usize, message: &mut Vec<u8>) {
        if round == 6 {
            message.fill(0);
        }
    }
    let false_shares: Vec<KeyShare> = dealt.shares.iter().map(changed_share).collect();
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&false_shares, &[1, 3], 3, 5, zeros).err(), Some(Abort::OwnEntryChanged));
}

#[test]
fn a_false_value_to_one_party_is_caught() {
    let (dealt, _) = key();
    fn change(round: usize, from: usize, message: &mut Vec<u8>) {
        if round == 3 && from == 0 {
            message[1000] ^= 4;
        }
    }
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, change).err(), Some(Abort::SharesInconsistent));
}

#[test]
fn a_changed_list_is_refused() {
    let (dealt, _) = key();
    fn change(round: usize, from: usize, message: &mut Vec<u8>) {
        if round == 4 && from == 1 {
            message[0] ^= 1;
        }
    }
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, change).err(), Some(Abort::OwnEntryChanged));
}

#[test]
fn a_false_tag_stops_the_old_signers() {
    let (dealt, _) = key();
    fn change(round: usize, from: usize, message: &mut Vec<u8>) {
        if round == 2 && from == 3 {
            message[0] ^= 1;
        }
    }
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, change).err(), Some(Abort::BadTag));
}

#[test]
fn a_false_tag_on_a_dealing_stops_the_new_party() {
    // The tags lead the message, one for each of the five new parties. Party 1 reads streams, and party 5 gets values.
    let (dealt, _) = key();
    let changes: [Change; 4] = [
        |round, from, message| message[0] ^= (round == 3 && from == 0) as u8,
        |round, from, message| message[31] ^= (round == 3 && from == 1) as u8,
        |round, from, message| {
            if round == 3 && from == 1 {
                message[32 * 5 - 1] ^= 128;
            }
        },
        // The tags to parties 1 and 2 change places.
        |round, from, message| {
            if round == 3 && from == 0 {
                message[..64].rotate_left(32);
            }
        },
    ];
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    for change in changes {
        assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, change).err(), Some(Abort::BadTag));
    }
}

/// What the coordinator hands the honest new party in place of the dealers' tags.
enum Handed<'a> {
    /// The tags that both dealers sent, which exist only if both have a run.
    Dealt,
    /// The party's own tags of round 2, which have the right keys, run and length.
    Reflected,
    Bytes(&'a [u8]),
}

/// A move from old parties 1 and 3 to a committee of 2 of 2, whose party 2 is corrupt. The coordinator drops all dealt
/// values and fits the list of party 2 to that of party 1. Gives the share that party 1 stores, and the tags that it
/// was handed. If old party 3 was told nothing, the coordinator fills its place with bytes of its own.
fn early(told: bool, handed: Handed, run: u64) -> Result<(KeyShare, Vec<u8>), Abort> {
    let (dealt, table) = key();
    let (old, new, ring) = (committee(2, 1, 3), committee(2, 101, 2), table.ring());
    let (mut coordinator, task) = Coordinator::start(&dealt.group, &old, &new, &[1, 3])?;
    let (mut olds, mut news, mut messages) = (Vec::new(), Vec::new(), Vec::new());
    for p in if told { vec![1, 3] } else { vec![1] } {
        let seed = fixed("early", 10 * run + p as u64);
        let (state, message) = reshare::start_old(&dealt.shares[p - 1], &host(p), &old, &new, &task, &seed)?;
        olds.push(state);
        messages.push(message);
    }
    messages.resize(2, vec![7; 64 + 2 * 1_568]);
    for i in 1..=2u8 {
        let (lasting, seed) = (fixed("lasting", i as u64), fixed("early", 10 * run + 4 + i as u64));
        let own = host(100 + i as usize);
        let (state, message) =
            reshare::start_new(&own, &lasting, i, &[], &dealt.group, table, &old, &new, &task, &seed)?;
        news.push(state);
        messages.push(message);
    }
    let replies = coordinator.greetings(&messages)?;
    let (olds, mut tags) = step(olds, &replies[..2], |s, r| s.join(r))?;
    let (news, more) = step(news, &replies[2..], |s, r| s.join(r))?;
    tags.resize(2, vec![7; 32]);
    tags.extend(more.clone());
    let dealings: Vec<_> =
        olds.into_iter().zip(coordinator.joined(&tags)?).map(|(s, r)| s.deal(ring, &r)).collect();
    // Old party 1 deals only beside a tag of old party 3.
    assert!(dealings.iter().all(|dealing| dealing.as_ref().err() == (!told).then_some(&Abort::BadTag)));
    let mut replies = vec![vec![0; 64], vec![0; 64 + 2 * sharing::length(DEGREE + 40)]];
    if told {
        let sent = coordinator.dealt(&dealings.into_iter().collect::<Result<Vec<_>, _>>()?)?;
        replies[1][..64].copy_from_slice(&sent[1][..64]);
        replies[0] = sent[0].clone();
    }
    match handed {
        Handed::Dealt => {}
        Handed::Reflected => replies[0] = more[0].clone(),
        Handed::Bytes(bytes) => replies[0] = bytes.to_vec(),
    }
    // Party 1 answers first and alone, so that a refusal here is its own.
    let mut news = news;
    let other = news.split_off(1);
    let (mut news, mut fresh) = step(news, &replies[..1], |s, r| s.add(ring, r))?;
    assert!(told, "party 1 took tags of dealers that did not deal");
    let (second, more) = step(other, &replies[1..], |s, r| s.add(ring, r))?;
    news.extend(second);
    fresh.extend(more);
    let list = coordinator.fresh(&fresh)?;
    let (news, tags) = step(news, &vec![list; 2], |s, r| s.weigh(r))?;
    let (mut news, mut lists) = step(news, &coordinator.weighed(&tags)?, |s, r| s.list(table, r))?;
    // The line through (1, x) and (2, 2 x) is 0 at 0.
    let (mut twice, once) = (sharing::read(&lists[0], 40)?, sharing::read(&lists[0], 40)?);
    ring.add(&mut twice, &once);
    lists[1] = sharing::write(&twice).to_vec();
    let (share, _, _) = news.swap_remove(0).store(ring, &[], &coordinator.lists(&lists)?.0)?;
    Ok((share, replies.swap_remove(0)))
}

#[test]
fn no_share_is_stored_before_the_dealers_deal() {
    // The twin: once both dealers have dealt, no later test stops this coordinator, and party 1 stores.
    let (share, earlier) = early(true, Handed::Dealt, 0).unwrap();
    assert_eq!((share.party(), share.group().threshold), (1, 2));
    // With one approval for a threshold of 2 nobody deals, and nothing that the coordinator holds serves as the tags.
    for told in [false, true] {
        assert_eq!(early(told, Handed::Reflected, 1).err(), Some(Abort::BadTag));
        assert_eq!(early(told, Handed::Bytes(&earlier), 1).err(), Some(Abort::BadTag));
        assert_eq!(early(told, Handed::Bytes(&[0; 64]), 1).err(), Some(Abort::BadTag));
        assert_eq!(early(told, Handed::Bytes(&[]), 1).err(), Some(Abort::Malformed));
    }
}

#[test]
fn parties_outside_the_committees_are_refused() {
    let (dealt, table) = key();
    let (old, new) = (committee(2, 1, 3), committee(3, 101, 5));
    let task = reshare::request(&dealt.group, &old, &new, &[1, 3]);
    let start_old = |party: usize, host_of: usize| {
        reshare::start_old(&dealt.shares[party - 1], &host(host_of), &old, &new, &task, &[0; 48]).err()
    };
    assert_eq!(start_old(1, 1), None);
    assert_eq!(start_old(2, 2), Some(Abort::BadTask));
    assert_eq!(start_old(1, 2), Some(Abort::BadTask));
    let start_new = |index: u8, host_of: usize| {
        reshare::start_new(
            &host(host_of),
            &harness::seed::fixed("lasting", 0),
            index,
            &[],
            &dealt.group,
            table,
            &old,
            &new,
            &task,
            &[0; 48],
        )
        .err()
    };
    assert_eq!(start_new(5, 105), None);
    assert_eq!(start_new(6, 106), Some(Abort::BadTask));
    assert_eq!(start_new(0, 100), Some(Abort::BadTask));
    assert_eq!(start_new(2, 103), Some(Abort::BadTask));
    let too_few = reshare::request(&dealt.group, &old, &new, &[2]);
    assert!(reshare::start_old(&dealt.shares[1], &host(2), &old, &new, &too_few, &[0; 48]).is_err());
    let other = committee(3, 101, 4);
    assert!(
        reshare::start_new(
            &host(101),
            &harness::seed::fixed("lasting", 0),
            1,
            &[],
            &dealt.group,
            table,
            &old,
            &other,
            &task,
            &[0; 48]
        )
        .is_err()
    );
}

/// A dealer that is named twice would count twice toward T, and its weight would not be that of a set.
#[test]
fn dealers_that_repeat_or_fall_are_refused_by_old_and_new_parties() {
    let (dealt, table) = key();
    let (old, new) = (committee(2, 1, 3), committee(3, 101, 5));
    let lasting = fixed("lasting", 0);
    let cases: [(&[u8], bool); 7] = [
        (&[1, 3], true),
        (&[1, 2, 3], true),
        (&[1, 1], false),
        (&[1, 3, 3], false),
        (&[1, 3, 1], false),
        (&[3, 1], false),
        (&[1, 4], false),
    ];
    for (dealers, fits) in cases {
        let task = reshare::request(&dealt.group, &old, &new, dealers);
        let want = if fits { None } else { Some(Abort::BadTask) };
        let at_old = reshare::start_old(&dealt.shares[0], &host(1), &old, &new, &task, &[0; 48]).err();
        let at_new = reshare::start_new(
            &host(101),
            &lasting,
            1,
            &[],
            &dealt.group,
            table,
            &old,
            &new,
            &task,
            &[0; 48],
        )
        .err();
        assert_eq!((at_old, at_new), (want, want), "{dealers:?}");
    }
}

#[test]
fn malformed_bytes_are_refused() {
    let (dealt, _) = key();
    for round in 1..=7 {
        fn cut(round: usize, from: usize, message: &mut Vec<u8>) {
            let _ = round;
            if from == 0 {
                message.pop();
            }
        }
        fn at(r: usize) -> Change {
            match r {
                1 => |round, from, m| {
                    if round == 1 {
                        cut(round, from, m)
                    }
                },
                2 => |round, from, m| {
                    if round == 2 {
                        cut(round, from, m)
                    }
                },
                3 => |round, from, m| {
                    if round == 3 {
                        cut(round, from, m)
                    }
                },
                4 => |round, from, m| {
                    if round == 4 {
                        cut(round, from, m)
                    }
                },
                5 => |round, from, m| {
                    if round == 5 {
                        cut(round, from, m)
                    }
                },
                6 => |round, from, m| {
                    if round == 6 {
                        cut(round, from, m)
                    }
                },
                _ => |round, from, m| {
                    if round == 7 {
                        cut(round, from, m)
                    }
                },
            }
        }
        assert_eq!(
            reshare(&dealt.shares, &[1, 3], 3, 5, at(round)).err(),
            Some(Abort::Malformed),
            "round {round}"
        );
    }
    let (old, new) = (committee(2, 1, 3), committee(3, 101, 5));
    let task = reshare::request(&dealt.group, &old, &new, &[1, 3]);
    for length in [0, 64, 1_000] {
        let (state, _) = reshare::start_old(&dealt.shares[0], &host(1), &old, &new, &task, &[0; 48]).unwrap();
        assert_eq!(state.join(&vec![0; length]).err(), Some(Abort::Malformed));
    }
}

#[test]
#[ignore = "slow: deals a table for the homomorphic engine"]
fn a_new_committee_signs_on_the_homomorphic_engine() {
    let mut dealt = graupel::dealer::deal(2, 3, &fixed("graupel/reshare real", 0));
    committee(2, 1, 3).register(&mut dealt).unwrap();
    let table = Table::load(&dealt.table).unwrap();
    let hosts: Vec<[u8; 64]> = (1..=3).chain(101..=105).map(host).collect();
    let new = committee(3, 101, 5);
    let (shares, group) =
        resharing::run(&mut Meter::new(8), &dealt, &table, &hosts, &[2, 3], &new, Seeds::Fixed("real"), 0)
            .unwrap();
    let moved = Dealt { group, shares, table: Vec::new() };
    let signatures =
        common::run(&mut Meter::new(5), &moved, &table, &[1, 4, 5], 1, Seeds::Fixed("real")).unwrap();
    assert!(!signatures.is_empty());
}

#[test]
fn the_meter_counts_a_resharing() {
    let (dealt, table) = key();
    let hosts: Vec<[u8; 64]> = (1..=3).chain(101..=105).map(host).collect();
    let mut meter = Meter::new(8);
    let new = committee(3, 101, 5);
    let (shares, group) =
        resharing::run(&mut meter, dealt, table, &hosts, &[1, 3], &new, Seeds::Fixed("meter"), 0).unwrap();
    assert_eq!((shares.len(), group.parties), (5, 5));
    assert_eq!(meter.of(harness::meter::Phase::Reshare).rounds, 7);
}

#[test]
fn a_committee_out_of_order_or_not_stored_is_refused() {
    let (dealt, _) = key();
    let old = committee(2, 1, 3);
    let start = |old: &Committee, new: &Committee| {
        let task = reshare::request(&dealt.group, old, new, &[1, 3]);
        reshare::start_old(&dealt.shares[0], &host(1), old, new, &task, &[0; 48]).err()
    };
    // The twin: a new committee after the old one, and the old committee that the share stored.
    assert_eq!(start(&old, &committee(3, 101, 5)), None);
    // A new committee whose order is not above the old one's.
    let mut same = committee(3, 101, 5);
    same.order = old.order;
    assert_eq!(start(&old, &same), Some(Abort::BadTask));
    // An old committee other than the one that the share stored: here its order differs.
    let mut other = old.clone();
    other.order = 7;
    let mut later = committee(3, 101, 5);
    later.order = 8;
    assert_eq!(start(&other, &later), Some(Abort::BadTask));
    // Here its order is right and one key differs.
    let mut swapped = old.clone();
    swapped.keys[1] = reshare::kem_public_key(&host(50));
    assert_eq!(start(&swapped, &committee(3, 101, 5)), Some(Abort::BadTask));
    // A dealt share has order 0, so it moves under no committee of another order, even one whose hash it stored.
    let mut bytes = dealt.shares[0].encode().to_vec();
    let at = bytes.len() - (64 + 64 + 1);
    bytes[at..at + 64].copy_from_slice(&other.hash());
    let task = reshare::request(&dealt.group, &other, &later, &[1, 3]);
    let registered = KeyShare::decode(&bytes).unwrap();
    let refused = reshare::start_old(&registered, &host(1), &other, &later, &task, &[0; 48]).err();
    assert_eq!(refused, Some(Abort::BadTask));
}

#[test]
fn a_reshared_share_is_marked_and_names_its_origin() {
    let (dealt, _) = key();
    let (shares, _) = reshare(&dealt.shares, &[1, 3], 3, 5, honest).unwrap();
    assert!(shares.iter().all(KeyShare::marked));
    let report = shares[0].report();
    assert!(shares.iter().all(|share| share.report() == report));
    assert_eq!(report[..8], 1u64.to_le_bytes());
    assert_eq!(report[8..72], committee(3, 101, 5).hash());
    assert_eq!(report[report.len() - 64..], dealt.group.handle);
}

#[test]
fn a_torn_record_of_tags_gives_no_mark() {
    let (dealt, _) = key();
    for (zeros, due) in [(0, Ok(())), (15, Ok(())), (16, Err(Abort::Malformed)), (64, Err(Abort::Malformed))]
    {
        let (mut share, mut tags) = (KeyShare::decode(&dealt.shares[0].encode()).unwrap(), vec![7; 64]);
        tags[64 - zeros..].fill(0);
        let record = [&dealt.group.handle[..], &[1, 2], &[7; 64], &tags].concat();
        let stored = reshare::NewStored::decode(&record).unwrap();
        assert_eq!(stored.finish(&mut share, &tags), due);
        let mut sealed = stored.sealed(&mark::name(&share));
        assert!(reshare::NewStored::unseal(&sealed, &mark::name(&share)).is_ok());
        // The tags of one place serve no other place of the host.
        assert_eq!(
            reshare::NewStored::unseal(&sealed, &mark::name(&dealt.shares[1])).err(),
            Some(Abort::BadTask)
        );
        sealed[200] = 0;
        assert!(reshare::NewStored::unseal(&sealed, &mark::name(&share)).is_err());
    }
    let short = graupel::stored::seal(&mark::name(&dealt.shares[0])[..128]);
    assert_eq!(reshare::NewStored::unseal(&short, &mark::name(&dealt.shares[0])).err(), Some(Abort::BadTask));
}

#[test]
fn each_sharing_and_place_has_a_name_of_its_own() {
    let (dealt, _) = key();
    let (shares, _) = reshare(&dealt.shares, &[1, 3], 3, 5, honest).unwrap();
    let own = mark::name(&shares[0]);
    assert!(own != mark::name(&shares[1]) && own != mark::name(&dealt.shares[0]));
    assert_eq!(own, mark::to_store(&shares[0]).unwrap()[..mark::NAME]);
    assert_eq!(own[..], [&shares[0].group().id()[..], shares[0].committee(), &[1]].concat());
    let record = [&shares[0].group().handle[..], &[1, 1], &[7; 64]].concat();
    let (tags, sibling) = (reshare::NewStored::decode(&record).unwrap(), mark::name(&shares[1]));
    assert_eq!(reshare::NewStored::unseal(&tags.sealed(&sibling), &sibling).err(), Some(Abort::BadTask));
    let sealed = tags.sealed(&own);
    assert!(reshare::NewStored::unseal(&sealed, &own).is_ok());
    for at in [0, 64, 128] {
        let mut other = own;
        other[at] ^= 1;
        assert!(reshare::NewStored::unseal(&sealed, &other).is_err());
    }
    // Only a dealer's record loads as one.
    assert!(KeyShare::unseal_dealt(&dealt.shares[0].sealed()).is_ok());
    assert_eq!(KeyShare::unseal_dealt(&shares[0].sealed()).err(), Some(Abort::Malformed));
}

#[test]
fn a_dealer_registers_only_a_committee_that_can_move() {
    type Edit = fn(&mut Committee);
    let cases: [(Edit, bool); 7] = [
        (|_| {}, true),
        (|c| c.keys[2] = c.keys[1].clone(), false),
        (|c| c.keys[2] = vec![255; 1_568], false),
        (|c| c.keys[2][48..96].fill(0), false),
        (|c| c.order = 1, false),
        (|c| c.threshold = 3, false),
        (|c| c.keys.truncate(2), false),
    ];
    for (edit, holds) in cases {
        let (mut first, mut dealt) = (committee(2, 1, 3), deal_with(2, 3, &[7; 64], &mut |_, _| {}));
        edit(&mut first);
        assert_eq!(first.register(&mut dealt), if holds { Ok(()) } else { Err(Abort::BadTask) });
        assert!(dealt.shares.iter().all(|share| (*share.committee() == first.hash()) == holds));
    }
    let mut part = deal_with(2, 3, &[7; 64], &mut |_, _| {});
    part.shares.truncate(1);
    assert_eq!(committee(2, 1, 3).register(&mut part), Err(Abort::BadTask));
    // A host cannot pass copies of its own record as a dealing.
    let mut copies = deal_with(2, 3, &[7; 64], &mut |_, _| {});
    copies.shares[2] = KeyShare::decode(&copies.shares[1].encode()).unwrap();
    assert_eq!(committee(2, 1, 3).register(&mut copies), Err(Abort::BadTask));
}

#[test]
fn a_dealing_takes_one_committee_and_other_records_take_none() {
    let made = [7, 8].map(|seed| deal_with(2, 3, &[seed; 64], &mut |_, _| {}));
    let deal = |seed: usize| Dealt {
        group: made[seed - 7].group.clone(),
        shares: made[seed - 7].shares.iter().map(|x| KeyShare::decode(&x.encode()).unwrap()).collect(),
        table: Vec::new(),
    };
    let (first, mut second) = (committee(2, 1, 3), committee(2, 101, 3));
    second.order = 0;
    let refused = |mut dealt: Dealt| {
        let before: Vec<_> = dealt.shares.iter().map(KeyShare::report).collect();
        let result = second.register(&mut dealt);
        assert!(result.is_ok() || dealt.shares.iter().map(KeyShare::report).eq(before));
        result == Err(Abort::BadTask)
    };
    assert!(!refused(deal(7)));
    for again in [&first, &second] {
        let mut dealt = deal(7);
        again.register(&mut dealt).unwrap();
        assert!(refused(dealt));
    }
    // One share at each place that belongs to another dealing, has a committee, an order or an origin, or differs in
    // its count of parties, handle, threshold, public key or table.
    let four = deal_with(2, 4, &[7; 64], &mut |_, _| {});
    let changed = |share: &KeyShare, from_end: usize| {
        let mut bytes = share.encode();
        let at = bytes.len() - from_end;
        bytes[at] ^= 1;
        KeyShare::decode(&bytes).unwrap()
    };
    for k in 0..3 {
        let mut mixed = deal(7);
        mixed.shares[k] = deal(8).shares.swap_remove(k);
        assert!(refused(mixed));
        let mut wider = deal(7);
        wider.shares[k] = KeyShare::decode(&four.shares[k].encode()).unwrap();
        assert!(refused(wider));
        let end = made[0].shares[k].encode().len();
        let group = [0, 63, 64, 66, 2_017, 2_018, 2_081].map(|at| end - at);
        for from_end in [137, 130, 129, 66, 65, 2].into_iter().chain(group) {
            let mut dealt = deal(7);
            dealt.shares[k] = changed(&dealt.shares[k], from_end);
            assert!(refused(dealt), "share {k}, byte {from_end} from the end");
        }
    }
    // Records whose handle is not the table's hash come from no dealer.
    let mut moved = deal(7);
    moved.group.handle[0] ^= 1;
    for share in &mut moved.shares {
        *share = changed(share, share.encode().len());
    }
    assert!(moved.shares.iter().all(|share| *share.group() == moved.group));
    assert!(refused(moved));
}

/// The new parties of a move to 2 of 3 before their last step, with the reply to it.
fn listed(run: u64) -> (Vec<reshare::NewListed>, Vec<u8>) {
    let (dealt, table) = key();
    let (old, new, ring) = (committee(2, 1, 3), committee(2, 101, 3), table.ring());
    let (mut coordinator, task) = Coordinator::start(&dealt.group, &old, &new, &[1, 3]).unwrap();
    let seed = |k: usize| fixed("two runs", 1_000 * run + k as u64);
    let start = |p: usize| reshare::start_old(&dealt.shares[p - 1], &host(p), &old, &new, &task, &seed(p));
    let (olds, mut messages): (Vec<_>, Vec<_>) = [1, 3].into_iter().map(|p| start(p).unwrap()).unzip();
    let start = |i: usize| {
        let (own, lasting) = (host(100 + i), fixed("lasting", i as u64));
        reshare::start_new(
            &own,
            &lasting,
            i as u8,
            &[],
            &dealt.group,
            table,
            &old,
            &new,
            &task,
            &seed(100 + i),
        )
    };
    let (news, more): (Vec<_>, Vec<_>) = (1..=3).map(|i| start(i).unwrap()).unzip();
    messages.extend(more);
    let replies = coordinator.greetings(&messages).unwrap();
    let (olds, mut messages) = step(olds, &replies[..2], |s, r| s.join(r)).unwrap();
    let (news, more) = step(news, &replies[2..], |s, r| s.join(r)).unwrap();
    messages.extend(more);
    let replies = coordinator.joined(&messages).unwrap();
    let messages = step(olds, &replies, |s, r| Ok(((), s.deal(ring, r)?))).unwrap().1;
    let (news, fresh) = step(news, &coordinator.dealt(&messages).unwrap(), |s, r| s.add(ring, r)).unwrap();
    let (news, tags) = step(news, &vec![coordinator.fresh(&fresh).unwrap(); 3], |s, r| s.weigh(r)).unwrap();
    let (news, lists) = step(news, &coordinator.weighed(&tags).unwrap(), |s, r| s.list(table, r)).unwrap();
    (news, coordinator.lists(&lists).unwrap().0)
}

#[test]
fn a_place_stores_one_share() {
    let (dealt, table) = key();
    let store = |run, standing: &[[u8; mark::NAME]]| -> Vec<_> {
        let (states, lists) = listed(run);
        let stored = states.into_iter().map(|state| state.store(table.ring(), standing, &lists));
        stored.map(|x| x.map(|x| mark::name(&x.0))).collect()
    };
    // A second run toward the same committee gives each place another name, so that no file bars its write.
    let (first, second) = (store(0, &[]), store(1, &[]));
    assert!(first.iter().all(|name| name.is_ok() && !second.contains(name)));
    // The host holds an old share, records of other places, and the share of one party from the first run.
    let (own, refused) = (first[1].unwrap(), Err(Abort::BadTask));
    let other = |at: usize| std::array::from_fn(|k| own[k] ^ ((k == at) as u8) << 2);
    let others = [mark::name(&dealt.shares[1]), other(64), other(127), other(128)];
    assert_eq!(store(1, &others), second);
    for k in 0..3 {
        let (mut standing, mut due) = (others.to_vec(), second.clone());
        standing.insert(2 * k, first[k].unwrap());
        due[k] = refused;
        assert_eq!(store(1, &standing), due);
    }
    // The test comes first, and reads no key.
    let state = listed(1).0.swap_remove(1);
    assert_eq!(state.store(table.ring(), &[other(0)], &[]).err(), refused.err());
    let (old, new) = (committee(2, 1, 3), committee(2, 101, 3));
    let task = reshare::request(&dealt.group, &old, &new, &[1, 3]);
    let start = |i: u8, standing: &[[u8; mark::NAME]]| {
        let (own, group) = (host(100 + i as usize), &dealt.group);
        reshare::start_new(&own, &[1; 32], i, standing, group, table, &old, &new, &task, &[0; 48]).err()
    };
    assert_eq!([1, 2, 3].map(|i| start(i, &others)), [None; 3]);
    for k in 1..=3 {
        let standing = [others[0], first[k as usize - 1].unwrap()];
        assert!((1..=3).all(|i| start(i, &standing) == refused.err().filter(|_| i == k)));
    }
}

#[test]
fn a_stored_mark_serves_its_own_share_alone() {
    let (dealt, _) = key();
    let (shares, _) = reshare(&dealt.shares, &[1, 3], 3, 5, honest).unwrap();
    let mut bytes = shares[0].encode().to_vec();
    *bytes.last_mut().unwrap() = 0;
    assert_eq!(mark::to_store(&KeyShare::decode(&bytes).unwrap()), Err(Abort::NotMarked));
    let own = mark::to_store(&shares[0]).unwrap();
    // The mark of the earlier sharing of this key at the same number, of another party, and of another length.
    let (earlier, other) = (mark::to_store(&dealt.shares[0]).unwrap(), mark::to_store(&shares[1]).unwrap());
    // The mark of a record with the same handle and number, under another table or another committee.
    let changed = |at: usize| {
        let mut bytes = shares[0].encode().to_vec();
        bytes[at] ^= 1;
        mark::to_store(&KeyShare::decode(&bytes).unwrap()).unwrap()
    };
    let (table, committee) = (changed(GroupKey::BYTES - 1), changed(bytes.len() - 66));
    // And that of a stranger's record, which repeats all public values under a coin key of its own.
    let stranger = changed(bytes.len() - 138);
    let cases = [
        (&own[..], true),
        (&stranger[..], false),
        (&table[..], false),
        (&committee[..], false),
        (&earlier[..], false),
        (&other[..], false),
        (&own[..64], false),
        (&[1][..], false),
    ];
    for (stored, holds) in cases {
        let mut share = KeyShare::decode(&bytes).unwrap();
        assert_eq!(mark::restore(&mut share, stored), if holds { Ok(()) } else { Err(Abort::NotMarked) });
        assert_eq!(share.marked(), holds);
    }
}

#[test]
fn a_key_that_serves_two_places_is_refused() {
    let (dealt, _) = key();
    let old = committee(2, 1, 3);
    let start = |new: &Committee| Coordinator::start(&dealt.group, &old, new, &[1, 3]).err();
    let new = committee(3, 101, 5);
    assert_eq!(start(&new), None);
    let (mut with_old, mut twice) = (new.clone(), new.clone());
    with_old.keys[4] = old.keys[1].clone();
    twice.keys[4] = new.keys[0].clone();
    assert_eq!(start(&with_old), Some(Abort::BadTask));
    assert_eq!(start(&twice), Some(Abort::BadTask));
    let mut old_twice = old.clone();
    old_twice.keys[2] = old.keys[0].clone();
    assert_eq!(Coordinator::start(&dealt.group, &old_twice, &new, &[1, 3]).err(), Some(Abort::BadTask));
}

#[test]
fn a_false_tag_on_the_weights_stops_the_lists() {
    let (dealt, _) = key();
    fn change(round: usize, from: usize, message: &mut Vec<u8>) {
        if round == 5 && from == 2 {
            message[0] ^= 1;
        }
    }
    assert!(reshare(&dealt.shares, &[1, 3], 3, 5, honest).is_ok());
    assert_eq!(reshare(&dealt.shares, &[1, 3], 3, 5, change).err(), Some(Abort::BadTag));
}

/// The value at 0 of the polynomial through these vectors at these points.
fn at_zero(ring: &Ring, points: &[u8], values: &[Words]) -> Words {
    let weights: Vec<_> = points.iter().map(|&a| lagrange(points, 0, a)).collect();
    ring.combine(values, &weights)
}

/// The integer of size below half the product of the first three primes with these residues.
fn lifted(x: &[u32], count: usize, k: usize) -> i128 {
    let inverse = |a: i128, p: i128| {
        (0..28).rev().fold(1, |y, b| y * y % p * [1, a % p][(p as usize - 2) >> b & 1] % p)
    };
    let (mut value, mut modulus) = (0i128, 1i128);
    for limb in 0..3 {
        let p = PRIMES[limb] as i128;
        let digit = (x[limb * count + k] as i128 - value % p).rem_euclid(p) * inverse(modulus % p, p) % p;
        value += digit * modulus;
        modulus *= p;
    }
    if value > modulus / 2 { value - modulus } else { value }
}

#[test]
fn the_wire_shows_neither_the_key_nor_the_errors() {
    static SEEN: Mutex<Vec<(usize, Vec<u8>)>> = Mutex::new(Vec::new());
    let (dealt, table) = key();
    let record: Change = |round, _, message| SEEN.lock().unwrap().push((round, message.clone()));
    let (shares, _) = reshare(&dealt.shares, &[1, 3], 3, 5, record).unwrap();
    let seen = SEEN.lock().unwrap();
    let of = |round: usize| seen.iter().filter(move |m| m.0 == round).map(|m| &m.1);
    let small = |x: &[u32]| x[..DEGREE].iter().filter(|&&v| v <= 1 || v as u64 == PRIMES[0] - 1).count();
    // The twin: three new shares give the opening key, whose coefficients are -1, 0 and 1.
    let own: Vec<Words> = shares[2..].iter().map(|share| Words::new(share.share().to_vec())).collect();
    assert_eq!(small(&at_zero(table.ring(), &[3, 4, 5], &own)), DEGREE);
    // The values dealt to parties 3 to 5, summed over both dealers, would give it too if no pad hid them.
    let (count, mut sums) = (DEGREE + 40, Vec::new());
    for k in 0..3 {
        let size = sharing::length(count);
        let mut dealt = of(3).map(|m| sharing::read(&m[32 * 5 + size * k..][..size], count).unwrap());
        let mut sum = dealt.next().unwrap();
        table.ring().add(&mut sum, &dealt.next().unwrap());
        sums.push(sum);
    }
    assert!(small(&at_zero(table.ring(), &[3, 4, 5], &sums)) < 10);
    // The lists show at 0 the sums of two blinds of deviation 2^74, and not the weighted errors, near 2^17.
    let lists: Vec<Words> = of(6).take(3).map(|m| sharing::read(m, 40).unwrap()).collect();
    let zero = at_zero(table.ring(), &[1, 2, 3], &lists);
    let squares: f64 = (0..40).map(|k| (lifted(&zero, 40, k) as f64).powi(2)).sum();
    let width = (squares / 80.0).sqrt() / 2f64.powi(74);
    assert!(0.6 < width && width < 1.4, "{width}");
}

#[test]
fn a_new_party_refuses_another_table_at_once() {
    let (dealt, table) = key();
    let (old, new) = (committee(2, 1, 3), committee(3, 101, 5));
    let mut other = dealt.group.clone();
    other.table[0] ^= 1;
    for (group, expected) in [(&dealt.group, None), (&other, Some(Abort::WrongTable))] {
        let task = reshare::request(group, &old, &new, &[1, 3]);
        let started =
            reshare::start_new(&host(101), &[1; 32], 1, &[], group, table, &old, &new, &task, &[0; 48]);
        assert_eq!(started.err(), expected);
    }
}

#[test]
fn tags_of_another_sharing_mark_no_share() {
    let (dealt, _) = key();
    let (shares, group) = reshare(&dealt.shares, &[1, 3], 3, 5, honest).unwrap();
    let mut bytes = shares[0].encode().to_vec();
    *bytes.last_mut().unwrap() = 0;
    // A record that expects these tags marks a share of its handle, its number and five parties alone.
    let cases = [
        (group.handle, 1, 4, Ok(())),
        ([9; 64], 1, 4, Err(Abort::BadTask)),
        (group.handle, 2, 4, Err(Abort::BadTask)),
        (group.handle, 1, 3, Err(Abort::BadTask)),
    ];
    for (handle, party, count, expected) in cases {
        let (mut share, tags) = (KeyShare::decode(&bytes).unwrap(), vec![7; 32 * count]);
        let stored =
            reshare::NewStored::decode(&[&handle[..], &[party, count as u8], &tags, &tags].concat()).unwrap();
        assert_eq!(stored.finish(&mut share, &tags), expected);
        assert_eq!(share.marked(), expected.is_ok());
    }
    // A record with no tags, which an empty reply would fit, is refused.
    let empty = reshare::NewStored::decode(&[&group.handle[..], &[1, 0]].concat());
    assert_eq!(empty.err(), Some(Abort::Malformed));
}

#[test]
fn two_equal_changes_in_a_tag_do_not_cancel() {
    fn both(message: &mut [u8]) {
        (message[0], message[1]) = (message[0] ^ 1, message[1] ^ 1);
    }
    let changes: [Change; 4] = [
        |round, from, message| {
            if (round, from) == (2, 2) {
                both(message)
            }
        },
        |round, from, message| {
            if (round, from) == (3, 0) {
                both(message)
            }
        },
        |round, from, message| {
            if (round, from) == (5, 0) {
                both(message)
            }
        },
        |round, from, message| {
            if (round, from) == (7, 0) {
                both(message)
            }
        },
    ];
    for change in changes {
        assert_eq!(reshare(&key().0.shares, &[1, 3], 3, 5, change).err(), Some(Abort::BadTag));
    }
}

#[test]
fn each_list_and_each_value_is_tested() {
    /// Adds these numbers to the first value of the lists that new party 1 gets.
    fn add(to: usize, lists: &mut [u8], by: [u64; 5]) {
        for (list, by) in lists.chunks_mut(sharing::length(40)).zip(by).filter(|_| to == 0) {
            let mut values = sharing::read(list, 40).unwrap();
            values[0] = ((values[0] as u64 + by) % PRIMES[0]) as u32;
            list.copy_from_slice(&sharing::write(&values));
        }
    }
    let shown = |change| reshare_with(&key().0.shares, &[1, 3], 3, 5, honest, change).err();
    assert_eq!(shown(|to, lists| add(to, lists, [0, 0, 0, 1, 0])), Some(Abort::SharesInconsistent));
    assert_eq!(shown(|to, lists| add(to, lists, [0, 0, 0, 0, 1])), Some(Abort::SharesInconsistent));
    // The line x - 1 keeps the own list and the degree, and moves the value at 0 in one limb alone.
    assert_eq!(shown(|to, lists| add(to, lists, [0, 1, 2, 3, 4])), Some(Abort::SharesFalse));
}

#[test]
fn each_key_and_each_count_is_tested() {
    let (dealt, _) = key();
    let (old, new) = (committee(2, 1, 3), committee(3, 101, 5));
    let start = |old: &Committee, new: &Committee| Coordinator::start(&dealt.group, old, new, &[1, 2]);
    let refused = |old: &Committee, new: &Committee| start(old, new).err() == Some(Abort::BadTask);
    for k in 0..5 {
        for key in [
            vec![255; 1_568],
            vec![0; 1_568],
            new.keys[k][1..].to_vec(),
            new.keys[(k + 1) % 5].clone(),
            old.keys[k % 3].clone(),
        ] {
            let mut bad = new.clone();
            bad.keys[k] = key;
            assert!(refused(&old, &bad), "new key {k}");
        }
    }
    for k in 0..3 {
        for key in [vec![255; 1_568], vec![0; 1_568], old.keys[(k + 1) % 3].clone()] {
            let mut bad = old.clone();
            bad.keys[k] = key;
            assert!(refused(&bad, &new), "old key {k}");
        }
    }
    // An old committee of another size than the key's, also at a dealer that holds as many shares.
    assert!(refused(&committee(2, 1, 2), &new) && refused(&committee(2, 1, 4), &new));
    let mut part = deal_with(2, 3, &[7; 64], &mut |_, _| {});
    part.shares.truncate(2);
    assert_eq!(committee(2, 1, 2).register(&mut part), Err(Abort::BadTask));
    // One message more or fewer, each of the due length.
    let coordinator = start(&old, &new).unwrap().0;
    for (count, due) in [(4, false), (5, true), (6, false)] {
        assert_eq!(coordinator.stored(&vec![vec![0; 4 * 32]; count]).is_ok(), due);
    }
    let record = [&[1; 64][..], &[1, 2], &[7; 128]].concat();
    assert!(reshare::NewStored::decode(&record).is_ok());
    for bytes in [&record[..0], &record[..65], &record[..193], &[&record[..], &[7]].concat()] {
        assert_eq!(reshare::NewStored::decode(bytes).err(), Some(Abort::Malformed));
    }
}
