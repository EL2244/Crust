//! Freshet beside records of votes that are lost, set back or kept short. All parties prepare a session by the calls of
//! the crate. Honest hosts keep one record, which bars a second vote of each kind. The thief runs the links and leads.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/stores.rs"]
mod stores;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::{passes, signs};
use attacks_varve_freshet::outcome;
use common::{Committee, FIRST, committee, message};
use freshet::members::head;
use freshet::table::ENTRY_LEN;
use harness::seed::Seeds;
use stores::*;
use support::shape;

fn session(n: usize, views: usize) -> (Committee, Net) {
    let c = committee(n, Seeds::Fixed("records"));
    let net = prepare(&c, &shape(views, views, 2, 1), |_| ()).unwrap();
    (c, net)
}

fn fresh_block() -> Vec<u8> {
    message(FIRST + 1, b"a block with no vote")
}

/// Votes of the thief and of these honest parties on a block, up to its finalization.
fn finalized(c: &Committee, net: &mut Net, thief: &Thief, m: &[u8], honest: &[usize]) -> Option<Vec<u8>> {
    let votes = [thief.notarize(&net.table, m), net.notarize(c, m, honest)].concat();
    let shown = notarization(&c.setting, &net.table, m, &votes)?;
    let votes = [thief.finalize(&net.table, m, &shown), net.finalize(c, m, &shown, honest)].concat();
    finalization(c, &net.table, m, &shown, &votes).filter(|bytes| passes(&net.carded, m, bytes))
}

/// The first f parties are corrupt. One block is finalized by T - f honest parties. Then "again" of these restart,
/// with or without their records, and the thief shows a second block to them and to the other honest parties.
fn restart(n: usize, again: usize, kept: bool) -> String {
    let (c, mut net) = session(n, 2);
    let (f, t, all) = (c.setting.f, c.setting.t, c.all());
    let thief = Thief::new(&c, &net, &all[..f]);
    let (m, m2) = (message(FIRST, b"one"), message(FIRST, b"two"));
    let one = finalized(&c, &mut net, &thief, &m, &all[f..t]).unwrap();
    for host in &mut net.hosts[t - again..t] {
        host.start(&net.table).unwrap();
        host.record.retain(|_, _| kept);
    }
    let text =
        format!("N = {n}, corrupt {f}, restarted {again}, record {}", if kept { "kept" } else { "lost" });
    match finalized(&c, &mut net, &thief, &m2, &all[t - again..]) {
        None => format!("{text}: no second finalization"),
        Some(two) => {
            let s1 = from_signatures(&one, &two).unwrap();
            format!(
                "{text}: two finalizations, a forgery passes: {}",
                signs(&net.carded, &s1, &fresh_block())
            )
        }
    }
}

/// The same at N = 3f + 1, where one party casts a second notarize vote, and each party one finalize vote on the
/// block of its last vote.
fn second_notarize_vote(n: usize, kept: bool) -> String {
    let (c, mut net) = session(n, 2);
    let (s, all) = (&c.setting, c.all());
    let mut thief = Thief::new(&c, &net, &all[..s.f]);
    let (m, m2, stores) = (message(FIRST, b"one"), message(FIRST, b"two"), net.stores());
    let votes = [thief.notarize(&net.table, &m), net.notarize(&c, &m, &all[s.f..s.t])].concat();
    let one = notarization(s, &net.table, &m, &votes).unwrap();
    net.hosts[s.t - 1].start(&net.table).unwrap();
    net.hosts[s.t - 1].record.retain(|_, _| kept);
    let votes = [thief.notarize(&net.table, &m2), net.notarize(&c, &m2, &all[s.t - 1..])].concat();
    let text = format!("N = {n}, one second notarize vote, record {}", if kept { "kept" } else { "lost" });
    let Some(two) = notarization(s, &net.table, &m2, &votes) else {
        return format!("{text}: no second notarization");
    };
    let (early, late) = all[s.f..].split_at(s.f);
    let first = [thief.finalize(&net.table, &m, &one), net.finalize(&c, &m, &one, early)].concat();
    let mut votes = filed(&m, &challenge(&net.table, &m, &one), first);
    votes.extend(filed(&m2, &challenge(&net.table, &m2, &two), net.finalize(&c, &m2, &two, late)));
    thief.read(&net.table, &votes);
    let (shares, gain) =
        (net.true_shares(&thief.found, &stores, &all[..s.f]), thief.signs(&net, &fresh_block()));
    format!("{text}: honest shares {shares}, {} needed to interpolate, a forgery passes: {gain}", s.slots)
}

#[test]
fn a_second_vote_beside_f_corrupt_parties() {
    let mut got = Vec::new();
    for n in [4, 7, 10, 13, 16, 25] {
        got.extend([restart(n, 1, false), restart(n, 1, true)]);
    }
    got.extend([(5, 1), (5, 2), (6, 2), (6, 3)].map(|(n, again)| restart(n, again, false)));
    for n in [4, 7, 10, 13, 16, 25] {
        got.extend([second_notarize_vote(n, false), second_notarize_vote(n, true)]);
    }
    outcome("freshet-second-vote", &got);
}

/// Nobody is corrupt. The chain runs a view again on another block, and an outsider reads the two finalizations.
#[test]
fn views_that_run_again() {
    let play = |n: usize, records: bool, holdings: bool| {
        let (c, mut net) = session(n, 2);
        let nobody = Thief::new(&c, &net, &[]);
        let one = finalized(&c, &mut net, &nobody, &message(FIRST, b"one"), &c.all()).unwrap();
        for host in &mut net.hosts {
            host.record.retain(|_, _| records);
            host.store.retain(|_| holdings);
            assert_eq!(host.start(&net.table).is_ok(), holdings);
        }
        let word = |kept, lost| if kept { "kept" } else { lost };
        let text =
            format!("N = {n}, records {}, holdings {}", word(records, "set back"), word(holdings, "erased"));
        match finalized(&c, &mut net, &nobody, &message(FIRST, b"two"), &c.all()) {
            None => format!("{text}: no second finalization"),
            Some(two) => {
                let s1 = from_signatures(&one, &two).unwrap();
                format!("{text}: a forgery passes: {}", signs(&net.carded, &s1, &fresh_block()))
            }
        }
    };
    let all = |n| [play(n, false, true), play(n, true, true), play(n, false, false)];
    outcome("freshet-views-again", &[4, 10, 25].into_iter().flat_map(all).collect::<Vec<_>>());
}

/// The thief holds g whole states and leads. It shows each group of T - g honest parties a block of its own. Each g
/// has its own view of one session.
#[test]
fn whole_states_and_a_lead() {
    let play = |n: usize, counts: &[usize]| {
        let (c, mut net) = session(n, counts.len() + 1);
        let (all, last) = (c.all(), message(FIRST + counts.len() as u64, b"a block with no vote"));
        let one = |(view, &g): (u64, &usize)| {
            let thief = Thief::new(&c, &net, &all[..g]);
            let block = |(b, honest)| finalized(&c, &mut net, &thief, &message(view, &[b]), honest);
            let made: Vec<_> = (0u8..).zip(all[g..].chunks(c.setting.t - g)).filter_map(block).collect();
            let s1 = made.get(1).and_then(|two| from_signatures(&made[0], two));
            let gain = s1.is_some_and(|s1| signs(&net.carded, &s1, &last));
            format!(
                "N = {n}, states {g}: final blocks in one view {}, they give a forgery: {gain}",
                made.len()
            )
        };
        (FIRST..).zip(counts).map(one).collect::<Vec<_>>()
    };
    let mut got = [play(4, &[1, 2]), play(5, &[2, 3]), play(7, &[2, 3]), play(10, &[3, 4])].concat();
    got.extend(play(16, &[5, 6, 7, 8, 9, 10]));
    got.extend(play(25, &[8, 9, 12, 13, 14, 15, 16]));
    got.extend(play(100, &[33, 34, 50, 51, 55, 56, 66]));
    outcome("freshet-whole-states", &got);
}

/// A block is notarized. T - f honest parties are asked for finalize votes, and f others time out. One of the voters
/// is asked for a nullify vote too, before or after. On T nullify votes the honest parties take a block of the next
/// view that skips this one.
#[test]
fn a_nullify_vote_beside_a_finalize_vote() {
    let play = |n: usize, apart: bool, before: bool| {
        let (c, mut net) = session(n, 2);
        let (s, all, m) = (&c.setting, c.all(), message(FIRST, b"block"));
        let thief = Thief::new(&c, &net, &all[..s.f]);
        let votes = [thief.notarize(&net.table, &m), net.notarize(&c, &m, &all[s.f..s.t])].concat();
        let shown = notarization(s, &net.table, &m, &votes).unwrap();
        let place = if apart { SECOND_VOTE + 1 } else { SECOND_VOTE };
        let mut votes: Vec<_> =
            all[..s.f].iter().map(|&i| (i, thief.keys.sign(i, &nullify(FIRST)))).collect();
        let mut time_out = |net: &mut Net| {
            let vote = |&i: &usize| Some((i, net.hosts[i - 1].nullify(&c, FIRST, place).ok()?));
            votes.extend(all[s.t - 1..].iter().filter_map(vote));
        };
        if before {
            time_out(&mut net);
        }
        let second = [thief.finalize(&net.table, &m, &shown), net.finalize(&c, &m, &shown, &all[s.f..s.t])];
        let made = finalization(&c, &net.table, &m, &shown, &second.concat());
        let made = made.is_some_and(|bytes| passes(&net.carded, &m, &bytes));
        if !before {
            time_out(&mut net);
        }
        let (who, signatures): (Vec<_>, Vec<_>) = votes.into_iter().unzip();
        let void = c.members.check(s, &nullify(FIRST), s.t, &[head(s, &who), signatures.concat()].concat());
        let next = message(FIRST + 1, b"skips it");
        let skips = void && finalized(&c, &mut net, &thief, &next, &all[s.f..]).is_some();
        let (order, record) =
            (if before { "before" } else { "after" }, if apart { "two places" } else { "one place" });
        format!(
            "N = {n}, nullify {order}, {record} in the record: final {made}, nullified {void}, fork {}",
            made && skips
        )
    };
    let all = |n| [play(n, true, false), play(n, false, false), play(n, true, true), play(n, false, true)];
    outcome("freshet-nullify", &[4, 7, 10, 25].into_iter().flat_map(all).collect::<Vec<_>>());
}

/// The thief adds its own f votes to the first honest ones. The honest parties hold these honest votes alone. With one
/// vote fewer a receiver stops on the count, and tests/hiding.rs of the crate plays the best linear attack there.
#[test]
fn cheaters_see_early() {
    let play = |n: usize, less: usize| {
        let (c, mut net) = session(n, 2);
        let (s, all, m) = (&c.setting, c.all(), message(FIRST, b"block"));
        let (thief, honest) = (Thief::new(&c, &net, &all[..s.f]), &all[s.f..s.t - less]);
        let votes = net.notarize(&c, &m, honest);
        let theirs = notarization(s, &net.table, &m, &votes).is_some();
        let early = notarization(s, &net.table, &m, &[thief.notarize(&net.table, &m), votes].concat());
        let votes = net.notarize(&c, &m, &all);
        let shown = notarization(s, &net.table, &m, &votes).unwrap();
        let salt = early.is_some_and(|early| early[..s.claim_len()] == shown[..s.claim_len()]);
        let votes = net.finalize(&c, &m, &shown, honest);
        let theirs = theirs || finalization(&c, &net.table, &m, &shown, &votes).is_some();
        let votes = [thief.finalize(&net.table, &m, &shown), votes].concat();
        let signed =
            finalization(&c, &net.table, &m, &shown, &votes).is_some_and(|b| passes(&net.carded, &m, &b));
        let k = honest.len();
        format!(
            "N = {n}, honest votes {k}: cheaters hold the salt {salt}, the signature {signed}; the others {theirs}"
        )
    };
    let both = |n| [play(n, 0), play(n, 1)];
    outcome("freshet-early-sight", &[4, 5, 7, 10, 25].into_iter().flat_map(both).collect::<Vec<_>>());
}

/// The coordinator alone is corrupt. It lists the first entry for the second view too, and all vote honestly.
#[test]
fn numbers_that_do_not_rise() {
    let play = |n: usize| {
        let c = committee(n, Seeds::Fixed("numbers"));
        let twice = |request: &mut Vec<u8>| {
            let at = request.len() - 3 * ENTRY_LEN;
            request.copy_within(at..at + ENTRY_LEN, at + ENTRY_LEN);
        };
        let mut net = match prepare(&c, &shape(3, 3, 2, 1), twice) {
            Ok(net) => net,
            Err(why) => return format!("N = {n}: the parties refuse the table ({why:?})"),
        };
        let nobody = Thief::new(&c, &net, &[]);
        let mut made =
            |view| finalized(&c, &mut net, &nobody, &message(FIRST + view, b"block"), &c.all()).unwrap();
        let s1 = from_signatures(&made(0), &made(1)).unwrap();
        let gain = signs(&net.carded, &s1, &message(FIRST + 2, b"a block with no vote"));
        format!("N = {n}: two views sign on one nonce, a forgery passes: {gain}")
    };
    outcome("freshet-numbers", &[4, 10, 25].map(play));
}
