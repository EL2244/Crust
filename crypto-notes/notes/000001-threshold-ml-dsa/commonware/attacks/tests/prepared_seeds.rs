//! Corrupt leaders and a thief of disks against the seeds of chain-prepared, on true tables and fields. Both plays leave
//! out the engine and the list beside each field. In the first, an honest voter sends its field with its notarize vote
//! on the proposal that it is shown, and with its nullify vote at the timeout, and the seed before draws the leader.
#![cfg(feature = "prepared")]

#[path = "../../prepared/tests/single/mod.rs"]
mod single;

use chain_attacks::played;
use chain_prepared::{Opened, Prepared, elector::leader, mocks, service};
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::certificate::Scheme as _;
use commonware_parallel::Sequential;
use commonware_utils::{non_empty, test_rng};
use single::*;
use std::sync::Arc;
use varve::Plan;

const VIEWS: u64 = 4000;

/// The seed that these votes open, if they are a quorum.
fn opened(voters: &[&Side], subject: impl Fn() -> Subject<'static, Digest>) -> Option<[u8; 32]> {
    let votes: Vec<_> = voters.iter().map(|voter| voter.sign(subject()).unwrap()).collect();
    voters[0].assemble(non_empty![@votes.into_iter()], &Sequential).ok()?.seed
}

/// The last f members want seeds whose first bit is 1. A leader among them shows its block to f + 1 honest voters, and
/// opens the seed from their fields and those of the cheaters. If drops, it keeps the cheaters' votes back on a 0, so
/// that the view ends in a nullification. Gives the share of such seeds in thousandths, by height and by view.
fn shares(n: usize, drops: bool) -> (usize, usize) {
    let keys = Keys::new(&mut test_rng(), n as u16, Plan::plain(VIEWS as usize), &[], 0);
    let all: Vec<Side> = (0..n).map(|i| keys.side(i)).collect();
    let f = (n - 1) / 3;
    let (honest, cheaters) = all.split_at(n - f);
    let (mut by_height, mut by_view, mut next) = (Vec::new(), Vec::new(), 0);
    for view in 1..=VIEWS {
        let block: &'static _ = Box::leak(Box::new(proposal(view, 0)));
        let notarize = || Subject::Notarize { proposal: block };
        let nullify = || Subject::Nullify { round: round(view) };
        let mut stands = true;
        if next >= n - f {
            let shown: Vec<&Side> = honest[..f + 1].iter().collect();
            assert_eq!(opened(&shown, notarize), None, "honest voters form no certificate alone");
            let early = opened(&shown.into_iter().chain(cheaters).collect::<Vec<_>>(), notarize).unwrap();
            stands = !drops || early[0] & 1 == 1;
        }
        let voters: Vec<&Side> = honest.iter().collect();
        let seed = if stands { opened(&voters, notarize) } else { opened(&voters, nullify) }.unwrap();
        by_view.push(seed[0] & 1);
        by_height.extend(stands.then_some(seed[0] & 1));
        next = leader(&seed, n as u32).get() as usize;
    }
    let share = |bits: &[u8]| 1000 * bits.iter().filter(|bit| **bit == 1).count() / bits.len();
    (share(&by_height), share(&by_view))
}

/// A height takes the wanted bit with chance p = 1/2 + (f / N) p / 2, so p = N / (2N - f).
#[test]
fn a_seed_by_height_is_biased_and_a_seed_by_view_is_not() {
    for (n, wanted) in [(4, [(571, 497), (497, 497)]), (7, [(584, 502), (502, 502)])] {
        let formula = 1000 * n / (2 * n - (n - 1) / 3);
        for (drops, wanted) in [true, false].into_iter().zip(wanted) {
            let line = |(height, view)| format!("{height} by height, {view} by view");
            let how = if drops {
                format!("leaders drop views (formula {formula})")
            } else {
                "no view is dropped".into()
            };
            let name = format!("seeds with the wanted bit in 1,000 at N = {n}, {how}");
            played(&name, &line(shares(n, drops)), &line(wanted));
        }
    }
}

/// A thief has read so many disks of honest members, and f members cheat. A later session of the same members runs
/// with all of them present, on the keys for sessions that the thief read or on new ones at the honest members. The
/// thief makes no join in their names. It forms fields from these disks, the cheaters' keys and the public table.
/// Gives how many of 16 seeds it opens with no honest vote.
fn opened_from_disks(n: usize, disks: usize, renewed: bool) -> String {
    let (f, plan) = ((n - 1) / 3, Plan::plain(16));
    let keys = |term: u8, j: usize| service::identity(&[term + 2 * j as u8; 32]);
    let term = |j| u8::from(renewed && j >= f);
    let (running, listings): (Vec<_>, Vec<_>) = (0..n).map(|j| keys(term(j), j)).unzip();
    let setup = service::setup(plan, &[0; 48], EPOCH.get(), &listings).unwrap();
    let done = mocks::session(&setup, &running, &[], 1);
    let prepared = Arc::new(Prepared { setup: setup.into(), table: done.table });
    let parties = Keys::new(&mut test_rng(), n as u16, plan, &[], 0).parties;
    let side = |j: usize, held| {
        let voter = varve::lab::voter(held, j as u16 + 1, &prepared.table.head, &prepared.table.capsules);
        let members = parties[j].voters().participants().clone();
        Side::new(EPOCH, members, parties[j].me(), prepared.clone(), voter, Opened::default()).unwrap()
    };
    let read: Vec<_> = (0..f + disks).map(|j| keys(0, j).0).collect();
    let thief: Vec<Side> = read.iter().enumerate().map(|(j, held)| side(j, held)).collect();
    let honest: Vec<Side> = (f..n).map(|j| side(j, &running[j])).collect();
    let hit = |view: &u64| {
        let nullify = || Subject::<Digest>::Nullify { round: round(*view) };
        let fields: Vec<_> = thief.iter().filter_map(|side| side.sign(nullify())).collect();
        let early = thief[0].assemble(non_empty![@fields.into_iter()], &Sequential).ok().and_then(|c| c.seed);
        early.is_some() && early == opened(&honest.iter().collect::<Vec<_>>(), nullify)
    };
    format!("{} of 16", (1..=16).filter(hit).count())
}

#[test]
fn disks_that_were_read_once_open_later_seeds() {
    for (n, f) in [(4, 1), (7, 2)] {
        let name = |how| {
            format!("seeds of a later table that a passive thief opens beside f cheaters, N = {n}, {how}")
        };
        played(&name("f + 1 disks, lasting keys"), &opened_from_disks(n, f + 1, false), "16 of 16");
        played(&name("f disks, lasting keys"), &opened_from_disks(n, f, false), "0 of 16");
        played(&name("f + 1 disks, keys drawn for the term"), &opened_from_disks(n, f + 1, true), "0 of 16");
    }
}
