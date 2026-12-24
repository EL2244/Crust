//! A quorum opens, beside false rows and false accusations.
mod common;

use common::Collisions::{Granted, Searched};
use common::*;
use harness::seed::{Seeds, fixed};
use quorum_lock::field::{eval, point, weight};
use quorum_lock::search::first;
use quorum_lock::{Abort, K, MAX_N, Opened, TAG, Vote, hash};

const M: &[u8] = b"message";

fn all(votes: Vec<Vote>) -> Vec<Option<Vote>> {
    votes.into_iter().map(Some).collect()
}

/// The payloads of the parties from this index on have opened, wherever they voted.
fn assert_opened(w: &World, votes: &[Option<Vote>], opened: &Opened, from: usize) {
    for i in from..w.p.n() {
        assert_eq!(opened.payloads[i], votes[i].as_ref().map(|_| w.payloads[i].clone()));
    }
}

#[test]
fn a_quorum_opens_and_one_vote_less_does_not() {
    for n in [1, 2, 3, 4, 5, 6, 7, 10, 25, 100, 200] {
        let w = World::new(n, Seeds::Fixed("quorum"), 0);
        let mut votes = all(w.votes(M));
        // The silent parties are spread over the committee.
        let late: Vec<_> = (0..w.p.f()).map(|k| (3 * k + 1, votes[3 * k + 1].take().unwrap())).collect();
        let opened = w.open(M, &votes).unwrap();
        assert_eq!(opened.tests, 1);
        assert_opened(&w, &votes, &opened, 0);
        for (i, vote) in late {
            assert_eq!(vote.decrypt(&digest(M), i, &opened.keys), Some(w.payloads[i].clone()));
        }
        votes[0] = None;
        assert_eq!(w.open(M, &votes).err(), Some(Abort::Closed));
    }
}

#[test]
fn f_false_rows_cost_one_more_test_and_f_plus_one_keep_it_closed() {
    for n in [4, 7, 10, 12, 25, 100] {
        let w = World::new(n, Seeds::Fixed("false rows"), 0);
        let mut votes = w.votes(M);
        false_rows(&w, M, &mut votes, 0, Searched);
        let mut votes = all(votes);
        let opened = w.open(M, &votes).unwrap();
        assert_eq!(opened.tests, 2);
        assert_opened(&w, &votes, &opened, 0);
        votes[n - 1].as_mut().unwrap().row[0] = elem(0);
        assert_eq!(w.open(M, &votes).err(), Some(Abort::Closed));
    }
}

#[test]
fn a_false_row_above_the_lowest_t_costs_no_test() {
    let w = World::new(10, Seeds::Fixed("high"), 0);
    for (cheater, tests) in [(6, 2), (7, 1)] {
        let mut votes = all(w.votes(M));
        votes[cheater].as_mut().unwrap().row[0] = elem(0);
        assert_eq!(w.open(M, &votes).unwrap().tests, tests);
    }
}

#[test]
fn collisions_force_the_bound_on_tests_and_no_more() {
    for (n, tag, how) in [
        (4, 1, Searched),
        (7, 1, Searched),
        (10, 1, Searched),
        (10, TAG, Granted),
        (25, TAG, Granted),
        (100, TAG, Granted),
    ] {
        let w = World::weakened(n, K, tag, Seeds::Fixed("collisions"), 0);
        let mut votes = w.votes(M);
        false_rows(&w, M, &mut votes, most_collisions(&w.p), how);
        let votes = all(votes);
        let opened = w.open(M, &votes).unwrap();
        assert_eq!(opened.tests, w.p.f().div_ceil(2) + 2);
        assert_opened(&w, &votes, &opened, 0);
    }
}

#[test]
fn one_collision_more_stops_the_search() {
    for (n, tag, how) in [(4, 1, Searched), (7, 1, Searched), (25, TAG, Granted), (100, TAG, Granted)] {
        let w = World::weakened(n, K, tag, Seeds::Fixed("collisions"), 0);
        let mut votes = w.votes(M);
        false_rows(&w, M, &mut votes, most_collisions(&w.p) + 1, how);
        assert_eq!(w.open(M, &all(votes)).err(), Some(Abort::Closed));
    }
}

#[test]
fn a_false_polynomial_passes_2f_checks_and_is_not_kept() {
    for n in [4, 10, 25] {
        let w = World::new(n, Seeds::Fixed("checks"), 0);
        let (f, t, d) = (w.p.f(), w.p.t(), digest(M));
        let mut votes = w.votes(M);
        // One false row moves the first test to a polynomial that is true at f honest parties.
        votes[0].row = false_row(&votes[0].row, &(f..2 * f).collect::<Vec<_>>(), &elem(1));
        let rows: Vec<_> = (0..t).map(|j| (j, &votes[j].row[..])).collect();
        let moved = interpolate(n, &rows);
        for i in 0..f {
            votes[i].check =
                hash::check(&d, &votes[i].salt, i as u8 + 1, &eval(&moved, 0, 1, f + 1, point(i)));
        }
        assert_eq!((0..n).filter(|&i| votes[i].passes(&d, i, &moved)).count(), 2 * f);
        let votes = all(votes);
        let opened = w.open(M, &votes).unwrap();
        assert_ne!(opened.keys, moved);
        assert_opened(&w, &votes, &opened, f);
        assert!((0..f).all(|i| opened.payloads[i].is_none()));
    }
}

/// Cheaters at random places mix silence, false rows, collisions, false accusations and false checks.
#[test]
fn no_mix_of_lies_stops_a_quorum() {
    let mut seen = [0; 5];
    for round in 0..3000 {
        let coins: [u8; 512] = fixed("lies", round);
        let mut at = 0;
        let mut coin = |below: usize| {
            at += 1;
            coins[at - 1] as usize % below
        };
        let n = 4 + coin(10);
        let w = World::new(n, Seeds::Fixed("lies"), round);
        let (f, t, d) = (w.p.f(), w.p.t(), digest(M));
        let mut order: Vec<_> = (0..n).collect();
        for k in (1..n).rev() {
            order.swap(k, coin(k + 1));
        }
        let cheaters = order.split_off(n - coin(f + 1));
        let silent = order.split_off(t + coin(order.len() - t + 1));
        let (mut votes, collisions) =
            (w.votes(M), [0, 1, 1][coin(3)] * (most_collisions(&w.p) - coin(2) * coin(2)));
        for &j in &cheaters {
            if coin(3) > 0 {
                let exact = coin(f + 1).max(coin(f + 1));
                order.rotate_left(coin(3));
                votes[j].row = false_row(&votes[j].row, &order[..exact], &elem(j as u64));
                for &i in order[exact..exact + collisions].iter().chain(&cheaters) {
                    let tag = fitting_tag(&d, &votes[i], i, j, &votes[j].row, TAG);
                    votes[i].tags[j * TAG..(j + 1) * TAG].copy_from_slice(&tag);
                }
            }
            for i in 0..n {
                votes[j].tags[i * TAG] ^= (coin(8) < at_random(round)) as u8;
            }
            votes[j].check[0] ^= coin(2) as u8;
        }
        let mut votes = all(votes);
        for &i in &silent {
            votes[i] = None;
        }
        for &j in &cheaters {
            if coin(6) == 0 {
                votes[j] = None;
            }
        }
        let opened = w.open(M, &votes).unwrap();
        assert!(order.iter().all(|&i| opened.payloads[i].as_ref() == Some(&w.payloads[i])));
        assert!(opened.tests <= if collisions == 0 { 2 } else { f.div_ceil(2) + 2 });
        seen[opened.tests] += 1;
    }
    assert!(seen[1..].iter().all(|&runs| runs > 0) && seen[3] > 30, "{seen:?}");
}

/// How many of eight rows a cheater rejects falsely in this round.
fn at_random(round: u64) -> usize {
    [0, 0, 1, 2, 5][round as usize % 5]
}

#[test]
fn the_check_does_not_bind_the_ciphertext() {
    let w = World::new(4, Seeds::Fixed("ciphertext"), 0);
    let mut votes = all(w.votes(M));
    votes[2].as_mut().unwrap().ciphertext[0] ^= 1;
    let opened = w.open(M, &votes).unwrap();
    let mut altered = w.payloads[2].clone();
    altered[0] ^= 1;
    assert_eq!(opened.payloads[2], Some(altered));
}

#[test]
fn weights_of_the_first_members_sum_to_one() {
    let mut set = [false; MAX_N];
    (0..100).filter(|i| i % 4 != 1).for_each(|i| set[i] = true);
    let chosen = first(&set, 100, 67);
    let members: Vec<_> = (0..100).filter(|&i| chosen[i]).collect();
    assert_eq!((members.len(), members[66]), (67, 88));
    assert_eq!(members.iter().map(|&j| weight(&chosen, 100, j) as u64).sum::<u64>() % mldsa::Q as u64, 1);
}
