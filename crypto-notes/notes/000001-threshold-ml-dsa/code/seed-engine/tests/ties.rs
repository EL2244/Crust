//! Moves against the link. Each is refused under all rules, and works with one rule left out.
mod common;

use common::moves::*;
use common::programs::{Adder, Exact};
use common::{Moves, Turn, parties, terms};
use mldsa::{Q, ring};
use seed_engine::k::K;
use seed_engine::lab::Data;
use seed_engine::program::SUMS;
use seed_engine::run::Run;
use seed_engine::{fq, hash, rule};

const LANES: usize = 48;
const GAP: u32 = 1 << 21;

fn adder(n: usize, f: usize) -> Adder {
    Adder::new(&terms(n, f), parties(f, n, n), LANES).unwrap()
}

/// Leader s enters the bits of its residues plus these gaps.
fn shifted(a: &Adder, s: usize, me: usize, run: &mut Run, gaps: &[u32]) {
    if me == a.leaders[s] && run.done() == 0 {
        let xi = run.known_residues(a.summands[s].xi);
        let moved: Vec<_> = xi.iter().zip(gaps).map(|(&x, &g)| ring::add(x, g)).collect();
        a.enter(run, s, &moved);
    }
}

/// The last leader moves its notes so that the sums of the link hold.
fn fitted(a: &Adder, me: usize, run: &mut Run) {
    let (s, note) = (a.leaders.len() - 1, a.plan.dealers().last().unwrap().gaps);
    if me == a.leaders[s] && run.done() + 1 == a.plan.round(note) {
        let sum = |w: &Vec<u32>| w.iter().fold(0, |s, &l| ring::add(s, ring::mul(l, GAP)));
        let moves: Vec<_> = run.weights(a.ties[s].1).iter().map(sum).collect();
        let Data::Residues(e) = run.handed_mut(note) else { panic!("a note") };
        (0..SUMS).for_each(|t| e[t] = ring::sub(e[t], moves[t]));
    }
}

fn silent<'a>() -> Box<dyn FnMut(Turn) + 'a> {
    Box::new(|_| {})
}

#[test]
fn a_false_tie_with_true_lists() {
    let a = adder(5, 2);
    let enter = |me, run: &mut Run| shifted(&a, 1, me, run, &[GAP; LANES]);
    assert!(a.wrong(&pair(&a.terms, &a, rule::LINK_SUMS, 1, &enter, None, &silent)) > 40);
}

#[test]
fn a_false_exact_sum() {
    let e = Exact::new(&terms(5, 2), parties(2, 5, 5), 44).unwrap();
    let lie = || residues(&e, e.sum.0, 44, |x| ring::add(x, 1));
    assert_eq!(e.wrong(&pair(&e.terms, &e, rule::LINK_SUMS, 1, &NOBODY, None, &|| Box::new(lie()))), 44);
}

#[test]
fn a_false_term_of_an_exact_sum() {
    let e = Exact::new(&terms(3, 1), parties(1, 3, 3), 44).unwrap();
    let alter = |me, run: &mut Run| {
        if let (1, Data::Residues(term)) = (me, run.handed_mut(e.sum.0)) {
            term[7] = ring::add(term[7], 300);
        }
    };
    assert_eq!(e.wrong(&pair(&e.terms, &e, rule::LINK_SUMS, 1, &NOBODY, Some(&alter), &silent)), 1);
    let moves = Moves { rules: 0, enter: &NOBODY, alter: Some(&alter), lie: &mut |_| {} };
    assert_eq!(play(&e.terms, &e, 0, moves).passed(&[0, 2]), 0);
}

#[test]
fn notes_that_fit_the_residues() {
    let a = adder(5, 2);
    let enter = |me, run: &mut Run| shifted(&a, 1, me, run, &[GAP; LANES]);
    let alter = |me, run: &mut Run| fitted(&a, me, run);
    assert!(a.wrong(&pair(&a.terms, &a, rule::TREE_PRODUCTS, 1, &enter, Some(&alter), &silent)) > 40);
}

#[test]
fn the_lie_is_carried_down_the_tree_or_fitted_to_a_coin() {
    let a = adder(3, 1);
    for (fit, dropped) in [(false, rule::TREE_LAST), (true, rule::TREE_COINS)] {
        let enter = |me, run: &mut Run| {
            shifted(&a, 0, me, run, &[GAP; LANES]);
            if me == 2 {
                run.lie_in_tree(fit);
            }
        };
        let alter = |me, run: &mut Run| fitted(&a, me, run);
        let enter = |me, run: &mut Run| {
            if run.done() < a.plan.rounds() {
                enter(me, run)
            }
        };
        assert!(a.wrong(&pair(&a.terms, &a, dropped, 1, &enter, Some(&alter), &silent)) > 40);
    }
}

#[test]
fn ties_of_two_dealers_cancel() {
    let a = adder(5, 2);
    let enter = |me, run: &mut Run| {
        shifted(&a, 0, me, run, &[GAP / 16; LANES]);
        shifted(&a, 1, me, run, &[Q - GAP / 16; LANES]);
    };
    assert!(a.wrong(&pair(&a.terms, &a, rule::TIE_WEIGHTS, 1, &enter, None, &silent)) > 5);
}

/// Gaps on which the weights of a coin that is known ahead sum to zero.
fn kernel(rid: &[u8; 64]) -> Vec<u32> {
    let mut w = vec![vec![0; LANES]; SUMS];
    let key = hash::digest("seed-engine/coin", &[rid, &[1], &[0; 32]]);
    let mut bytes = vec![0; 2 * 1088];
    for (p, page) in bytes.chunks_mut(1088).enumerate() {
        hash::oracle("seed-engine/long", &[&key, &(p as u128).to_le_bytes()]).squeeze(page);
    }
    let strings = bytes.chunks(3).map(|b| u32::from_le_bytes([b[0], b[1], b[2] & 127, 0]));
    w.iter_mut().flatten().zip(strings.filter(|&x| x < Q)).for_each(|(to, x)| *to = x);
    for i in 0..SUMS {
        let over = fq::inverse(w[i][i]);
        let pivot: Vec<_> = w[i].iter().map(|&x| ring::mul(x, over)).collect();
        for t in 0..SUMS {
            let by = w[t][i];
            (0..LANES).for_each(|l| {
                w[t][l] = if t == i { pivot[l] } else { ring::sub(w[t][l], ring::mul(by, pivot[l])) }
            });
        }
    }
    let first = |row: &Vec<u32>| row[SUMS..].iter().fold(0, |s, &x| ring::sub(s, ring::mul(x, GAP)));
    w.iter().map(first).chain([GAP; LANES - SUMS]).collect()
}

#[test]
fn the_coordinator_names_the_first_coin() {
    let a = adder(3, 1);
    let enter = |me, run: &mut Run| shifted(&a, 0, me, run, &kernel(&run.rid()));
    let lie = || change(&a, a.plan.coins()[0], None, |b| b.fill(0));
    assert!(a.wrong(&pair(&a.terms, &a, rule::COIN_ROWS, 1, &enter, None, &|| Box::new(lie()))) > 30);
}

/// With true ties the tree holds for each coin, so only the row of the coin refuses a false one.
#[test]
fn the_coordinator_names_the_second_coin() {
    let a = adder(3, 1);
    let lie = || change(&a, a.plan.coins()[1], None, |b| b.fill(0));
    assert_eq!(a.wrong(&pair(&a.terms, &a, rule::COIN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()))), 0);
}

/// The last pair of the tree moves by t, which moves two rows by a t^2 + b t, a map that is linear over GF(2).
#[test]
fn the_last_pair_of_a_tree_cancels_false_carries() {
    let a = Adder::late(&terms(3, 1), parties(1, 3, 3), LANES, 8).unwrap();
    let (dealer, carry) = (a.plan.dealers().remove(0), a.carries[0]);
    assert_eq!(a.plan.round(dealer.list), a.plan.weighed());
    let alter = |me, run: &mut Run| {
        if me == 2 && run.done() + 1 == a.plan.weighed() {
            let (mut coins, last) = (ahead(a.plan.weighed(), &run.digest()), a.plan.weight_of(dealer.rows.1));
            let w: Vec<_> = (0..last + 1).map(|_| K::draw(&mut coins)).collect();
            let error = w[a.plan.weight_of(carry)].times(&K([(1 << 40) - 1, 0, 0, 0]));
            let Data::K(list) = run.values_mut(a.plan.parts_of(dealer.list).1.unwrap()) else {
                panic!("a list")
            };
            let n = list.len();
            let b = w[last - 1].times(&list[n - 2].plus(&list[n - 1])).plus(&w[last]);
            let unit = |i: usize| K(core::array::from_fn(|k| ((k == i / 64) as u64) << (i % 64)));
            let image = |u: K| u.times(&u).times(&w[last - 1]).plus(&u.times(&b));
            let t = solve(&(0..256).map(|i| image(unit(i))).collect::<Vec<_>>(), error).unwrap_or(K::ZERO);
            (list[n - 2], list[n - 1]) = (list[n - 2].plus(&t), list[n - 1].plus(&t));
        }
    };
    let lie = || flips(&a, carry);
    assert!(a.wrong(&pair(&a.terms, &a, rule::WEIGHTS, 6, &NOBODY, Some(&alter), &|| Box::new(lie()))) > 10);
}
