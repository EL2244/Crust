//! What stays closed, and the limits: rows on several messages, too few multipliers, and stolen shares.
mod common;

use common::*;
use harness::seed::Seeds;
use mldsa::Q;
use mldsa::ring::mul;
use quorum_lock::field::{Elem, ZERO, mul_add, point, scale_add};
use quorum_lock::{Abort, K, TAG, Vote, hash};

const ONE: Elem = [1, 0, 0, 0, 0, 0, 0, 0, 0];

fn times(a: &Elem, b: &Elem) -> Elem {
    mul_add(a, b, &ZERO)
}

fn power(a: &Elem, e: u32) -> Elem {
    (0..23).rev().fold(ONE, |r, bit| if e >> bit & 1 == 1 { times(&times(&r, &r), a) } else { times(&r, &r) })
}

/// The inverse in F. The product of the nine conjugates a^(q^i) lies in Z_q.
fn inverse(a: &Elem) -> Elem {
    let (mut conjugate, mut product) = (*a, ONE);
    for _ in 1..9 {
        conjugate = power(&conjugate, Q);
        product = times(&product, &conjugate);
    }
    times(&product, &power(&times(&product, a), Q - 2))
}

/// The best linear attack. The unknowns are all coefficients of the dealt polynomials, and each value that the
/// adversary sees is one linear equation, kept in echelon form with its value in the last place.
#[derive(Clone)]
struct Adversary<'a> {
    w: &'a World,
    known: Vec<(usize, Vec<Elem>)>,
}

impl<'a> Adversary<'a> {
    /// It holds the stored shares of these parties.
    fn new(w: &'a World, stolen: &[usize]) -> Adversary<'a> {
        let (mut a, width, t) = (Adversary { w, known: Vec::new() }, w.p.f() + 1, w.p.t());
        for &i in stolen {
            let (rows, columns) = w.stolen(i);
            for k in 0..=w.terms {
                let mut alone = vec![ZERO; w.terms + 1];
                alone[k] = ONE;
                for e in 0..width {
                    a.learn(a.form(&alone, &powers(point(i), t), &unit(e, width), rows[k * width + e]));
                }
                for l in 0..t {
                    a.learn(a.form(&alone, &unit(l, t), &powers(point(i), width), columns[k * t + l]));
                }
            }
        }
        a
    }

    /// The form that takes alpha_k x_l y_e times the coefficient of X^l Y^e in the polynomial k.
    fn form(&self, alpha: &[Elem], x: &[u32], y: &[u32], value: Elem) -> Vec<Elem> {
        let each =
            |a: Elem| x.iter().flat_map(move |&x| y.iter().map(move |&y| scale_add(&a, mul(x, y), &ZERO)));
        alpha.iter().copied().flat_map(each).chain([value]).collect()
    }

    fn alpha(&self, message: &[u8]) -> Vec<Elem> {
        [ONE].into_iter().chain(hash::multipliers(&digest(message))).take(self.w.terms + 1).collect()
    }

    fn reduce(&self, mut row: Vec<Elem>) -> Vec<Elem> {
        for (pivot, known) in &self.known {
            if row[*pivot] != ZERO {
                let minus = scale_add(&row[*pivot], Q - 1, &ZERO);
                for (a, b) in row.iter_mut().zip(known).filter(|(_, b)| **b != ZERO) {
                    *a = mul_add(b, &minus, a);
                }
            }
        }
        row
    }

    fn learn(&mut self, row: Vec<Elem>) {
        let row = self.reduce(row);
        match row[..row.len() - 1].iter().position(|a| *a != ZERO) {
            Some(pivot) => {
                let scale = inverse(&row[pivot]);
                self.known.push((pivot, row.iter().map(|a| times(a, &scale)).collect()));
            }
            None => assert_eq!(row[row.len() - 1], ZERO, "the equations agree"),
        }
    }

    /// It sees the vote of party i.
    fn see(&mut self, i: usize, message: &[u8], vote: &Vote) {
        let (width, x) = (self.w.p.f() + 1, powers(point(i), self.w.p.t()));
        for e in 0..width {
            self.learn(self.form(&self.alpha(message), &x, &unit(e, width), vote.row[e]));
        }
    }

    /// Whether what it knows fixes the key of party i. If so, the key must open the true payload.
    fn reads(&self, i: usize, message: &[u8], vote: &Vote) -> bool {
        let (zero, y) = (unit(0, self.w.p.t()), powers(point(i), self.w.p.f() + 1));
        let mut row = self.reduce(self.form(&self.alpha(message), &zero, &y, ZERO));
        let key = scale_add(&row.pop().unwrap(), Q - 1, &ZERO);
        let fixed = row.iter().all(|a| *a == ZERO);
        assert_eq!(vote.decrypt(&digest(message), i, &[key]), fixed.then(|| self.w.payloads[i].clone()));
        fixed
    }

    /// Honest parties vote as told, where None abstains. It gives the voters whose payloads the adversary reads.
    fn split(&self, honest: &[usize], choice: &[Option<u8>]) -> Vec<usize> {
        let cast = |(&i, m): (&usize, &Option<u8>)| m.map(|m| (i, [m], self.w.vote(i, &[m])));
        let votes: Vec<_> = honest.iter().zip(choice).filter_map(cast).collect();
        let mut a = self.clone();
        votes.iter().for_each(|(i, m, vote)| a.see(*i, m, vote));
        votes.iter().filter(|(i, m, vote)| a.reads(*i, m, vote)).map(|v| v.0).collect()
    }
}

fn powers(x: u32, count: usize) -> Vec<u32> {
    std::iter::successors(Some(1), |&y| Some(mul(y, x))).take(count).collect()
}

fn unit(place: usize, count: usize) -> Vec<u32> {
    (0..count).map(|k| (k == place) as u32).collect()
}

/// Each way in which the honest parties can vote for three messages, or abstain if that is allowed.
fn choices(voters: usize, abstain: bool) -> Vec<Vec<Option<u8>>> {
    let base = 3 + abstain as usize;
    let digit = |code: usize, k: usize| (code / base.pow(k as u32) % base) as u8;
    (0..base.pow(voters as u32))
        .map(|c| (0..voters).map(|k| Some(digit(c, k)).filter(|&m| m < 3)).collect())
        .collect()
}

/// The natural attempt: T rows, the last ones cast on another message, interpolated as if they belonged together.
fn opened_by_mixing(w: &World, others: usize) -> usize {
    let message = |i: usize| -> &[u8] { if i + others < w.p.t() { b"left" } else { b"right" } };
    let votes: Vec<_> = (0..w.p.t()).map(|i| w.vote(i, message(i))).collect();
    let keys =
        interpolate(w.p.n(), &votes.iter().enumerate().map(|(i, v)| (i, &v.row[..])).collect::<Vec<_>>());
    let opens = |i: usize| votes[i].decrypt(&digest(message(i)), i, &keys) == Some(w.payloads[i].clone());
    (0..w.p.t()).filter(|&i| opens(i)).count()
}

#[test]
fn rows_on_two_messages_do_not_combine_unless_the_multipliers_are_dropped() {
    for n in [4, 25, 100] {
        let (design, control) =
            (World::new(n, Seeds::Fixed("mix"), 0), World::weakened(n, 0, TAG, Seeds::Fixed("mix"), 0));
        let t = design.p.t();
        assert_eq!(opened_by_mixing(&design, 0), t);
        for others in [1, t / 2, t - 1] {
            assert_eq!(opened_by_mixing(&design, others), 0);
            assert_eq!(opened_by_mixing(&control, others), t);
        }
    }
}

#[test]
fn a_vote_for_another_message_does_not_fill_a_quorum() {
    for n in [4, 25, 100] {
        let w = World::new(n, Seeds::Fixed("fill"), 0);
        let mut votes: Vec<_> = (0..n).map(|i| (i < w.p.t()).then(|| w.vote(i, b"left"))).collect();
        assert!(w.open(b"left", &votes).is_ok());
        for i in w.p.t() - 1..n {
            votes[i] = Some(w.vote(i, b"right"));
        }
        assert_eq!(w.open(b"left", &votes).err(), Some(Abort::Closed));
        assert_eq!(w.open(b"right", &votes).err(), Some(Abort::Closed));
    }
}

#[test]
fn the_best_linear_attack_reads_full_messages_alone() {
    for (n, corrupt, abstain) in [(4, &[][..], true), (4, &[1][..], true), (7, &[5, 6][..], false)] {
        let honest: Vec<_> = (0..n).filter(|i| !corrupt.contains(i)).collect();
        let (design, control) =
            (World::new(n, Seeds::Fixed("span"), 0), World::weakened(n, 0, TAG, Seeds::Fixed("span"), 0));
        let (attack, on_control) = (Adversary::new(&design, corrupt), Adversary::new(&control, corrupt));
        let needed = design.p.t() - corrupt.len();
        for choice in choices(honest.len(), abstain) {
            let voters = |of: &dyn Fn(u8) -> bool| -> Vec<usize> {
                honest.iter().zip(&choice).filter(|(_, m)| m.is_some_and(of)).map(|v| *v.0).collect()
            };
            let full = |m: u8| choice.iter().filter(|c| **c == Some(m)).count() >= needed;
            assert_eq!(attack.split(&honest, &choice), voters(&full));
            let enough = voters(&|_| true).len() >= needed;
            assert_eq!(on_control.split(&honest, &choice), voters(&|_| enough));
        }
    }
}

/// Party 2f + 1 votes alone, and two sets of f parties that are closed under i -> 2f + 1 - i vote for other messages.
#[test]
fn one_multiplier_falls_to_three_messages_and_two_do_not() {
    for f in [2, 4] {
        let (n, honest) = (3 * f + 1, (0..2 * f + 1).collect::<Vec<_>>());
        let side = |i: usize| if i == 2 * f { 0 } else { 1 + (i.min(2 * f - 1 - i) % 2) as u8 };
        let choice: Vec<_> = honest.iter().map(|&i| Some(side(i))).collect();
        for (terms, read) in [(1, true), (2, false), (K, false)] {
            let w = World::weakened(n, terms, TAG, Seeds::Fixed("three"), 0);
            let attack = Adversary::new(&w, &(2 * f + 1..n).collect::<Vec<_>>());
            assert_eq!(attack.split(&honest, &choice).contains(&(2 * f)), read);
        }
    }
}

#[test]
fn f_plus_one_stolen_shares_open_a_lone_vote_and_f_do_not() {
    for n in [4, 7, 10] {
        let w = World::new(n, Seeds::Fixed("theft"), 0);
        let thieves: Vec<_> = (1..w.p.f() + 2).collect();
        assert_eq!(Adversary::new(&w, &thieves).split(&[0], &[Some(0)]), [0]);
        assert_eq!(Adversary::new(&w, &thieves[1..]).split(&[0], &[Some(0)]), []);
    }
}

/// At larger sizes the thief interpolates the first coefficient of each stolen column, at the victim's point.
#[test]
fn the_theft_needs_six_elements_of_each_share() {
    for n in [25, 100] {
        let w = World::new(n, Seeds::Fixed("theft"), 0);
        let (vote, d, t) = (w.vote(0, b"lone"), digest(b"lone"), w.p.t());
        let alpha = hash::multipliers(&d);
        let own_key = |i: usize| {
            let columns = w.stolen(i).1;
            (0..K).fold(columns[0], |sum, k| mul_add(&columns[(k + 1) * t], &alpha[k], &sum))
        };
        // Party i + 1 lies at distance i from the victim, so weights at 0 of the points i serve.
        let guess = |count: usize| {
            let keys: Vec<_> = (1..=count).map(|i| [own_key(i)]).collect();
            interpolate(n, &keys.iter().enumerate().map(|(k, key)| (k, &key[..])).collect::<Vec<_>>())
        };
        assert_eq!(vote.decrypt(&d, 0, &guess(w.p.f() + 1)), Some(w.payloads[0].clone()));
        assert_eq!(vote.decrypt(&d, 0, &guess(w.p.f())), None);
    }
}

#[test]
fn a_party_that_locks_twice_counts_as_corrupt() {
    let w = World::new(4, Seeds::Fixed("twice"), 0);
    let mut attack = Adversary::new(&w, &[3]);
    let lone = w.vote(0, b"left");
    attack.see(0, b"left", &lone);
    attack.see(1, b"right", &w.vote(1, b"right"));
    assert!(!attack.reads(0, b"left", &lone));
    attack.see(1, b"left", &w.vote(1, b"left"));
    assert!(attack.reads(0, b"left", &lone));
}

#[test]
fn the_ring_is_a_field() {
    let u = [0, 1, 0, 0, 0, 0, 0, 0, 0];
    let frobenius = |a: Elem, count: usize| (0..count).fold(a, |a, _| power(&a, Q));
    // Rabin's test: U^(q^9) = U, and U^(q^3) - U is a unit, here a nonzero multiple of U.
    assert_eq!(frobenius(u, 9), u);
    let third = frobenius(u, 3);
    assert!(third[1] > 1 && (0..9).all(|k| k == 1 || third[k] == 0));
    assert_eq!(power(&u, 9), scale_add(&ONE, 10, &ZERO));
    let cube = |a: u32| power(&scale_add(&ONE, a, &ZERO), (Q - 1) / 3) == ONE;
    assert!(!cube(10) && cube(8));
    assert!((0..20).all(|k| times(&elem(k), &inverse(&elem(k))) == ONE));
}
