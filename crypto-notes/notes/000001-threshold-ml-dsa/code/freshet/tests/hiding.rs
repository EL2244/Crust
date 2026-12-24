//! What stays closed, with controls in which one part of the design is taken out.
mod common;
use common::lie::*;
use common::*;
use freshet::decode::nearest;
use freshet::setting::LOCKS;
use freshet::table::extension;
use freshet::{Abort, Claim, SALT_LEN, Setting, Shares, label};
use harness::seed::Seeds;
use mldsa::Q;
use mldsa::encode::unpack;
use mldsa::ring::{add, intt, mul, ntt, sub};
use quorum_lock::field::{BYTES, Elem, ZERO, decode, mul_add, scale_add};
use range_keys::share::{inner, inverse as inverse_mod_q};
use range_keys::wire::put_values;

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

fn powers(x: usize, count: usize) -> Vec<u32> {
    std::iter::successors(Some(1), |&y| Some(mul(y, x as u32))).take(count).collect()
}

fn unit(place: usize, count: usize) -> Vec<u32> {
    (0..count).map(|k| (k == place) as u32).collect()
}

/// The best linear attack on one lock. The unknowns are the coefficients of the rows at the base, and each value that
/// the adversary sees is one equation, kept in echelon form with its value in the last place.
#[derive(Clone)]
struct Adversary {
    s: Setting,
    extend: Vec<Vec<u32>>,
    known: Vec<(usize, Vec<Elem>)>,
}

impl Adversary {
    /// It holds the records of these parties, from polynomial from on.
    fn new(session: &Session, stolen: &[usize], from: usize, count: usize) -> Adversary {
        let s = session.table.setting.clone();
        let mut a = Adversary { extend: extension(&s, &session.table.base), s: s.clone(), known: Vec::new() };
        for &i in stolen {
            let record = &session.holdings[i - 1].bytes()[record_at(&session.table, 0)..];
            for k in 0..count {
                let alone: Vec<Elem> = (0..count).map(|j| if j == k { ONE } else { ZERO }).collect();
                a.see(i, &alone, &decode(record, s.row_len() * (from + k), s.f + 1).unwrap());
                for (b, value) in decode(record, column_at(&s, from + k), s.t).unwrap().iter().enumerate() {
                    a.learn(form(&alone, &unit(b, s.t), &powers(i, s.f + 1), *value));
                }
            }
        }
        a
    }

    fn reduce(&self, mut row: Vec<Elem>) -> Vec<Elem> {
        for (pivot, known) in &self.known {
            if row[*pivot] != ZERO {
                let minus = scale_add(&row[*pivot], Q - 1, &ZERO);
                row.iter_mut().zip(known).for_each(|(a, b)| *a = mul_add(b, &minus, a));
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

    /// It sees a row of party i. The dealer's base is the first T parties.
    fn see(&mut self, i: usize, alpha: &[Elem], row: &[Elem]) {
        let x = if i <= self.s.t { unit(i - 1, self.s.t) } else { self.extend[i].clone() };
        for e in 0..self.s.f + 1 {
            self.learn(form(alpha, &x, &unit(e, self.s.f + 1), row[e]));
        }
    }

    /// The value at (0, i), if what it knows fixes that value.
    fn reads(&self, i: usize, alpha: &[Elem]) -> Option<Elem> {
        let mut row = self.reduce(form(alpha, &self.extend[0], &powers(i, self.s.f + 1), ZERO));
        let key = scale_add(&row.pop().unwrap(), Q - 1, &ZERO);
        row.iter().all(|a| *a == ZERO).then_some(key)
    }
}

fn form(alpha: &[Elem], x: &[u32], y: &[u32], value: Elem) -> Vec<Elem> {
    let each = |a: Elem| x.iter().flat_map(move |&x| y.iter().map(move |&y| scale_add(&a, mul(x, y), &ZERO)));
    alpha.iter().copied().flat_map(each).chain([value]).collect()
}

fn reload(s: &mut Session, i: usize, change: impl Fn(&mut Vec<u8>)) {
    let mut bytes = s.holdings[i - 1].bytes().to_vec();
    change(&mut bytes);
    s.holdings[i - 1] = fresh(&s.table, i, &bytes).unwrap();
}

/// Clears the two polynomials that the multipliers take, so that rows no longer depend on the block.
fn unbind(c: &Committee, s: &mut Session) {
    let (at, row, column) = (record_at(&s.table, 0), c.setting.row_len(), BYTES * c.setting.t);
    for i in c.all() {
        reload(s, i, |bytes| {
            bytes[at + row..at + 3 * row].fill(0);
            bytes[at + LOCKS * row + column..at + LOCKS * row + 3 * column].fill(0);
        });
    }
}

/// Honest parties vote on three blocks or abstain. It counts the cases in which the salt of a block that can still be
/// notarized is fixed before T - f honest votes are on it.
fn early_salts(n: usize, bound: bool) -> usize {
    let c = committee(n, Seeds::Fixed("split"));
    let (mut s, f, t) = (session(&c, 1, 1), c.setting.f, c.setting.t);
    let corrupt: Vec<usize> = (0..f).map(|k| 2 + 3 * k).collect();
    let honest: Vec<usize> = c.all().into_iter().filter(|i| !corrupt.contains(i)).collect();
    if !bound {
        unbind(&c, &mut s);
    }
    let count = if bound { 3 } else { 1 };
    let start = Adversary::new(&s, &corrupt, 0, count);
    let block = |b: usize| message(FIRST, &[b as u8]);
    let tab = s.table.tab;
    let dig = |b: usize| label::digest(&tab, &block(b));
    let alpha = |b| [ONE].into_iter().chain(label::multipliers(&dig(b))).take(count).collect::<Vec<_>>();
    let mut early = 0;
    for code in 0..4usize.pow(honest.len() as u32) {
        let choice = |k: usize| code / 4usize.pow(k as u32) % 4;
        let mut a = start.clone();
        for (k, &i) in honest.iter().enumerate().filter(|(k, _)| choice(*k) < 3) {
            reload(&mut s, i, |_| ());
            let vote = s.holdings[i - 1].notarize(&s.table, &block(choice(k))).unwrap();
            a.see(i, &alpha(choice(k)), &row_of(&c.setting, 0, &vote));
        }
        let on = (0..honest.len()).filter(|&k| choice(k) == 0).count();
        let elsewhere = (0..honest.len()).filter(|&k| choice(k) == 1 || choice(k) == 2).count();
        let read = a.reads(honest[0], &alpha(0));
        if let Some(key) = read {
            assert_eq!(key, first_key(&s.table, &s.holdings[honest[0] - 1], 0, &dig(0)));
        }
        assert!(on < t - f || read.is_some());
        early += usize::from(read.is_some() && on < t - f && honest.len() - elsewhere >= t - f);
    }
    early
}

#[test]
fn split_votes_open_no_salt_early_unless_the_lock_is_unbound() {
    for n in [4, 5, 7] {
        assert_eq!(early_salts(n, true), 0);
        assert!(early_salts(n, false) > 0);
    }
}

#[test]
fn f_honest_finalize_votes_sign_nothing_unless_shares_are_in_the_clear() {
    for n in [10, 16] {
        let c = committee(n, Seeds::Fixed("skipped"));
        let (mut s, f, m) = (session(&c, 1, 1), c.setting.f, message(FIRST, b"block"));
        let (notarization, _) = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap();
        let opened = open(&c, &m, &notarization);
        let votes = second_votes(&mut s, &m, &opened, &c.all());
        assert!(gather_second(&s.table, &m, &opened, &votes[..2 * f].to_vec(), 0).1.is_none());
        let mut a = Adversary::new(&s, &c.all()[..f], 3, 1);
        votes[f..2 * f].iter().for_each(|(i, vote)| a.see(*i, &[ONE], &row_of(&c.setting, 1, vote)));
        assert!(a.reads(f + 1, &[ONE]).is_none());
        let (mut shares, made) = gather_second(&s.table, &m, &opened, &votes, 0);
        let made = made.unwrap();
        let keys = shares.tally.open(&c.setting, &c.all()).unwrap().to_vec();
        if c.setting.t == 2 * f + 1 {
            a.see(2 * f + 1, &[ONE], &row_of(&c.setting, 1, &votes[2 * f].1));
            assert_eq!(a.reads(f + 1, &[ONE]), Some(freshet::lock::value_at(&keys, f + 1)));
        }
        let few = c.setting.degree + 1;
        assert!(few <= 2 * f);
        let clear = in_clear(&c.setting, &label::digest(&s.table.tab, &m), &keys, &votes);
        let points: Vec<u32> = (1..=few as u32).collect();
        let hidden: Vec<_> = votes[..few].iter().map(|v| padded(&c.setting, &v.1)).collect();
        assert!(sign_from(&s.table, &opened, &points, &hidden).is_none());
        let mut early = sign_from(&s.table, &opened, &points, &clear[..few]).unwrap();
        early[..SALT_LEN].copy_from_slice(&made.bytes[..SALT_LEN]);
        assert_final(&s, &m, &early);
    }
}

/// The two notarizations that two sets of f + 1 honest parties give beside the f liars.
fn two_notarizations(c: &Committee, s: &mut Session, m: &[u8]) -> [Vec<u8>; 2] {
    let (f, dig) = (c.setting.f, label::digest(&s.table.tab, m));
    let all = c.all();
    let (liars, honest) = all.split_at(f);
    [&honest[..f + 1], &honest[f..]].map(|group| {
        let keys: Vec<Elem> =
            group.iter().map(|&i| first_key(&s.table, &s.holdings[i - 1], 0, &dig)).collect();
        let votes = first_votes(s, m, group);
        forged(c, &s.table.tab, m, &through(&c.setting, group, &keys), &votes, liars)
    })
}

#[test]
fn a_point_off_its_polynomial_gives_two_salts_and_two_salts_give_a_share() {
    for n in [4, 10] {
        let c = committee(n, Seeds::Fixed("degree"));
        let (mut s, m) = (session(&c, 1, 1), message(FIRST, b"block"));
        let [one, two] = two_notarizations(&c, &mut s, &m);
        assert_eq!(one[..c.setting.claim_len()], two[..c.setting.claim_len()]);
        let at = record_at(&s.table, 0) + column_at(&c.setting, 0);
        reload(&mut s, n, |bytes| bytes[at] ^= 1);
        let [one, two] = two_notarizations(&c, &mut s, &m);
        assert_ne!(one[..c.setting.claim_len()], two[..c.setting.claim_len()]);
        let [one, two] = [one, two].map(|x| Claim::check(&c.setting, &c.members, &m, &x).unwrap());

        let victim = c.setting.f + 1;
        let first = s.holdings[victim - 1].finalize(&s.table, &m, &one).unwrap();
        assert_eq!(s.holdings[victim - 1].finalize(&s.table, &m, &one), Ok(first.clone()));
        assert_eq!(s.holdings[victim - 1].finalize(&s.table, &m, &two), Err(Abort::Voted));
        reload(&mut s, victim, |_| ());
        let second = s.holdings[victim - 1].finalize(&s.table, &m, &two).unwrap();
        let (first, second) = (padded(&c.setting, &first), padded(&c.setting, &second));
        let (c1, c2) = (one.challenge(&s.table).unwrap().c, two.challenge(&s.table).unwrap().c);
        let mut gap: [u32; 256] = std::array::from_fn(|j| sub(first[j], second[j]));
        let mut by: [u32; 256] = std::array::from_fn(|j| sub(c1[j], c2[j]));
        ntt(&mut gap);
        ntt(&mut by);
        let mut share: [u32; 256] = std::array::from_fn(|j| mul(gap[j], inverse_mod_q(by[j])));
        intt(&mut share);
        assert_eq!(share, unpack(s.holdings[victim - 1].bytes(), 97, 23));
    }
}

#[test]
fn weights_that_were_shown_hide_no_later_share() {
    let c = committee(10, Seeds::Fixed("weights"));
    let (mut s, all, m) = (session(&c, 1, 1), c.all(), message(FIRST, b"block"));
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &all, |_, _| ()).unwrap().0);
    let votes = second_votes(&mut s, &m, &opened, &all);
    let (dig, (mut shares, _)) =
        (label::digest(&s.table.tab, &m), gather_second(&s.table, &m, &opened, &votes, 0));
    let keys = shares.tally.open(&c.setting, &all).unwrap().to_vec();
    let mut shown = vec![0];
    for (i, values) in in_clear(&c.setting, &dig, &keys, &votes).iter().enumerate() {
        shown.push(i as u8 + 1);
        put_values(&mut shown, values);
    }
    let weights = |known: &[u8]| label::private(&[1; 32], &dig, known, 3);
    let one = |w: Vec<u32>| [w[1], sub(0, w[0]), 0];
    // The last lie passes both mixes if the weights follow from the number of the mix alone.
    let (a, b) = (weights(&[0]), weights(&[1]));
    let both =
        [0, 1, 2].map(|k| sub(mul(a[(k + 1) % 3], b[(k + 2) % 3]), mul(a[(k + 2) % 3], b[(k + 1) % 3])));
    for lie in [one(weights(&shown)), one(weights(&[])), one(weights(&[10])), both] {
        let mut votes = votes.clone();
        let mut values = padded(&c.setting, &votes[0].1);
        (0..3).for_each(|k| values[k] = add(values[k], lie[k]));
        let len = votes[0].1.len() - c.setting.share_len();
        votes[0].1.truncate(len);
        put_values(&mut votes[0].1, &values);
        let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
        votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
        let made = shares.assemble(&s.table, &opened, &[1; 32], &all);
        assert_eq!(made.clone().unwrap().1, [1]);
        assert_eq!(shares.assemble(&s.table, &opened, &[1; 32], &all), made);
    }
}

/// A liar that knows the coins searches for a false share that passes the first mix, which takes about q hash calls.
/// The search here begins at a shift that passes, so it ends at once.
#[test]
fn a_share_that_passes_one_mix_is_caught_by_the_second() {
    let c = committee(4, Seeds::Fixed("collision"));
    let (mut s, all, m) = (session(&c, 1, 1), c.all(), message(FIRST, b"block"));
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &all, |_, _| ()).unwrap().0);
    let mut votes = second_votes(&mut s, &m, &opened, &all);
    let (dig, (mut shares, _)) =
        (label::digest(&s.table.tab, &m), gather_second(&s.table, &m, &opened, &votes, 0));
    let keys = shares.tally.open(&c.setting, &all).unwrap().to_vec();
    let clear = in_clear(&c.setting, &dig, &keys, &votes);
    let moved = |values: &[u32], x, y| [&[add(values[0], x), add(values[1], y)], &values[2..]].concat();
    let mut rest = Vec::new();
    for i in 1..4 {
        rest.push(i as u8 + 1);
        put_values(&mut rest, &clear[i]);
    }
    let passes = |x, y| {
        let mut shown = vec![0, 1];
        put_values(&mut shown, &moved(&clear[0], x, y));
        let w = label::private(&[1; 32], &dig, &[&shown[..], &rest].concat(), 2);
        add(mul(w[0], x), mul(w[1], y)) == 0
    };
    let shifts = (4..).flat_map(|y| (0..Q).map(move |x| (x, y)));
    let (x, y) = shifts.skip(1_521_998).find(|&(x, y)| passes(x, y)).unwrap();
    let values = moved(&padded(&c.setting, &votes[0].1), x, y);
    votes[0].1.truncate(c.setting.second_len() - c.setting.share_len());
    put_values(&mut votes[0].1, &values);
    let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
    votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
    assert_eq!(shares.assemble(&s.table, &opened, &[1; 32], &all).unwrap().1, [1]);
}

#[test]
fn plain_decoding_misses_the_true_polynomial_and_guessing_finds_it() {
    for n in [10, 16, 25] {
        let c = committee(n, Seeds::Fixed("rival"));
        let (mut s, f, e, m) = (session(&c, 1, 1), c.setting.f, c.setting.degree, message(FIRST, b"block"));
        let (notarization, _) = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap();
        let opened = open(&c, &m, &notarization);
        let mut votes = second_votes(&mut s, &m, &opened, &c.all());
        false_shares(&c.setting, &mut votes, &c.all()[..f], &c.all()[f..f + e]);
        let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
        votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
        let keys = shares.tally.open(&c.setting, &c.all()).unwrap().to_vec();
        let clear = in_clear(&c.setting, &label::digest(&s.table.tab, &m), &keys, &votes);
        let weights = label::private(&[9; 32], &[0; 64], &[], clear[0].len());
        let (x, y): (Vec<u32>, Vec<u32>) = (1..).zip(clear.iter().map(|v| inner(v, &weights))).unzip();
        let honest = nearest(&c.setting, &x[f..], &y[f..], e).unwrap();
        let plain = nearest(&c.setting, &x, &y, e).unwrap();
        assert_ne!(plain, honest);
        assert_eq!(plain, nearest(&c.setting, &x[..e + 1], &y[..e + 1], e).unwrap());
        assert!(sign_from(&s.table, &opened, &x[..e + 1], &clear[..e + 1]).is_none());
        let (bytes, missed) = shares.assemble(&s.table, &opened, &[1; 32], &c.all()).unwrap();
        assert_final(&s, &m, &bytes);
        assert_eq!(missed, c.all()[..f]);
    }
}
