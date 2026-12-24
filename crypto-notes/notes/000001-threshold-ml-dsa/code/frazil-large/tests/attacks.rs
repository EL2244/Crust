//! Moves of the coordinator and two cheaters among seven. Each fails under all rules, and works with one rule left out.
mod common;
#[path = "support/forms.rs"]
mod forms;

use common::hand::{Hand, Items, READ, S, embed};
use forms::{ABSENT, FORMS, Form, moved, play, release};
use frazil_large::coordinator::{entry, polynomial, xor};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::{ideal, rule, view};
use large_engine::base::{Bit, Wide, mask};
use large_engine::points::{self, Element, Terms};
use seed_engine::k::K;

fn twins(forms: &[Form], rule: u64, seed: u64, play: impl Fn(Hand) -> bool) {
    for form in forms {
        let all = [0, rule | READ, rule].map(|rules| play(form.hand(rules, seed)));
        assert_eq!(all, [false, false, true], "{form:?}");
    }
}

#[test]
fn the_number_is_that_of_the_proof() {
    for mut h in FORMS.map(|form| form.hand(0, 1)) {
        for _ in 0..8 {
            let x = h.draw();
            let (run, told, z) = play(&mut h, &x, &S, b"m").unwrap();
            let mask = h.w.clear[1].kits[x.names[1].index].0;
            assert_eq!(told, h.truth(&x, run.picked.as_ref().unwrap()).wrapping_add(mask));
            assert_eq!(h.bit(&x, told) == 1, h.is_response(&x, &run, z));
        }
    }
}

#[test]
fn two_coins_show_no_difference_of_numbers() {
    twins(&FORMS, rule::WRAP, 2, |mut h| {
        let x = h.draw();
        let mut run = h.list(&x, &S, &[b"m"]).unwrap();
        let coins = [run.coin.clone(), vec![7; 32]];
        h.number(&x, &mut run, &[&coins[0], &coins[1]]).unwrap();
        let picks = coins.map(|c| h.pick(&x, &run, &c));
        let number = |i: usize| {
            let own = |j: usize| h.w.parties[j].point(&picks[i].pick, &x.own[j].0, &x.own[j].1);
            view::trace(&h.value(&[0, 1, 2 + i], &[own(0), own(1), run.points[2 + i]]))
        };
        number(0).wrapping_sub(number(1)) == h.truth(&x, &picks[0]).wrapping_sub(h.truth(&x, &picks[1]))
    });
}

/// Lists on a false coin. With guess, the coordinator is given the number, or with absent holders the polynomial.
fn false_coin(mut h: Hand, guess: bool) -> bool {
    (0..12).any(|_| {
        let x = h.draw();
        let third = &h.w.parties[2];
        let third = (third.attempt(&x.names[0]).unwrap().clone(), third.kit(&x.names[1]).unwrap().clone());
        let mut run = h.list(&x, &S, &[b"m"]).unwrap();
        let mut told = h.number(&x, &mut run, &[&[7; 32]]).unwrap();
        let picked = run.picked.as_ref().unwrap();
        if guess {
            told = h.truth(&x, picked).wrapping_add(h.w.clear[1].kits[x.names[1].index].0);
        }
        let own = |j: usize| h.w.parties[j].point(&picked.pick, &x.own[j].0, &x.own[j].1);
        let mut shown = [own(0), own(1), run.points[2]];
        if guess && h.w.p.absent {
            shown[2] = h.w.parties[2].point(&picked.pick, &third.0, &third.1);
        }
        let answers = release(&mut h, &x, &mut run, told, shown);
        answers.is_some_and(|a| h.is_response(&x, &run, h.unlock(&x, &run, &a, None)))
    })
}

#[test]
fn no_response_leaves_on_a_false_coin() {
    twins(&FORMS, rule::COIN_BLIND, 3, |h| false_coin(h, false));
    twins(&[Form::Base], rule::WRAPPED_MACS, 3, |h| false_coin(h, true));
    twins(&ABSENT, rule::OWN_KEY, 3, |h| false_coin(h, true));
}

#[test]
fn the_blind_of_a_cheater_opens_no_other_lock() {
    twins(&FORMS, rule::EACH_BLIND, 4, |mut h| {
        let (x, mut run, told, _) = h.refused();
        let shown = [run.points[0], run.points[1], run.points[2]];
        let answers = release(&mut h, &x, &mut run, told, shown).unwrap();
        let sums = xor(&answers, 0, 160);
        let (blind, mut keys) = (K::decode(&sums).plus(&h.key(&run, 0)), Vec::new());
        sums.chunks(32).for_each(|s| K::decode(s).plus(&blind).encode(&mut keys));
        h.is_response(&x, &run, h.unlock(&x, &run, &answers, Some(keys)))
    });
}

/// A false number, with the points at the first three signers on a polynomial through two fixed ones.
fn false_number(mut h: Hand, fixed: Option<[usize; 2]>) -> bool {
    let (x, mut run, told, other) = h.refused();
    let mut shown = [run.points[0], run.points[1], run.points[2]];
    if let Some([a, b]) = fixed {
        let one = view::readers()[4];
        let step = points::mul::<Wide>(&one, &points::constant(other.wrapping_sub(told)));
        let value = view::combine(&[points::constant(1); 2], &[h.value(&S[..3], &shown), step]);
        let at = view::nodes::<Wide>(&h.w.p, &S);
        let weights = points::lagrange::<Wide>(&[[0; 8], at[a], at[b]], &at[..3]);
        let on = |i: usize| view::combine(&weights[3 * i..][..3], &[value, run.points[a], run.points[b]]);
        shown = [on(0), on(1), on(2)];
        assert_eq!(view::trace(&value).wrapping_sub(told), view::trace(&step));
    }
    let answers = release(&mut h, &x, &mut run, other, shown);
    answers.is_some_and(|a| h.is_response(&x, &run, h.unlock(&x, &run, &a, None)))
}

#[test]
fn no_refused_response_opens_on_a_false_number() {
    twins(&[Form::Base], rule::TRUE, 5, |h| false_number(h, None));
    twins(&ABSENT, rule::TRUE, 5, |h| false_number(h, Some([0, 1])));
    twins(&[Form::Base], rule::MACS, 5, |h| false_number(h, Some([1, 2])));
    twins(&FORMS, rule::OWN_POINT, 5, |h| false_number(h, Some([3, 4])));
}

#[test]
fn the_cover_hides_all_but_the_trace() {
    twins(&FORMS, rule::COVER, 6, |mut h| {
        let x = h.draw();
        let (run, ..) = play(&mut h, &x, &S, b"m").unwrap();
        let pick = &run.picked.as_ref().unwrap().pick;
        let high = ideal::number(&[0; 256], &pick.cc, &[0; 256], h.w.secret.as_ref().unwrap());
        let masks: Vec<Element> = (0..4).map(|b| points::constant(h.w.clear[1].kits[b].0)).collect();
        let wire = view::combine(&points::IN, &masks);
        let want = view::combine(&[view::readers()[0], view::readers()[4]], &[wire, points::constant(high)]);
        points::sub::<Wide>(&h.value(&S[..3], &run.points[..3]), &want).iter().all(|c| c & mask(47) == 0)
    });
}

/// Two lists on one attempt, by these signers.
fn twice(mut h: Hand, second: &[usize]) -> bool {
    (0..12).any(|_| {
        let (x, y) = (h.draw(), h.draw());
        let Some((run, _, Some(z))) = play(&mut h, &x, &S, b"first") else { return false };
        let again = Items { names: [x.names[0], y.names[1]], ..x };
        let Some((other, _, Some(more))) = play(&mut h, &again, second, b"second") else { return false };
        h.key_from((&run, &z), (&other, &more)) == 1280
    })
}

#[test]
fn an_attempt_is_answered_once() {
    twins(&FORMS, rule::ATTEMPT_ONCE, 7, |h| twice(h, &S));
    twins(&[Form::Base, Form::All], rule::ATTEMPT_ONCE, 7, |h| twice(h, &[0, 1, 4, 5, 6]));
}

#[test]
fn two_signer_sets_share_an_honest_holder() {
    let p = Profile { terms: Terms::most(8, 2), ..Profile::row(5, 7, 2).unwrap() };
    assert!([Form::Base, Form::All].iter().all(|form| twice(form.on(&p, 0, 8, 24), &[0, 1, 5, 6, 7])));
    let row = Profile::row(5, 7, 2).unwrap();
    for (p, good) in [(p, false), (p.with_absent(), false), (row, true), (row.with_absent(), true)] {
        let keys = large_engine::keys::deal(&p.terms, &[1; 64]);
        let share = frazil_large::ideal::keys(&p, &keys, &[2; 64]).0.swap_remove(0);
        assert_eq!(frazil_large::Party::new(share, keys[0].clone()).is_ok(), good);
    }
}

#[test]
fn a_kit_serves_one_list() {
    twins(&FORMS, rule::KIT_ONCE, 9, |mut h| {
        let (x, y) = (h.draw(), h.draw());
        let (run, first, _) = play(&mut h, &x, &S, b"m").unwrap();
        let again = Items { names: [y.names[0], x.names[1]], ..y };
        let Some((other, second, _)) = play(&mut h, &again, &S, b"m") else { return false };
        let gap = h.truth(&x, run.picked.as_ref().unwrap());
        first.wrapping_sub(second) == gap.wrapping_sub(h.truth(&again, other.picked.as_ref().unwrap()))
    });
}

#[test]
fn the_coin_opens_on_one_message_only() {
    twins(&FORMS, rule::DIGEST, 10, |mut h| {
        let x = h.draw();
        let points: Vec<K> = (0..3).map(|j| h.w.parties[j].coin(&x.names[0]).unwrap()).collect();
        let coin = Hand::through(&view::nodes::<Bit>(&h.w.p, &S[..3]), &points, &[0; 8]);
        K::decode(&h.list(&x, &S, &[b"one", b"two"]).unwrap().coin) == coin
    });
}

/// With one pad for all owners, two terms of a sender show a sum of blinds times the known gap of the coin.
#[test]
fn each_owner_has_a_pad_of_its_own() {
    twins(&FORMS, rule::OWNER, 11, |mut h| {
        let (x, mut run, told, _) = h.refused();
        let shown = [run.points[0], run.points[1], run.points[2]];
        let answers = release(&mut h, &x, &mut run, told, shown).unwrap();
        let (at, coin, sums) = (view::nodes::<Bit>(&h.w.p, &S), K::decode(&run.coin), xor(&answers, 0, 160));
        let gaps = [K::ZERO, x.own[0].2.plus(&coin), x.own[1].2.plus(&coin)];
        let (first, mut keys) = (K::decode(&sums).plus(&h.key(&run, 0)), Vec::new());
        for l in 0..5 {
            let i = if l == 2 { 3 } else { 2 };
            let weight = embed(&view::weights::<Bit>(&h.w.p, &S, i, 1)[0]);
            let gap = Hand::through(&[[0; 8], at[0], at[1]], &gaps, &at[i]).times(&weight);
            let bare = K::decode(&run.sent[i]).plus(&K::decode(&run.sent[i][32 * l..])).times(&gap.inverse());
            let own = |j: usize| x.own[j].0.blinds[0].plus(&x.own[j].0.blinds[l]);
            let both = Hand::through(&[at[0], at[1], at[i]], &[own(0), own(1), bare], &[0; 8]);
            K::decode(&sums[32 * l..]).plus(&both).plus(&first).encode(&mut keys);
        }
        h.is_response(&x, &run, h.unlock(&x, &run, &answers, Some(keys)))
    });
}

/// The signers 3 and 4 take a false number, since they test none, or since the polynomial meets both points. With one
/// pad for all owners, the cheaters divide the sum of two terms by a guess of the point of 1 + b, and test the degree.
#[test]
fn false_numbers_show_no_verdict() {
    twins(&FORMS, rule::OWNER, 12, |mut h| {
        [0, 1, 1, 0].into_iter().all(|want| {
            let (x, run, told, other) = loop {
                let x = h.draw();
                let mut run = h.list(&x, &S, &[b"m"]).unwrap();
                let coin = run.coin.clone();
                let told = h.number(&x, &mut run, &[&coin]).unwrap();
                let mut others = (1..128).map(|i| told.wrapping_add(i << 57));
                if let Some(other) = others.find(|d| h.bit(&x, *d) == want) {
                    break (x, run, told, other);
                }
            };
            let values =
                polynomial(&h.w.p, &S, &moved(&h.w.p, &S, &run.points, [3, 4], other.wrapping_sub(told)));
            let (keys, number) = (xor(&run.sent, 0, 160), other.to_le_bytes());
            let rest = |j: usize| [&keys[32 * j..][..32], &values].concat();
            let rest = if h.w.p.absent { [rest(3), rest(4)] } else { [number.to_vec(), number.to_vec()] };
            let sent = h.send(&S[3..], &|i| entry(view::RELEASE, &x.names[0], &[&rest[i]])).unwrap();
            let at = view::nodes::<Bit>(&h.w.p, &S);
            let fits = |guess: K| {
                let known = [0, 1].map(|j| x.own[j].1.bit(first_cell(other)).plus(&K::ONE));
                let blinds = [3, 4].map(|j| {
                    let point = Hand::through(&[[0; 8], at[0], at[1]], &[guess, known[0], known[1]], &at[j]);
                    let by = point.times(&embed(&view::weights::<Bit>(&h.w.p, &S, j, 1)[0])).inverse();
                    K::decode(&sent[j - 3]).plus(&K::decode(&sent[j - 3][32..])).times(&by)
                });
                let own = |j: usize| x.own[j].0.blinds[0].plus(&x.own[j].0.blinds[1]);
                Hand::through(&[at[0], at[1], at[3]], &[own(0), own(1), blinds[0]], &at[4]) == blinds[1]
            };
            [fits(K::ONE), fits(K::ZERO)] == [want == 0, want == 1]
        })
    });
}
