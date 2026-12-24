//! Chains: moves of the coordinator and two cheaters among seven beside twins, and refusals.
#![allow(clippy::type_complexity)]
mod common;
#[path = "support/forms.rs"]
mod forms;

use common::hand::{Hand, Items, READ, Run, S, embed};
use forms::{FORMS, Form, moved};
use frazil_large::Abort::{self, Malformed, Used};
use frazil_large::coordinator::{Turn, entry, number, polynomial, response, xor};
use frazil_large::profile::Profile;
use frazil_large::view::{self, CLOSE, DROP, LIST, NEXT, NUMBER, Name, POINT, RELEASE, SHOW, SPEND};
use frazil_large::{Approval, rule};
use large_engine::base::Bit;
use large_engine::hash::{self, Digest};
use seed_engine::k::K;

/// A chain whose bodies were all asked for at once.
struct Chain {
    coin: Name,
    /// A view for each position.
    runs: Vec<Run>,
    told: Vec<u64>,
    chains: Vec<Digest>,
    answers: Vec<Vec<u8>>,
    /// The bodies that were uncovered, by position and signer.
    bodies: Vec<Vec<Vec<u8>>>,
}

fn hand(rules: u64, seed: u64) -> Hand {
    seated(Form::Base, rules, seed)
}

fn seated(form: Form, rules: u64, seed: u64) -> Hand {
    form.on(&Profile::row(5, 7, 2).unwrap().chained(), rules, seed, if form == Form::Base { 80 } else { 64 })
}

fn list(h: &mut Hand, coin: &Name, at: &[&Items], message: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
    let (group, names) =
        (h.w.parties[0].group().clone(), at.iter().flat_map(|x| x.names).flat_map(|n| n.bytes(8)));
    let list = entry(LIST, coin, &[&names.collect::<Vec<_>>(), &h.w.p.put_set(&S)]);
    S.iter().map(|j| h.w.parties[*j].sign(Approval::new(&group, &S, b"", message), &list)).collect()
}

/// List, Number and Release, where lie may change the numbers. With absent holders the polynomials follow them, through
/// the points of the cheaters.
fn play(h: &mut Hand, coin: Name, at: &[&Items], m: &[u8], lie: &dyn Fn(&Hand, &mut [u64])) -> Option<Chain> {
    let (group, n, shown) =
        (h.w.parties[0].group().clone(), at.len(), xor(&list(h, &coin, at, m).ok()?, 0, 32));
    let mu = mldsa::hash::mu(&mldsa::hash::tr(group.pk()), b"", m).unwrap();
    let named: Vec<_> = at.iter().map(|x| (x.kept.d, x.names[1])).collect();
    let (first, table) = (view::list(&group, &h.w.p.put_set(&S), &mu, &coin, &named), view::offsets(&group));
    let pick = |i: usize| view::picked((&group, &table), (&mu, &shown, &first), i, &at[i].kept.w).unwrap();
    let picks: Vec<_> = (0..n).map(pick).collect();
    let (d, mut tails) =
        (view::number(&first, &shown, &picks), h.send(&S, &|_| entry(NUMBER, &coin, &[&shown])).ok()?);
    let keys = xor(&tails, 0, 160);
    (0..5).for_each(|j| view::wrap(&d, j, &keys[32 * j..][..32], &mut tails[j][160..]));
    let points = |i: usize| tails.iter().map(|x| view::take_point(&x[160 + POINT * i..])).collect::<Vec<_>>();
    let mut told: Vec<u64> = (0..n).map(|i| number(&h.w.p, &S, &points(i))).collect();
    let (p, truth) = (h.w.p, told.clone());
    lie(h, &mut told);
    let values =
        |i: usize| polynomial(&p, &S, &moved(&p, &S, &points(i), [0, 1], told[i].wrapping_sub(truth[i])));
    let bytes: Vec<u8> =
        (0..n).flat_map(|i| if p.absent { values(i) } else { told[i].to_le_bytes().into() }).collect();
    let tail = |g: usize| {
        let mac =
            |j: usize| tails[j][160 + POINT * n + 32 * (g - (j < g && j < 3) as usize)..][..32].to_vec();
        let given = view::given(&h.w.p, g).into_iter().flat_map(|j| tails[j][160..160 + POINT * n].to_vec());
        given.chain(xor(&(0..5).filter(|j| *j != g).map(mac).collect::<Vec<_>>(), 0, 32)).collect()
    };
    let more: Vec<Vec<u8>> = (0..5).map(|g| if g < 3 && !p.absent { tail(g) } else { Vec::new() }).collect();
    let key = |g: usize| &keys[32 * g..][..32 * p.absent as usize];
    let answers = h.send(&S, &|g| entry(RELEASE, &coin, &[&[n as u8], key(g), &bytes, &more[g]])).ok()?;
    let (chains, d) =
        ((0..5).map(|j| view::chain(&d, j, &keys[32 * j..][..32])), view::release(&d, n, &bytes));
    let run = |picked| {
        let (sent, points, macs, views, split) = Default::default();
        Run {
            signers: S.to_vec(),
            mu,
            first,
            coin: shown.clone(),
            d,
            picked: Some(picked),
            sent,
            points,
            macs,
            views,
            split,
        }
    };
    let runs = picks.into_iter().map(run).collect();
    Some(Chain { coin, runs, told, chains: chains.collect(), answers, bodies: Vec::new() })
}

impl Chain {
    /// Uncovers the next bodies, moves the chains by the sums for next, and gives the response under the sums for lock.
    fn open(&mut self, h: &Hand, x: &Items) -> Option<Vec<u32>> {
        let (i, each) = (self.bodies.len(), view::body_bytes(&h.w.p));
        let mut parts: Vec<_> = self.answers.iter().map(|a| a[each * i..][..each].to_vec()).collect();
        (0..5).for_each(|j| view::hide(&self.runs[i].d, i, j, &self.chains[j], &mut parts[j]));
        let (sums, len) = (xor(&parts, 0, 320), 32 * (h.rules & rule::NEXT_KEY == 0) as usize);
        (0..5).for_each(|j| self.chains[j] = view::next(&self.chains[j], &sums[160 + 32 * j..][..len]));
        self.bodies.push(parts);
        self.unlock(h, x, i, &[K::ZERO; 5])
    }

    /// The response under the sums for lock less these blinds.
    fn unlock(&self, h: &Hand, x: &Items, i: usize, blinds: &[K]) -> Option<Vec<u32>> {
        let mut points: Vec<_> = self.bodies[i].iter().map(|b| b[320..].to_vec()).collect();
        for j in 0..5 {
            let mut key = Vec::new();
            K::decode(&xor(&self.bodies[i], 32 * j, 32)).plus(&blinds[j]).encode(&mut key);
            view::lock(&self.runs[i].d, i, j, &key, &mut points[j]);
        }
        response(&h.w.p, &S, &points, &x.kept.e)
    }

    fn show(&self, h: &mut Hand, i: usize) -> bool {
        let each = |j: usize| entry(SHOW, &self.coin, &[&[i as u8], &xor(&self.bodies[i], 32 * j, 32)]);
        (0..5).filter(|j| h.w.parties[*j].sign(None, &each(*j)).is_err()).count() == 0
    }

    /// The term of sender j for owner l in a half of a body, with no weight.
    fn term(&self, h: &Hand, i: usize, (half, j, l): (usize, usize, usize)) -> K {
        let weight = embed(&view::weights::<Bit>(&h.w.p, &S, j, 1)[0]);
        K::decode(&self.bodies[i][j][160 * half + 32 * l..]).times(&weight.inverse())
    }
}

/// A chain of two positions with these verdicts.
fn chain(
    h: &mut Hand,
    bits: [u8; 2],
    lie: &dyn Fn(&Hand, &[Items; 2], &mut [u64]),
) -> ([Items; 2], Option<Chain>) {
    loop {
        let (x, good) = ([h.draw(), h.draw()], std::cell::Cell::new(false));
        let test = |h: &Hand, told: &mut [u64]| {
            good.set([h.bit(&x[0], told[0]), h.bit(&x[1], told[1])] == bits);
            lie(h, &x, told)
        };
        let run = play(h, x[0].names[0], &[&x[0], &x[1]], b"first", &test);
        if good.get() {
            return (x, run);
        }
    }
}

/// Lists an answered attempt once more. True if both lists gave a response and the two give the key.
fn again(h: &mut Hand, x: Items, run: &Run, z: Option<Vec<u32>>) -> bool {
    let y = h.draw();
    let (x, Some(z)) = (Items { names: [x.names[0], y.names[1]], ..x }, z) else { return false };
    let Some(mut second) = play(h, y.names[0], &[&x], b"second", &|_, _| {}) else { return false };
    second.open(h, &x).is_some_and(|more| h.key_from((run, &z), (&second.runs[0], &more)) == 1280)
}

/// Some tries of a move, each on batches of its own.
fn twins(rule: u64, play: impl Fn(&mut Hand) -> bool) {
    for form in FORMS {
        let any = |rules| (0..6).any(|seed| play(&mut seated(form, rules, seed)));
        assert_eq!([0, rule | READ, rule].map(any), [false, false, true], "{form:?}");
    }
}

#[test]
fn a_body_behind_a_pass_stays_shut() {
    twins(rule::NEXT_KEY, |h| {
        let ([x, y], Some(mut c)) = chain(h, [1, 1], &|_, _, _| {}) else { panic!() };
        let (first, z) = (c.open(h, &x), c.open(h, &y));
        assert!(h.is_response(&x, &c.runs[0], first) && c.show(h, 0));
        again(h, y, &c.runs[1], z)
    });
}

#[test]
fn a_showing_frees_later_attempts_only() {
    twins(rule::LATER, |h| {
        let ([x, _], Some(mut c)) = chain(h, [1, 0], &|_, _, _| {}) else { panic!() };
        let z = c.open(h, &x);
        c.show(h, 0) && again(h, x, &c.runs[0], z)
    });
}

#[test]
fn a_false_showing_frees_nothing() {
    twins(rule::SHOWING, |h| {
        let ([x, y], Some(mut c)) = chain(h, [0, 1], &|_, _, _| {}) else { panic!() };
        let z = (c.open(h, &x), c.open(h, &y)).1;
        c.show(h, 0);
        again(h, y, &c.runs[1], z)
    });
}

/// Show names a position and brings the keys for the locks of the one that passed.
#[test]
fn a_showing_takes_the_key_of_its_own_position() {
    for (form, named) in FORMS.into_iter().flat_map(|form| [(form, 0), (form, 1)]) {
        let mut h = seated(form, 0, 13);
        let (x, y, z) = loop {
            let (x, y, z) = (h.draw(), h.draw(), h.draw());
            let mut c = play(&mut h, x.names[0], &[&x, &y, &z], b"m", &|_, _| {}).unwrap();
            if c.open(&h, &x).is_none() && c.open(&h, &y).is_some() {
                h.send(&S, &|j| entry(SHOW, &c.coin, &[&[named], &xor(&c.bodies[1], 32 * j, 32)])).unwrap();
                break (x, y, z);
            }
        };
        let free = [x, y, z].map(|item| h.w.parties[3].attempt(&item.names[0]).is_some());
        assert_eq!(free, [false, false, named == 1]);
    }
}

/// Cheater 0 spoils the key of the last signer in each body. The honest coordinator then frees no attempt.
#[test]
fn a_spoiled_key_stops_no_later_list() {
    for (form, spoil) in [(Form::Base, 0), (Form::Base, 1), (Form::All, 0), (Form::All, 1)] {
        let mut h = seated(form, 0, 14);
        let (w, mut m) = (&mut h.w, harness::Meter::new(7));
        let (group, each) = (w.parties[0].group().clone(), view::body_bytes(&w.p));
        w.coordinator.reschedule(16, 16).unwrap();
        let mut turn = w.coordinator.begin(&S, b"", b"m").unwrap();
        while let Turn::List(entries) | Turn::Step(entries) = turn {
            let answer =
                |j: usize| w.parties[j].sign(Approval::new(&group, &S, b"", b"m"), &entries[j]).unwrap();
            let mut answers = S.map(answer);
            answers[0].chunks_exact_mut(each).for_each(|body| body[32 * 4] ^= spoil);
            turn = w.coordinator.round(&answers).unwrap();
        }
        assert_eq!(w.coordinator.free()[0] == w.sizes[0] - 16, spoil == 1);
        w.coordinator.reschedule(1, 1).unwrap();
        assert!((0..4).all(|i| w.sign(&mut m, &[2, 3, 4, 5, 6], b"", &[i]).is_ok()));
    }
}

#[test]
fn a_list_is_shown_once() {
    twins(rule::FORGET, |h| {
        let ([x, y], Some(mut c)) = chain(h, [1, 1], &|_, _, _| {}) else { panic!() };
        c.open(h, &x);
        let (w, shown) = (h.draw(), c.show(h, 0));
        let y = Items { names: [y.names[0], w.names[1]], ..y };
        let mut second = play(h, w.names[0], &[&y], b"again", &|_, _| {}).unwrap();
        let z = second.open(h, &y);
        shown && c.show(h, 0) && again(h, y, &second.runs[0], z)
    });
}

/// The coordinator knows the coin of the second list before any signer has taken it.
#[test]
fn a_coin_serves_one_list() {
    twins(rule::COIN_ONCE, |h| {
        let (x, y) = (h.draw(), h.draw());
        let first = xor(&list(h, &x.names[0], &[&x], b"m").unwrap(), 0, 32);
        h.send(&S, &|_| entry(CLOSE, &x.names[0], &[])).unwrap();
        list(h, &x.names[0], &[&y], b"again").is_ok_and(|second| xor(&second, 0, 32) == first)
    });
}

#[test]
fn a_kit_serves_one_chain() {
    let twice = |mut h: Hand| {
        let (x, y) = (h.draw(), h.draw());
        let first = play(&mut h, x.names[0], &[&x], b"m", &|_, _| {}).unwrap();
        h.send(&S, &|_| entry(CLOSE, &x.names[0], &[])).unwrap();
        let y = Items { names: [y.names[0], x.names[1]], ..y };
        let Some(second) = play(&mut h, y.names[0], &[&y], b"m", &|_, _| {}) else { return false };
        let truth = |x: &Items, c: &Chain| h.truth(x, c.runs[0].picked.as_ref().unwrap());
        first.told[0].wrapping_sub(second.told[0]) == truth(&x, &first).wrapping_sub(truth(&y, &second))
    };
    for form in FORMS {
        let on = |rules| form.on(&Profile::row(5, 7, 2).unwrap().chained(), rules, 15, 4);
        let all = [0, rule::KIT_ONCE | READ, rule::KIT_ONCE].map(|rules| twice(on(rules)));
        assert_eq!(all, [false, false, true], "{form:?}");
    }
}

#[test]
fn false_counts_spend_and_drop_close_a_chain() {
    let mut h = hand(0, 11);
    for case in 0..6 {
        let (x, y, z) = (h.draw(), h.draw(), h.draw());
        let c = play(&mut h, z.names[0], &[&x, &y], b"m", &|_, _| {}).unwrap();
        let (party, told) =
            (&mut h.w.parties[3], c.told.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
        let (before, step) = (party.held(), |kind, rest: &[u8]| entry(kind, &c.coin, &[rest]));
        let (message, want, lost) = match case {
            0 => (step(NEXT, &[0]), Err(Malformed), [0, 0, 1]),
            1 => (step(RELEASE, &[&[0], &told[..]].concat()), Err(Malformed), [0, 0, 1]),
            2 => (step(RELEASE, &[&[1], &told[..]].concat()), Err(Malformed), [0, 0, 1]),
            3 => (step(SPEND, &[]), Ok(0), [1, 0, 1]),
            4 => (entry(SPEND, &h.w.coordinator.draw().0, &[]), Ok(0), [1, 0, 0]),
            _ => ([step(SHOW, &[0; 33]), entry(DROP, &x.names[1], &[])].concat(), Ok(0), [0, before[1], 1]),
        };
        assert_eq!(party.sign(None, &message).map(|x| x.len()), want);
        assert_eq!(party.held(), [0, 1, 2].map(|i| before[i] - lost[i]));
        h.w.parties.iter_mut().for_each(|p| p.withdraw());
    }
}

/// Release with no body, and twice, while bodies are left.
#[test]
fn a_chain_takes_release_once() {
    let mut h = hand(0, 12);
    for (first, second) in [(0, NEXT), (1, RELEASE), (1, NEXT)] {
        let (x, y) = (h.draw(), h.draw());
        let coin = xor(&list(&mut h, &x.names[0], &[&x, &y], b"m").unwrap(), 0, 32);
        let (party, step) = (&mut h.w.parties[3], |kind, rest: &[u8]| entry(kind, &x.names[0], &[rest]));
        party.sign(None, &step(NUMBER, &coin)).unwrap();
        let told = |count: u8| [&[count][..], &[0; 16]].concat();
        assert_eq!(party.sign(None, &step(RELEASE, &told(first))).is_ok(), first == 1);
        let rest = if second == NEXT { vec![1] } else { told(1) };
        assert_eq!(party.sign(None, &step(second, &rest)).is_ok(), (first, second) == (1, NEXT));
        h.w.parties.iter_mut().for_each(|p| p.withdraw());
    }
}

#[test]
fn a_keeper_tests_each_number() {
    twins(rule::EACH_TRACE, |h| {
        let lie = |h: &Hand, x: &[Items; 2], told: &mut [u64]| {
            let other = (0..128).map(|i| told[1].wrapping_add(i << 57)).find(|d| h.bit(&x[1], *d) == 1);
            told[1] = other.unwrap();
        };
        let ([x, y], Some(mut c)) = chain(h, [0, 0], &lie) else { return false };
        let z = (c.open(h, &x), c.open(h, &y)).1;
        h.is_response(&y, &c.runs[1], z)
    });
}

/// The blinds of a position, from a point of each at an honest signer.
fn blinds(h: &Hand, x: &Items, point: &dyn Fn(usize, usize) -> K) -> Vec<K> {
    let at = view::nodes::<Bit>(&h.w.p, &S);
    let one = |l: usize| {
        let i = if l == 2 { 3 } else { 2 };
        Hand::through(
            &[at[0], at[1], at[i]],
            &[x.own[0].0.blinds[l], x.own[1].0.blinds[l], point(i, l)],
            &[0; 8],
        )
    };
    (0..5).map(one).collect()
}

#[test]
fn both_uses_of_a_body_have_pads_of_their_own() {
    twins(rule::USE, |h| {
        let ([x, _], Some(mut c)) = chain(h, [0, 0], &|_, _, _| {}) else { panic!() };
        c.open(h, &x);
        let known = blinds(h, &x, &|i, l| c.term(h, 0, (0, i, l)).plus(&c.term(h, 0, (1, i, l))));
        h.is_response(&x, &c.runs[0], c.unlock(h, &x, 0, &known))
    });
}

/// The same blinds give the keys for next behind a pass, so the chains move on and the next body opens.
#[test]
fn the_pads_of_a_lock_move_no_chain() {
    twins(rule::USE, |h| {
        let ([x, y], Some(mut c)) = chain(h, [1, 1], &|_, _, _| {}) else { panic!() };
        let (before, first) = (c.chains.clone(), c.open(h, &x));
        let known = blinds(h, &x, &|i, l| c.term(h, 0, (0, i, l)).plus(&c.term(h, 0, (1, i, l))));
        for j in 0..5 {
            let mut key = Vec::new();
            K::decode(&xor(&c.bodies[0], 160 + 32 * j, 32)).plus(&known[j]).encode(&mut key);
            c.chains[j] = view::next(&before[j], &key);
        }
        let z = c.open(h, &y);
        assert!(h.is_response(&x, &c.runs[0], first) && c.show(h, 0));
        again(h, y, &c.runs[1], z)
    });
}

/// The blinds of the cheaters give the points of both bits, and these give all other blinds.
#[test]
fn each_position_has_pads_of_its_own() {
    twins(rule::POSITION, |h| {
        let (x, Some(mut c)) = chain(h, [0, 0], &|_, _, _| {}) else { panic!() };
        (0..2).for_each(|i| drop(c.open(h, &x[i])));
        let (at, both) = (view::nodes::<Bit>(&h.w.p, &S), |a| c.term(h, 0, a).plus(&c.term(h, 1, a)));
        let own = |i: usize, l: usize, j: usize| {
            let party = &h.w.parties[l];
            let parts: [&[u8]; 3] = [party.group().kid(), &c.runs[i].d, &[RELEASE, i as u8, l as u8]];
            let key = K::decode(&hash::short(&party.own(), "frazil-large/key", &parts));
            let value = K::decode(&xor(&c.bodies[i], 32 * l, 32)).plus(&key);
            Hand::through(
                &[[0; 8], at[0], at[1]],
                &[value, x[i].own[0].0.blinds[l], x[i].own[1].0.blinds[l]],
                &at[j],
            )
        };
        let solve = |m: [K; 4], y: [K; 2]| {
            let by = m[0].times(&m[3]).plus(&m[1].times(&m[2])).inverse();
            [m[3].times(&y[0]).plus(&m[1].times(&y[1])), m[0].times(&y[1]).plus(&m[2].times(&y[0]))]
                .map(|v| v.times(&by))
        };
        let point = |j: usize, l: usize| {
            let b = solve(
                [own(0, 0, j), own(1, 0, j), own(0, 1, j), own(1, 1, j)],
                [both((1, j, 0)), both((1, j, 1))],
            );
            let m = [b[0], b[1], b[0].plus(&K::ONE), b[1].plus(&K::ONE)];
            solve(m, [both((1, j, l)), both((0, j, l))])[1]
        };
        h.is_response(&x[1], &c.runs[1], c.unlock(h, &x[1], 1, &blinds(h, &x[1], &point)))
    });
}

/// The keys that a pass shows open the locks of the refused position before it.
#[test]
fn each_position_has_keys_of_its_own() {
    twins(rule::KEY_POSITION, |h| {
        let (x, Some(mut c)) = chain(h, [0, 1], &|_, _, _| {}) else { panic!() };
        assert!(c.open(h, &x[0]).is_none() && c.open(h, &x[1]).is_some());
        let sum = |i: usize, j: usize| K::decode(&xor(&c.bodies[i], 32 * j, 32));
        let gaps: Vec<_> = (0..5).map(|j| sum(0, j).plus(&sum(1, j))).collect();
        h.is_response(&x[0], &c.runs[0], c.unlock(h, &x[0], 0, &gaps))
    });
}

#[test]
fn a_chain_takes_distinct_free_items_and_its_steps_in_turn() {
    let mut h = hand(0, 9);
    h.w.parties[0].leave_out((0, 0));
    let (x, y, z) = (h.draw(), h.draw(), h.draw());
    let mixed =
        |a: &Items, k: &Items| Items { names: [a.names[0], k.names[1]], own: Vec::new(), kept: named(a) };
    for at in [[&x, &x], [&x, &mixed(&x, &y)], [&x, &mixed(&y, &x)]] {
        assert_eq!(
            (list(&mut h, &x.names[0], &at, b"m").err(), h.w.parties[0].held()),
            (Some(Used), [80, 80, 0])
        );
    }
    assert_eq!(list(&mut h, &x.names[1], &[&x], b"m").err(), Some(Used));
    assert_eq!(list(&mut h, &x.names[0], &[], b"m").err(), Some(Malformed));
    assert_eq!(list(&mut h, &x.names[0], &[&x; 17], b"m").err(), Some(Malformed));
    let c = play(&mut h, x.names[0], &[&x, &y], b"m", &|_, _| {}).unwrap();
    let (step, party) = (|kind, rest: &[u8]| entry(kind, &c.coin, &[rest]), &mut h.w.parties[3]);
    assert_eq!((party.sign(None, &step(NEXT, &[1])), party.held()), (Err(Malformed), [78, 78, 0]));
    let party = &mut h.w.parties[4];
    assert_eq!((party.sign(None, &step(SHOW, &[0; 33])), party.held()), (Ok(Vec::new()), [78, 78, 0]));
    let party = &mut h.w.parties[2];
    assert!(party.sign(None, &entry(SPEND, &y.names[0], &[])).is_ok() && party.held() == [78, 78, 0]);
    assert_eq!(list(&mut h, &x.names[0], &[&z], b"m").err(), Some(Abort::Order));
    assert_eq!(list(&mut h, &x.names[0], &[&z], b"m").err(), Some(Used));
    assert!(
        c.told.len() == 2
            && h.w.coordinator.reschedule(17, 1).is_err()
            && h.w.coordinator.reschedule(16, 16).is_ok()
    );
}

fn named(x: &Items) -> frazil_large::coordinator::Kept {
    frazil_large::coordinator::Kept { e: Vec::new(), w: Vec::new(), d: x.kept.d, slots: x.kept.slots }
}
