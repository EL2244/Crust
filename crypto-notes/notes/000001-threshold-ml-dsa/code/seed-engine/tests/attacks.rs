//! Moves against rounds, check and verdict. One that names a rule fails under all rules and works without it.
//! Others keep all. Most moves read only messages, replies and the state of the last f preparers, who cheat.
mod common;

use common::moves::*;
use common::programs::{Adder, Exact, Products};
use common::{End, Moves, Turn, ask, batch, bit, dealt, go, parties, terms};
use harness::Meter;
use mldsa::ring;
use seed_engine::k::K;
use seed_engine::name::Salt;
use seed_engine::program::{Parties, Ring};
use seed_engine::run::Run;
use seed_engine::small::Small;
use seed_engine::{Abort, hash, rule, wire};

fn tiny(lanes: usize) -> Products {
    Products::new(&terms(5, 2), parties(2, 5, 5), lanes, 1).unwrap()
}

#[test]
fn false_carries() {
    for (n, f, p) in [(3, 1, parties(1, 3, 3)), (7, 2, parties(2, 6, 7)), (17, 2, parties(2, 5, 6))] {
        for folds in [true, false].into_iter().filter(|&folds| folds || n == 7) {
            let p = if folds { p } else { Parties { folds, ..parties(2, 7, 7) } };
            let a = Adder::new(&terms(n, f), p, 48).unwrap();
            let carry = a.carries[0];
            let end = pair(&a.terms, &a, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(flips(&a, carry)));
            assert!(a.wrong(&end) > 10);
        }
    }
}

#[test]
fn a_false_opened_digit_and_false_cubes() {
    let a = Adder::new(&terms(5, 2), parties(2, 5, 5), 48).unwrap();
    let top = a.plan.place_of_public(a.top);
    let lie = || change(&a, top, None, |b| b[0] ^= 1);
    let end = pair(&a.terms, &a, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
    assert_ne!(end.run(0).public_bits(a.top), end.bits(5, a.digits[4], 7));
    let e = Exact::new(&terms(5, 2), parties(2, 5, 5), 44).unwrap();
    let lie = || residues(&e, e.plan.place_of_public(e.cubes), 52, |x| ring::mul(8, x));
    let end = pair(&e.terms, &e, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
    assert!(e.outside(&end) > 10);
}

#[test]
fn a_false_own_claim() {
    let a = Adder::new(&terms(5, 2), parties(2, 5, 5), 48).unwrap();
    let enter = |me: usize, run: &mut Run| {
        if me == 4 && run.done() == 0 {
            let both = run.known_bits(a.summands[1].both)[0];
            run.enter_bits(a.summands[1].both, vec![both ^ 0xffff]);
        }
    };
    let end = pair(&a.terms, &a, rule::CLAIMS, 1, &enter, None, &|| Box::new(|_| {}));
    assert_eq!(a.wrong(&end), 16);
}

#[test]
fn errors_in_two_groups_cancel() {
    let p = tiny(512);
    let lie = || change(&p, p.plan.place_of(p.z[0]), None, |b| (b[3], b[35]) = (b[3] ^ 4, b[35] ^ 4));
    assert_eq!(p.wrong(&pair(&p.terms, &p, rule::ROW_WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie()))), 2);
}

#[test]
fn errors_are_fitted_to_weights_that_are_known_ahead() {
    let p = tiny(512);
    let lie = |turn: Turn| {
        if turn.step == 1 {
            let (mut coins, mut shift) = (ahead(1, &turn.run(4).digest()), Vec::new());
            let (a, b) = (K::draw(&mut coins), K::draw(&mut coins));
            b.encode(&mut shift);
            a.encode(&mut shift);
            turn.replies.iter_mut().for_each(|r| xor(r, &shift));
        }
    };
    assert!(p.wrong(&pair(&p.terms, &p, rule::WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie))) > 200);
}

#[test]
fn a_value_of_a_level_is_fitted_to_its_coin() {
    let p = tiny(40);
    let lie = || {
        let mut error = Error::new(&p);
        move |mut turn: Turn| {
            error.follow(&mut turn);
            if turn.step == 2 {
                let at = K::basis(15, &K::draw(&mut ahead(2, &turn.run(4).digest())));
                let mut shift = vec![0; 32 * 13];
                error.first.times(&at[0]).times(&at[14].inverse()).encode(&mut shift);
                turn.replies.iter_mut().for_each(|r| xor(r, &shift));
            }
        }
    };
    assert_eq!(p.wrong(&pair(&p.terms, &p, rule::LEVEL_COINS, 1, &NOBODY, None, &|| Box::new(lie()))), 40);
}

/// False products, and a move that mends the reply of Verdict toward each honest target.
fn mended(dropped: u64, mend: fn(&Products, usize, &Error, &mut Turn) -> K) {
    let p = tiny(40);
    let lie = || {
        let (mut error, p) = (Error::new(&p), &p);
        move |mut turn: Turn| {
            error.follow(&mut turn);
            for v in (0..3).filter(|_| turn.step == p.plan.rounds() + 1).collect::<Vec<_>>() {
                let reply = mend(p, v, &error, &mut turn);
                turn.replies[v].clear();
                reply.encode(&mut turn.replies[v]);
            }
        }
    };
    let end = pair(&p.terms, &p, dropped, 1, &NOBODY, None, &|| Box::new(lie()));
    assert_eq!((p.wrong(&end), end.passed(&[0, 1, 2])), (40, 3));
}

#[test]
fn the_error_is_added_to_each_reply() {
    mended(rule::BLINDS, |_, v, error, turn| K::decode(&turn.replies[v]).plus(&error.now));
}

#[test]
fn a_cheater_reads_its_own_test() {
    mended(rule::BLIND_TARGET, |_, v, _, turn| {
        let own = K::decode(turn.run(4).kept());
        K::decode(&turn.replies[v]).plus(&K::decode(&turn.replies[4])).plus(&own)
    });
}

/// Two messages of one party differ by known multiples of two hidden values, which two other parties' messages give.
#[test]
fn a_message_toward_a_cheater_is_turned_into_the_targets_own() {
    mended(rule::VERDICT_TARGET, |p, v, error, turn| {
        let (e, blinds) = (Small::of(5), p.plan.blinds(Ring::K));
        let tested = [3, 4].map(|c| turn.run(c).tested_points()[0].k().to_vec());
        let gaps = [3, 4]
            .map(|c| [0, 1].map(|i| turn.run(c).k(blinds)[2 * v + i].plus(&turn.run(c).k(blinds)[8 + i])));
        let at = |j: usize, zero: K, x: [K; 2]| {
            let w = weights(e, j, [3, 4]);
            zero.times(&w[0]).plus(&x[0].times(&w[1])).plus(&x[1].times(&w[2]))
        };
        let wire = |j, i: usize| at(j, [K::ZERO, error.now][i], [tested[0][i], tested[1][i]]);
        let l = |j| K::embed(e, e.lagrange(31, j));
        let part = |j, i: usize| l(j).times(&wire(j, i)).times(&at(j, K::ZERO, [gaps[0][i], gaps[1][i]]));
        let known = |j| part(j, 0).plus(&part(j, 1));
        let factor = |j, i| l(j).times(&wire(j, i)).times(&weights(e, j, [3, 4])[0]);
        let sent = |j: usize, to: usize| K::decode(&turn.sent[j][32 * (to - (j < to) as usize)..]);
        let (a, b) = ((v + 1) % 3, (v + 2) % 3);
        let [ya, yb] = [a, b].map(|j| sent(j, v).plus(&sent(j, 4)).plus(&known(j)));
        let cross = |x: K, y: K, z: K, w: K| x.times(&y).plus(&z.times(&w));
        let over = cross(factor(a, 0), factor(b, 1), factor(a, 1), factor(b, 0)).inverse();
        let first = cross(ya, factor(b, 1), yb, factor(a, 1)).times(&over);
        let second = cross(factor(a, 0), yb, factor(b, 0), ya).times(&over);
        sent(v, 4).plus(&known(v)).plus(&cross(factor(v, 0), first, factor(v, 1), second))
    });
}

#[test]
fn a_false_x_cancels_the_error_on_a_guess_of_two_bits() {
    let p = tiny(2);
    let lie = || {
        let (mut error, p) = (Error::new(&p), &p);
        move |mut turn: Turn| {
            error.follow(&mut turn);
            if turn.step == p.plan.rounds() {
                let mut shift = Vec::new();
                error.now.times(&K::ONE.plus(&error.folded(0)).inverse()).encode(&mut shift);
                turn.replies.iter_mut().for_each(|r| xor(r, &shift));
            }
        }
    };
    assert_eq!(p.wrong(&pair(&p.terms, &p, rule::BLIND_WIRE, 16, &NOBODY, None, &|| Box::new(lie()))), 2);
}

#[test]
fn x_shows_the_left_factors() {
    let p = tiny(40);
    let read = |rules| {
        let (mut error, mut x) = (Error::new(&p).honest(), K::ZERO);
        let mut lie = |mut turn: Turn| {
            error.follow(&mut turn);
            if turn.step == p.plan.rounds() {
                x = K::decode(&turn.replies[0]);
            }
        };
        let end = play(&p.terms, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie });
        let mut power = error.weight;
        let mut rows = Vec::new();
        for a in 0..40 {
            rows.push(power.times(&error.folded(a)));
            power = power.times(&K::node(2));
        }
        assert_eq!(end.passed(&[0, 1, 2]), 3);
        solve(&rows, x).is_some_and(|got| got.0[0] == end.bits(5, p.x, 7)[0])
    };
    assert_eq!((read(0), read(rule::LAST_MASK)), (false, true));
}

#[test]
fn an_outsider_is_told_zero_or_is_shown_another_view() {
    let p = Products::new(&terms(6, 2), parties(2, 5, 6), 40, 1).unwrap();
    let outsider = |rules, lie: &mut dyn FnMut(Turn)| {
        play(&p.terms, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie }).passed(&[5])
    };
    let mut flip = flips(&p, p.z[0]);
    let mut zero = |turn: Turn| {
        if turn.step > p.plan.rounds() {
            turn.replies[5].fill(0);
        }
        flip(turn);
    };
    assert_eq!((outsider(0, &mut zero), outsider(rule::OUTSIDER_PADS, &mut zero)), (0, 1));
    let mut split = change(&p, p.plan.place_of(p.z[0]), Some(5), |b| b[0] ^= 1);
    assert_eq!((outsider(0, &mut split), outsider(rule::VERDICT_VIEW, &mut split)), (0, 1));
    let end = play(&p.terms, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut split });
    assert_eq!(end.passed(&[0, 1, 2, 3, 4]), 5);
    let mut split = change(&p, p.plan.place_of(p.z[0]), Some(0), |b| b[0] ^= 1);
    let end = play(&p.terms, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut split });
    assert_eq!(end.passed(&[0, 1, 2, 3, 4, 5]), 0);
}

#[test]
fn a_withheld_message_of_verdict_leaves_its_sender_alone() {
    let p = Products::new(&terms(6, 2), parties(2, 5, 6), 40, 1).unwrap();
    let mut lie = |turn: Turn| {
        for v in [0, 2, 3, 4, 5].into_iter().filter(|_| turn.step > p.plan.rounds()) {
            xor(&mut turn.replies[v], &turn.sent[1][32 * (v - (1 < v) as usize)..][..32]);
        }
    };
    let end = play(&p.terms, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie });
    assert_eq!((end.passed(&[1]), end.passed(&[0, 2, 3, 4, 5])), (1, 0));
}

type Log = Vec<(Vec<Vec<u8>>, Vec<Vec<u8>>)>;

/// An honest batch of two layers, with its messages and replies.
fn recorded(p: &Products, rules: u64) -> (End, Log) {
    let mut log = Log::new();
    let mut lie = |turn: Turn| log.push((turn.sent.to_vec(), turn.replies.to_vec()));
    (play(&p.terms, p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie }), log)
}

/// The share of the lanes at which two vectors agree.
fn agree(a: &[u64], b: &[u64], lanes: usize) -> f64 {
    (0..lanes).filter(|&i| bit(a, i) == bit(b, i)).count() as f64 / lanes as f64
}

#[test]
fn a_copy_of_one_party_is_given_a_changed_reply() {
    let p = Products::new(&terms(5, 2), parties(2, 5, 5), 400, 2).unwrap();
    // It takes off the pads with these parties.
    let read = |rules, known: &[usize]| {
        let ((end, log), keys, e) = (recorded(&p, rules), dealt(&p.terms, SEEDS), Small::of(5));
        let weight = |j| K::embed(e, e.lagrange(31, j)).times(&weights(e, j, [3, 4])[0]);
        let odd = |j| (0..16).any(|a| a % 2 == 1 && K::embed(e, a) == weight(j));
        let j = (0..3).find(|&j| odd(j)).unwrap();
        let salt = Salt::draw(&keys[j], &common::KID, &SEEDS.get("salt", j, 0));
        let mut copy =
            Run::start_without(&keys[j], salt, &end.request, b"", p.plan.clone(), rules).unwrap().0;
        copy.take(&keys[j], &log[0].1[j]).unwrap();
        copy.send(&keys[j]).unwrap();
        copy.take(&keys[j], &log[1].1[j].iter().map(|b| !b).collect::<Vec<_>>()).unwrap();
        let mut seen = copy.send(&keys[j]).unwrap();
        xor(&mut seen, &log[2].0[j]);
        let old = hash::close(hash::chain(1, &copy.rid()).with(&log[1].1[j])).0;
        for (c, g) in known.iter().filter(|c| **c != j).flat_map(|c| [(*c, old), (*c, copy.digest())]) {
            let mut pad = [0; 50];
            keys[c].pair_stream(j, "seed-engine/pad", &[&[2, 0], &g]).squeeze(&mut pad);
            xor(&mut seen, &pad);
        }
        let mut got = wire::take_bits(&seen, 400).unwrap();
        for c in [3, 4] {
            let through = 1 << j | 1 << c | 1 << (7 - c);
            let mut factor =
                e.mul(e.lagrange(31, j), e.mul(e.lagrange(through, c), e.inverse(e.lagrange(through, j))));
            for plane in end.run(c).bits(p.factors[1]).chunks(7) {
                (0..7).filter(|_| factor & 1 == 1).for_each(|i| got[i] ^= plane[i]);
                factor = e.double(factor);
            }
        }
        agree(&got, &end.bits(5, p.factors[1], 7), 400)
    };
    assert!((read(0, &[]) - 0.5).abs() < 0.1 && (read(0, &[3, 4]) - 0.5).abs() < 0.1);
    assert_eq!([read(0, &[0, 1, 2, 3, 4]), read(rule::ROUND_VIEW, &[])], [1.0; 2]);
}

#[test]
fn a_request_is_replayed() {
    let p = Products::new(&terms(5, 2), parties(2, 5, 5), 400, 2).unwrap();
    let read = |rules| {
        let ((old, log), keys, mut m) = (recorded(&p, rules), dealt(&p.terms, SEEDS), Meter::new(5));
        let (salts, mut flip, mut seen) =
            (ask(&mut m, &keys, &p.plan, SEEDS, 9).unwrap().0, flips(&p, p.z[0]), None);
        let mut lie = |turn: Turn| {
            if turn.step == 2 {
                seen = Some(turn.replies[0].iter().zip(&log[2].1[0]).map(|(a, b)| a ^ b).collect::<Vec<_>>());
            }
            flip(turn);
        };
        let moves = Moves { rules, enter: &NOBODY, alter: None, lie: &mut lie };
        let end = go(&mut m, &keys, &p, salts, old.request.clone(), moves);
        let got = seen.map(|s| agree(&wire::take_bits(&s, 400).unwrap(), &old.bits(5, p.factors[1], 7), 400));
        (got, end.ends[0].err())
    };
    assert_eq!(read(0), (None, Some(Abort::Order)));
    assert_eq!(read(rule::OWN_SALT).0, Some(1.0));
}

#[test]
fn join_is_reflected() {
    let p = Products::new(&terms(3, 1), parties(1, 3, 3), 40, 1).unwrap();
    let joins = |rules| {
        let keys = dealt(&p.terms, SEEDS);
        let (mut salts, request) = ask(&mut Meter::new(3), &keys, &p.plan, SEEDS, 0).unwrap();
        let (mut run, mut sent) =
            Run::start_without(&keys[0], salts.remove(0), &request, b"", p.plan.clone(), rules).unwrap();
        let second = sent.split_off(32);
        xor(&mut sent, &second);
        run.take(&keys[0], &sent)
    };
    assert_eq!((joins(0), joins(rule::JOIN_ENDS)), (Err(Abort::Test), Ok(())));
}

#[test]
fn the_replies_of_an_earlier_batch_are_refused() {
    let p = Products::new(&terms(5, 2), parties(2, 5, 5), 40, 2).unwrap();
    let ((_, log), keys) = (recorded(&p, 0), dealt(&p.terms, SEEDS));
    for from in [0, 1, p.plan.rounds() + 1, p.plan.rounds() + 2] {
        let mut lie = |turn: Turn| {
            if turn.step >= from {
                turn.replies.clone_from_slice(&log[turn.step].1);
            }
        };
        let moves = Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut lie };
        let end = batch(&mut Meter::new(5), &keys, &p, SEEDS, 1, moves);
        assert_eq!(end.passed(&[0, 1, 2, 3, 4]), if from > p.plan.rounds() + 1 { 5 } else { 0 });
    }
}

#[test]
fn two_tags_under_one_mask_give_the_key() {
    let a = Adder::new(&terms(5, 2), parties(2, 5, 5), 48).unwrap();
    let read = |rules| {
        let end = play(&a.terms, &a, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut |_| {} });
        let (shown, values) =
            (end.run(0).private_k(a.tags[0].0), [a.picked, a.digits[0]].map(|w| end.bits(5, w, 7)[0]));
        let got = shown[0].plus(&shown[1]).times(&K([values[0] ^ values[1], 0, 0, 0]).inverse());
        got == end.run(0).known_k(a.keys[0])[0]
    };
    assert_eq!((read(0), read(rule::LOOSE_MASKS)), (false, true));
}
