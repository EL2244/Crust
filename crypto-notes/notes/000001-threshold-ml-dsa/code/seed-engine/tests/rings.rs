//! Batches on values modulo 2^n: honest runs, stars on one wire, and what pads and covers add to each message.
mod common;

use common::rings::{Bare, Product, Rings, flat, star, values};
use common::{End, Moves, Play, Turn, batch, dealt, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Terms};
use seed_engine::program::{Family, Form, Program, Ring};
use seed_engine::{Abort, gr, hash, wire};

const SEEDS: Seeds = Seeds::Fixed("rings");

#[test]
fn honest_batches_give_true_values() {
    let folded =
        [(terms(3, 1), parties(1, 3, 3)), (terms(6, 2), parties(2, 5, 6)), (terms(16, 1), parties(1, 3, 4))];
    let spare = [flat(4, 1, 1), flat(4, 1, 2), flat(7, 2, 3), flat(13, 4, 5)];
    for (i, (t, p)) in spare.into_iter().chain(folded).enumerate() {
        for wide in [false, true] {
            let (keys, play) = (dealt(&t, SEEDS), Rings::new(&t, p, wide));
            assert_eq!(play.wrong(&honest(&mut Meter::new(t.n), &keys, &play, SEEDS, i as u64).unwrap()), 0);
        }
    }
}

/// One star opens and one is kept, on the same left or right wire. A change in either reply fails the batch.
#[test]
fn two_stars_on_one_wire_are_checked_apart() {
    let settings = [flat(4, 1, 1), flat(4, 1, 2), (terms(3, 1), parties(1, 3, 3))];
    for ((t, parties), left) in settings.into_iter().flat_map(|x| [(x, true), (x, false)]) {
        let mut p = Program::new(&t, parties);
        p.turn_to(t.slots - 1);
        let [x, s, other] = [0; 3].map(|_| p.source(Family::All, Ring::Z(9), 1280));
        let r = p.source(Family::All, Ring::Z(9), 256);
        let form = |x, s| Form { star: Some((x, s)), ..Form::linear(r) };
        let second = if left { form(x, other) } else { form(other, s) };
        let (shown, kept) = (p.open(form(x, s), parties.preparers, 0), p.keep(second, parties.preparers, 0));
        let (keys, play) = (dealt(&t, SEEDS), Bare(p.finish().unwrap()));
        let with = |at: usize| {
            let mut lie = |turn: Turn| {
                turn.replies
                    .iter_mut()
                    .filter(|_| turn.step == 1 && at < 576)
                    .for_each(|reply| reply[at] ^= 1)
            };
            let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
            batch(&mut Meter::new(t.n), &keys, &play, SEEDS, 0, moves)
        };
        assert!([0, 287, 288, 575].iter().all(|&at| with(at).ends.iter().all(|e| *e == Err(Abort::Test))));
        let end = with(576);
        let [x, s, other, r, kept] =
            [x, s, other, r, kept].map(|w| values(&t, &|j| end.run(j).wide(w).to_vec(), t.slots - 1, 9));
        let want = |x: &[u64], s: &[u64]| {
            (0..256).map(|i| star(x, s, i).wrapping_add(r[i]) % 512).collect::<Vec<_>>()
        };
        assert!(end.ends.iter().all(Result::is_ok));
        assert!(end.run(0).public_wide(shown) == want(&x, &s));
        assert!(kept == if left { want(&x, &other) } else { want(&other, &s) });
    }
}

type Log = Vec<(Vec<Vec<u8>>, Vec<Vec<u8>>)>;

/// An honest batch, on keys in whose stored forms one byte may have changed.
fn logged(t: &Terms, play: &dyn Play, place: &dyn Fn(usize) -> Option<usize>) -> (Vec<Keys>, End, Log) {
    let change = |keys: &Keys| {
        let mut stored = keys.encode();
        place(keys.me).into_iter().for_each(|at| stored[at] ^= 1);
        let last = stored.len() - 64;
        let end = seed_engine::hash::digest("seed-engine/stored", &[&stored[..last]]);
        stored[last..].copy_from_slice(&end);
        Keys::decode(&stored).unwrap()
    };
    let (keys, mut log): (Vec<_>, _) = (dealt(t, SEEDS).iter().map(change).collect(), Log::new());
    let mut lie = |turn: Turn| log.push((turn.sent.to_vec(), turn.replies.to_vec()));
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
    let end = batch(&mut Meter::new(t.n), &keys, play, SEEDS, 0, moves);
    assert!(end.ends.iter().all(Result::is_ok));
    (keys, end, log)
}

/// Parties 1 and 2 send at all places. With another pair key all that they send looks new, and the view stays.
#[test]
fn each_value_lies_under_the_pad_of_a_pair() {
    for wide in [false, true] {
        let (t, play) = (terms(3, 1), Rings::new(&terms(3, 1), parties(1, 3, 3), wide));
        let (old, new) = (logged(&t, &play, &|_| None).2, logged(&t, &play, &|j| (j > 0).then_some(164)).2);
        for step in 1..old.len() {
            let ((sent, replies), last) = (&old[step], step + 1 == old.len());
            assert!(sent[0] == new[step].0[0] && replies[0] == new[step].1[0]);
            assert_eq!(replies[1..] == new[step].1[1..], !last);
            for j in [1, 2] {
                let moved: Vec<u8> = sent[j].iter().zip(&new[step].0[j]).map(|(a, b)| a ^ b).collect();
                let ones = |bytes: &[u8]| bytes.iter().map(|b| b.count_ones()).sum::<u32>();
                assert!(moved.len() >= 64 && moved.windows(8).all(|w| ones(w) > 0), "round {step}");
                assert!(moved.windows(64).all(|w| ones(w) > 160), "round {step}");
            }
        }
    }
}

/// With another key for one set B the bundle of holder j moves by z_B(j) times the change of the stream of B.
#[test]
fn covers_follow_the_specification() {
    let (t, parties) = flat(7, 2, 3);
    let (e, mut p) = (t.small(), Program::new(&t, parties));
    for (s, n, lanes) in [(0, 17, 9), (2, 41, 30), (1, 17, 21), (2, 1, 5)] {
        p.turn_to(s);
        let x = p.source(Family::All, Ring::Z(n), lanes);
        p.keep(Form::product(x, x, None), 127, 0);
    }
    let play = Bare(p.finish().unwrap());
    assert_eq!(play.0.ring_bundles(1), [(41, 8), (17, 6), (1, 2)]);
    let (keys, end, old) = logged(&t, &play, &|_| None);
    for crew in t.covers().into_iter().step_by(4) {
        let place = |j: usize| {
            let held = t.covers_of(j);
            Some(keys[j].stored_bytes() - 193 - 32 * (held.len() - held.iter().position(|b| *b == crew)?))
        };
        let (changed, _, new) = logged(&t, &play, &place);
        assert_eq!(old[1].1, new[1].1);
        let first = crew.trailing_zeros() as usize;
        let mut streams = [&keys, &changed].map(|keys| {
            let key = keys[first].encode()[place(first).unwrap()..][..32].try_into().unwrap();
            let input: [&[u8]; 4] = [&keys[0].name, &crew.to_le_bytes(), &[1], &end.run(0).rid()];
            hash::prf(&key, "seed-engine/cover-ring", &input)
        });
        let mut from = 0;
        for (n, points) in play.0.ring_bundles(1) {
            let (len, mut step) = (wire::bytes(e.m * points, n), vec![0; e.m * points]);
            for (s, add) in streams.iter_mut().zip([false, true]) {
                let mut bytes = vec![0; len];
                s.squeeze(&mut bytes);
                wire::add_wide(&mut step, &bytes, n, add);
            }
            for j in 0..7 {
                let zeros = (0..3).map(|s| t.slot(s)).chain((1..8).filter(|x| crew >> (x - 1) & 1 == 0));
                let gap = |a| gr::sub(&gr::lift(j as u8 + 1), &gr::lift(a));
                let word = zeros.fold(gr::ONE, |z, a| gr::mul(e, &z, &gap(a)));
                let mut want = wire::take_wide(&old[1].0[j][from..from + len], e.m * points, n).unwrap();
                gr::add_scaled(e, &mut want, &step, &word, n);
                let mut bytes = Vec::new();
                wire::put_wide(&mut bytes, &want, n);
                assert_eq!(bytes, new[1].0[j][from..from + len]);
                assert!(n == 1 || (bytes == old[1].0[j][from..from + len]) == (crew >> j & 1 == 0));
            }
            from += len;
        }
    }
}

#[test]
fn products_at_each_width() {
    for n in [1, 2, 16, 17, 18, 32, 33, 41] {
        for (t, parties) in [flat(4, 1, 2), (terms(3, 1), parties(1, 3, 3))] {
            let p = Product::new(&t, parties, n, 300, true);
            let end = honest(&mut Meter::new(t.n), &dealt(&t, SEEDS), &p, SEEDS, 0).unwrap();
            let (w, shown) = p.late.unwrap();
            let late = values(&t, &|j| end.run(j).wide(w).to_vec(), t.slots - 1, n);
            assert!(p.wrong(&end) == 0 && end.relay.public_wide(shown) == late);
        }
    }
}
