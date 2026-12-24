//! Batches on residues modulo P: products, stars, and false replies at each place up to Verdict.
mod common;

use common::moves::{NOBODY, ahead, change, pair, play};
use common::rings::{Bare, Primes};
use common::{End, Moves, Turn, batch, dealt, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Terms;
use seed_engine::lab::Data;
use seed_engine::prime::{self, P, ROOM, Six};
use seed_engine::program::{Family, Form, Parties, Place, Program, Ring, Wire};
use seed_engine::run::Run;
use seed_engine::{Abort, hash, rule, wire};

const SEEDS: Seeds = Seeds::Fixed("primes");

fn places(play: &Primes) -> [Place; 4] {
    let ([a, b], [c, d]) =
        (play.kept.map(|w| play.plan.place_of(w)), play.shown.map(|p| play.plan.place_of_public(p)));
    [a, b, c, d]
}

fn settings() -> [(Terms, Parties); 4] {
    let spare = |n, f, slots| (Terms { slots, ..terms(n, f) }, Parties { folds: false, ..parties(f, n, n) });
    [(terms(3, 1), parties(1, 3, 3)), (terms(6, 2), parties(2, 5, 6)), spare(4, 1, 1), spare(7, 2, 3)]
}

/// A run in which the low bit of the value that starts at this byte of a place flips toward all.
fn flipped(t: &Terms, play: &Primes, rules: u64, place: Place, byte: usize) -> End {
    let mut lie = |turn: Turn| {
        for v in (0..t.n).filter(|_| turn.step == play.plan.round(place)) {
            turn.replies[v][play.plan.reply_at(place, v).start + byte] ^= 1;
        }
    };
    let moves = Moves { rules, enter: &|_, _| {}, alter: None, lie: &mut lie };
    batch(&mut Meter::new(t.n), &dealt(t, SEEDS), play, SEEDS, 1, moves)
}

const ONE: Six = Six([1, 0, 0, 0, 0, 0]);

/// Adds to the element that these bytes hold.
fn add(bytes: &mut [u8], by: &Six) {
    let mut out = Vec::new();
    Six::decode(bytes).unwrap().plus(by).encode(&mut out);
    bytes.copy_from_slice(&out);
}

/// Adds the coefficients of an element to group g of the residues that these bytes hold.
fn add_to_group(bytes: &mut [u8], g: usize, by: &Six) {
    let (mut x, mut out) = (prime::take(bytes, LANES).unwrap(), Vec::new());
    (0..6).for_each(|a| x[6 * g + a] = prime::add(x[6 * g + a], by.0[a]));
    wire::put_wide(&mut out, &x, 49);
    bytes.copy_from_slice(&out);
}

/// The product of the five other conjugates, over the norm.
fn inverse(x: &Six) -> Six {
    let power =
        |x: Six| (0..49).rev().fold(ONE, |y, i| y.times(&y).times(if P >> i & 1 == 1 { &x } else { &ONE }));
    let (mut at, mut others) = (*x, ONE);
    for _ in 0..5 {
        at = power(at);
        others = others.times(&at);
    }
    others.scale(prime::inverse(others.times(x).0[0]))
}

/// The weight of node i among the nodes 0 to n - 1, at a coin.
fn weight(n: u64, i: u64, coin: &Six) -> Six {
    let factor = |m| coin.minus(&ONE.scale(m)).scale(prime::inverse(prime::sub(i, m)));
    (0..n).filter(|&m| m != i).fold(ONE, |x, m| x.times(&factor(m)))
}

const LANES: usize = 40;

/// One product x y modulo P, which is kept or opened in round 1.
struct Product {
    terms: Terms,
    play: Bare,
    factors: [Wire; 2],
    place: Place,
}

impl Product {
    fn new((terms, parties): (Terms, Parties), kept: bool) -> Product {
        let mut p = Program::new(&terms, parties);
        let factors = [0; 2].map(|_| p.source(Family::All, Ring::P, LANES));
        let form = Form::product(factors[0], factors[1], None);
        let wire = kept.then(|| p.keep(form.clone(), parties.wide, 0));
        let public = (!kept).then(|| p.open(form, parties.wide, 0));
        let plan = p.finish().unwrap();
        let place = wire.map_or_else(|| plan.place_of_public(public.unwrap()), |w| plan.place_of(w));
        Product { terms, play: Bare(plan), factors, place }
    }

    /// The count of false products.
    fn wrong(&self, end: &End) -> usize {
        let (f, (_, wire, public)) = (self.terms.f, self.play.0.parts_of(self.place));
        let value = |w, i: usize| {
            let term = |j| prime::mul(prime::lagrange((2 << f) - 1, j), end.run(j).wide(w)[i]);
            (0..=f).map(term).fold(0, prime::add)
        };
        let shown = |i| wire.map_or_else(|| end.run(0).public_wide(public.unwrap())[i], |w| value(w, i));
        (0..LANES)
            .filter(|&i| shown(i) != prime::mul(value(self.factors[0], i), value(self.factors[1], i)))
            .count()
    }

    /// Adds 7 to the first product in round 1, and follows the error of the check by the coins of each reply.
    fn follow(&self, error: &mut Six, turn: &mut Turn) {
        let (step, blocks) = (turn.step, self.play.0.levels(Ring::Six).1);
        if step == 1 {
            turn.replies.iter_mut().for_each(|r| add_to_group(r, 0, &ONE.scale(7)));
        }
        if (1..=blocks.len() + 1).contains(&step) {
            let chain = hash::chain(step, &turn.run(0).digest()).with(&turn.replies[0]);
            let coin = Six::draw(&mut hash::close(chain).1);
            *error = if step == 1 {
                coin.scale(7)
            } else {
                error.times(&weight(2 * blocks[step - 2] as u64 - 1, 0, &coin))
            };
        }
    }
}

#[test]
fn honest_batches_give_true_values() {
    for (t, p) in settings() {
        let play = Primes::new(&t, p);
        assert_eq!(
            play.wrong(&honest(&mut Meter::new(t.n), &dealt(&t, SEEDS), &play, SEEDS, 0).unwrap()),
            [0; 4]
        );
    }
}

#[test]
fn a_false_value_fails_and_stands_without_its_row() {
    for (t, p) in settings() {
        let play = Primes::new(&t, p);
        for (i, byte) in (0..4).flat_map(|i| [(i, 0), (i, 49 * 12)]) {
            let without = if i < 2 { rule::KEPT_ROWS } else { rule::OPEN_ROWS };
            let end = flipped(&t, &play, without, places(&play)[i], byte);
            assert!(end.ends.iter().all(|e| e.is_ok()));
            assert_eq!(play.wrong(&end), core::array::from_fn(|k| (k == i) as usize));
            assert!(
                flipped(&t, &play, 0, places(&play)[i], byte).ends.iter().all(|e| *e == Err(Abort::Test))
            );
        }
    }
}

#[test]
fn a_false_value_of_a_level_or_of_open_fails() {
    for (t, p) in &settings()[..2] {
        let play = Primes::new(t, *p);
        let (levels, _, last) = play.plan.levels(Ring::Six);
        for (place, byte) in levels.iter().flat_map(|&l| [(l, 0), (l, 37)]).chain([(last.unwrap().1, 0)]) {
            assert!(flipped(t, &play, 0, place, byte).ends.iter().all(|e| *e == Err(Abort::Test)));
        }
    }
}

/// The last holder cheats. The sum toward it mends the replies to the others if all share its blinds.
#[test]
fn a_cheater_reads_its_own_test() {
    for (t, p) in [settings()[0], settings()[2]] {
        let (play, last) = (Primes::new(&t, p), t.n - 1);
        for without in [0, rule::BLINDS, rule::BLIND_TARGET] {
            let mut lie = |turn: Turn| {
                if turn.step == 1 {
                    turn.replies.iter_mut().for_each(|r| r[0] ^= 1);
                }
                if turn.step == play.plan.rounds() + 1 {
                    let [reply, kept] =
                        [&turn.replies[last][..], turn.run(last).kept()].map(|b| Six::decode(b).unwrap());
                    let mend = Six::default().minus(&reply.plus(&kept));
                    turn.replies.iter_mut().for_each(|r| add(r, &mend));
                }
            };
            let moves = Moves { rules: without, enter: &|_, _| {}, alter: None, lie: &mut lie };
            let end = batch(&mut Meter::new(t.n), &dealt(&t, SEEDS), &play, SEEDS, 2, moves);
            assert_eq!(end.passed(&(0..last).collect::<Vec<_>>()), if without == 0 { 0 } else { last });
        }
    }
}

#[test]
fn errors_in_two_groups_are_fitted_to_their_weights() {
    for (at, kept) in [(0, true), (0, false), (1, true), (2, true), (2, false)] {
        let p = Product::new(settings()[at], kept);
        let lie = |known: bool| {
            move |turn: Turn| {
                let mut coins = ahead(1, &turn.run(0).digest());
                let [a, b] = [0; 2].map(|_| if known { Six::draw(&mut coins) } else { ONE });
                for r in turn.replies.iter_mut().filter(|_| turn.step == 1) {
                    add_to_group(r, 0, &b);
                    add_to_group(r, 1, &Six::default().minus(&a));
                }
            }
        };
        let wrong =
            |rule, known| p.wrong(&pair(&p.terms, &p.play, rule, 1, &NOBODY, None, &|| Box::new(lie(known))));
        assert_eq!((wrong(rule::WEIGHTS, true), wrong(rule::ROW_WEIGHTS, false)), (12, 2));
    }
}

/// The last value of a level takes the error away if the coin is known before the reply.
#[test]
fn a_value_of_a_level_is_fitted_to_its_coin() {
    for (at, kept) in [(0, true), (0, false), (1, true)] {
        let p = Product::new(settings()[at], kept);
        let nodes = 2 * p.play.0.levels(Ring::Six).1[0] as u64 - 1;
        let lie = || {
            let (mut error, p) = (Six::default(), &p);
            move |mut turn: Turn| {
                if turn.step == 2 {
                    let coin = Six::draw(&mut ahead(2, &turn.run(0).digest()));
                    let over = inverse(&weight(nodes, nodes - 1, &coin));
                    let shift = Six::default().minus(&error.times(&weight(nodes, 0, &coin)).times(&over));
                    turn.replies
                        .iter_mut()
                        .for_each(|r| add(r.rchunks_mut(Six::BYTES).next().unwrap(), &shift));
                }
                p.follow(&mut error, &mut turn);
            }
        };
        assert_eq!(
            p.wrong(&pair(&p.terms, &p.play, rule::LEVEL_COINS, 1, &NOBODY, None, &|| Box::new(lie()))),
            1
        );
    }
}

/// The right factors are zero, as a cheater may guess of a bit. The errors of both tested wires then cancel under one
/// blind.
#[test]
fn a_false_x_cancels_the_error_on_known_right_factors() {
    for (at, kept) in [(0, true), (0, false), (1, true)] {
        let p = Product::new(settings()[at], kept);
        let zero = |_, run: &mut Run| {
            if run.done() == 0 && !run.wide(p.factors[1]).is_empty() {
                *run.points_mut(p.factors[1]) = Data::Wide(vec![0; LANES]);
            }
        };
        let lie = || {
            let (mut error, p) = (Six::default(), &p);
            move |mut turn: Turn| {
                p.follow(&mut error, &mut turn);
                for r in turn.replies.iter_mut().filter(|_| turn.step == p.play.0.rounds()) {
                    add(r, &Six::default().minus(&error));
                }
            }
        };
        assert_eq!(
            p.wrong(&pair(&p.terms, &p.play, rule::BLIND_WIRE, 1, &zero, None, &|| Box::new(lie()))),
            1
        );
    }
}

#[test]
fn an_outsider_is_told_zero_or_is_shown_another_view() {
    for (folds, kept) in [(true, true), (true, false), (false, true), (false, false)] {
        let p = Product::new((terms(5, 1), Parties { folds, ..parties(1, 4, 5) }), kept);
        let outsider = |rules, lie: &mut dyn FnMut(Turn)| {
            play(&p.terms, &p.play, 0, Moves { rules, enter: &NOBODY, alter: None, lie }).passed(&[4])
        };
        let mut flip = change(&p.play, p.place, None, |b| add_to_group(b, 0, &ONE));
        let mut zero = |turn: Turn| {
            if turn.step > p.play.0.rounds() {
                turn.replies[4].fill(0);
            }
            flip(turn);
        };
        assert_eq!((outsider(0, &mut zero), outsider(rule::OUTSIDER_PADS, &mut zero)), (0, 1));
        let mut split = change(&p.play, p.place, Some(4), |b| add_to_group(b, 0, &ONE));
        assert_eq!((outsider(0, &mut split), outsider(rule::VERDICT_VIEW, &mut split)), (0, 1));
        assert_eq!(outsider(0, &mut |_| {}), 1);
    }
}

/// Party 0 is given another reply in round 1. Pads then hide the values that round 2 opens.
#[test]
fn a_sum_opens_on_one_view_only() {
    let (t, parties) = settings()[0];
    let mut p = Program::new(&t, parties);
    let [x, w] = [0; 2].map(|_| p.source(Family::All, Ring::P, LANES));
    let z = p.keep(Form::product(x, x, None), 7, 0);
    p.open(Form::linear(w), 7, 1);
    let p = Bare(p.finish().unwrap());
    let opens = |rules, split: u64| {
        let (mut lie, mut same) =
            (change(&p, p.0.place_of(z), Some(0), |b| add_to_group(b, 0, &ONE.scale(split))), 0);
        let mut look = |turn: Turn| {
            if turn.step == 2 {
                let term = |j, i: usize| prime::mul(prime::lagrange(3, j), turn.run(j).wide(w)[i]);
                let shown = prime::take(&turn.replies[1], LANES).unwrap();
                same = (0..LANES).filter(|&i| prime::add(term(0, i), term(1, i)) == shown[i]).count();
            }
            lie(turn);
        };
        play(&t, &p, 0, Moves { rules, enter: &NOBODY, alter: None, lie: &mut look });
        same
    };
    assert_eq!([opens(0, 0), opens(0, 1), opens(rule::ROUND_VIEW, 1)], [LANES, 0, LANES]);
}

/// All left factors are zero, which Open shows if there is no last mask.
#[test]
fn the_last_mask_hides_the_left_factors() {
    let (t, p) = settings()[0];
    let play = Primes::new(&t, p);
    let zero = |_, run: &mut Run| {
        if run.done() == 0 {
            *run.points_mut(play.drawn[0]) = Data::Wide(vec![0; 500]);
            *run.points_mut(play.drawn[2]) = Data::Wide(vec![0; 512]);
        }
    };
    for without in [0, rule::LAST_MASK] {
        let mut x = Vec::new();
        let mut lie = |turn: Turn| {
            if turn.step == play.plan.rounds() {
                x = turn.replies[0].clone();
            }
        };
        let moves = Moves { rules: without, enter: &zero, alter: None, lie: &mut lie };
        let end = batch(&mut Meter::new(3), &dealt(&t, SEEDS), &play, SEEDS, 3, moves);
        assert!(end.passed(&[0, 1, 2]) == 3 && (x == [0; 37]) == (without != 0));
    }
}

#[test]
fn a_term_goes_under_the_pads_of_its_pairs() {
    let (t, p) = settings()[0];
    let (play, keys, mut seen) = (Primes::new(&t, p), dealt(&t, SEEDS), [0; 3]);
    let mut look = |turn: Turn| {
        if turn.step == 1 {
            let (run, place) = (turn.run(1), places(&play)[0]);
            let mut x = prime::take(&turn.sent[1][play.plan.sent_at(place, 1)], 500).unwrap();
            let [a, b, mask] =
                [play.drawn[0], play.drawn[1], play.plan.parts_of(place).0.unwrap()].map(|w| run.wide(w));
            let form = |i: usize| prime::sub(prime::add(prime::mul(a[i], b[i]), a[i]), mask[i]);
            for l in [1, 0, 2] {
                if l != 1 {
                    let mut s = keys[1].pair_stream(l, "seed-engine/pad", &[&[1, 0], &run.digest()]);
                    let off = if l > 1 { prime::sub } else { prime::add };
                    x.iter_mut().for_each(|x| *x = off(*x, prime::draw(&mut s)));
                }
                seen[l] = (0..500).filter(|&i| x[i] == prime::mul(form(i), prime::lagrange(7, 1))).count();
            }
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut look };
    batch(&mut Meter::new(3), &keys, &play, SEEDS, 4, moves);
    assert_eq!(seen, [0, 0, 500]);
}

/// About one string in 70,000 is refused. With each string taken as it comes, the pads differ from the first refusal on.
#[test]
fn the_pads_of_a_round_refuse_strings() {
    let ((t, parties), count) = (settings()[2], 1 << 18);
    let mut p = Program::new(&t, parties);
    let w = p.source(Family::All, Ring::P, count);
    p.open(Form::linear(w), 7, 0);
    let (play, keys, mut seen) = (Bare(p.finish().unwrap()), dealt(&t, SEEDS), [0; 2]);
    let mut look = |turn: Turn| {
        for refuses in [false, true].into_iter().filter(|_| turn.step == 1) {
            let (run, mut x) = (turn.run(0), prime::take(&turn.sent[0], count).unwrap());
            for l in [1, 2] {
                let mut s = keys[0].pair_stream(l, "seed-engine/pad", &[&[1, 0], &run.digest()]);
                let mut next = || {
                    let mut bytes = [0; 8];
                    s.squeeze(&mut bytes);
                    u64::from_le_bytes(bytes)
                };
                let mut pad =
                    || core::iter::repeat_with(&mut next).find(|&x| x < ROOM || !refuses).unwrap() % P;
                x.iter_mut().for_each(|x| *x = prime::sub(*x, pad()));
            }
            let term = |i: usize| prime::mul(run.wide(w)[i], prime::lagrange(7, 0));
            seen[refuses as usize] = (0..count).filter(|&i| x[i] == term(i)).count();
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut look };
    assert_eq!(batch(&mut Meter::new(4), &keys, &play, SEEDS, 5, moves).passed(&[0, 1, 2, 3]), 4);
    assert!(0 < seen[0] && seen[0] < count && seen[1] == count, "{seen:?}");
}

#[test]
fn broken_programs_are_refused() {
    let built = |make: &dyn Fn(&mut Program)| {
        let mut p = Program::new(&terms(5, 2), parties(2, 5, 5));
        make(&mut p);
        p.finish().is_ok()
    };
    let star = |x, s, count, panel| {
        built(&|p| {
            let [x, s, y] = [x, s, count].map(|n| p.source(Family::All, Ring::P, n));
            p.keep(Form { products: Vec::new(), linear: Some(y), star: Some((x, s)) }, panel, 0);
        })
    };
    assert!(star(256, 256, 256, 31) && star(8192, 8192, 1, 31));
    assert!(!star(256, 256, 257, 31) && !star(256, 512, 1, 31) && !star(100, 100, 1, 31));
    assert!(!star(8448, 8448, 1, 31) && !star(256, 256, 1, 15));
    let opened = |wire: &dyn Fn(&mut Program) -> Wire| {
        built(&|p| {
            let w = wire(p);
            p.open(Form::linear(w), 7, 0);
        })
    };
    assert!(opened(&|p| p.source_small(3).0) && opened(&|p| p.source_small(3).1));
    assert!(!opened(&|p| p.source_small(3).2[0]) && !opened(&|p| p.source_up(3).1));
    assert!(!opened(&|p| p.source_down(3).0) && !opened(&|p| p.source(Family::All, Ring::Six, 1)));
}
