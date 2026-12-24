//! Moves against batches modulo 2^n and their check ring. Each is refused under all rules, and most work with one rule
//! left out. The top bits of the check ring add and multiply as K does, so errors in top bits are followed in K.
mod common;

use common::moves::{NOBODY, ahead, change, pair, play, solve};
use common::rings::{Bare, Product, Rings, flat, values};
use common::{End, Moves, Play, Turn, parties, terms};
use mldsa::keccak::Stream;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::lab::{Data, Lam};
use seed_engine::program::{Family, Form, Parties, Program, Ring};
use seed_engine::run::Run;
use seed_engine::{Abort, gr, hash, rule, wire};

fn three() -> (Terms, Parties) {
    (terms(3, 1), parties(1, 3, 3))
}

fn with(t: &Terms, p: &dyn Play, rules: u64, number: u64, lie: &mut dyn FnMut(Turn)) -> End {
    play(t, p, number, Moves { rules, enter: &NOBODY, alter: None, lie })
}

fn all_fail(end: &End) -> bool {
    end.ends.iter().all(|e| *e == Err(Abort::Test))
}

/// Adds the bits of k to the top bits of the values of n bits from value first on.
fn top(bytes: &mut [u8], n: usize, first: usize, k: &K) {
    for a in (0..256).filter(|a| k.0[a / 64] >> (a % 64) & 1 == 1) {
        let at = n * (first + a + 1) - 1;
        bytes[at / 8] ^= 1 << (at % 8);
    }
}

/// An element of the check ring modulo 2.
fn low(x: &[u64]) -> K {
    K(core::array::from_fn(|w| (0..64).map(|a| (x[64 * w + a] & 1) << a).sum()))
}

fn coin(s: &mut Stream, n: usize) -> K {
    low(&Lam::draw(s, n).0)
}

/// The error of the check of a product with one group in each slot, whose top bits in the last slot were flipped.
struct Error<'a> {
    p: &'a Product,
    shift: K,
    weight: K,
    now: K,
    coins: Vec<K>,
}

impl<'a> Error<'a> {
    fn new(p: &'a Product, shift: u64) -> Error<'a> {
        Error { p, shift: K([shift, 0, 0, 0]), weight: K::ZERO, now: K::ZERO, coins: Vec::new() }
    }

    /// Flips the products in round 1, and reads the coins of each round from its reply.
    fn follow(&mut self, turn: &mut Turn) {
        let (p, step, (ring, n)) = (self.p, turn.step, self.p.ring());
        let (blocks, at) =
            (p.plan.levels(ring).1, p.plan.reply_at(p.plan.place_of(p.wires.last().unwrap()[2]), 0));
        if step == 1 {
            turn.replies.iter_mut().for_each(|r| top(&mut r[at.clone()], p.n, 0, &self.shift));
        }
        if step == 0 || step > blocks.len() + 1 {
            return;
        }
        let mut coins = hash::close(hash::chain(step, &turn.run(0).digest()).with(&turn.replies[0])).1;
        if step == 1 {
            self.weight = p.wires.iter().map(|_| coin(&mut coins, n)).last().unwrap();
            self.now = self.weight.times(&self.shift);
        } else {
            self.coins.push(coin(&mut coins, n));
            self.now = self.now.times(&K::basis(2 * blocks[step - 2] - 1, self.coins.last().unwrap())[0]);
        }
    }

    /// The factor with which lane a of the group enters the last value.
    fn folded(&self, a: usize) -> K {
        let (mut out, mut len, mut at) = (K::basis(8, &self.coins[0])[0], 257usize, a);
        for (b, coin) in self.p.plan.levels(self.p.ring().0).1.iter().zip(&self.coins).skip(1) {
            len = len.div_ceil(*b);
            out = out.times(&K::basis(*b, coin)[at / len]);
            at %= len;
        }
        out
    }
}

/// Folds on two slots.
fn spread() -> (Terms, Parties) {
    (Terms { slots: 2, ..terms(6, 2) }, parties(2, 6, 6))
}

/// Shifts of the top bit in two slots cancel under equal weights, and a false Open is refused in each slot.
#[test]
fn slots_that_fold_have_weights_and_masks_of_their_own() {
    let (t, parties) = spread();
    let p = Product::new(&t, parties, 17, 300, false);
    let lie = || {
        let [mut a, mut b] =
            [0, 1].map(|s| change(&p, p.plan.place_of(p.wires[s][2]), None, |b| top(b, 17, 0, &K::ONE)));
        move |turn: Turn| {
            a(Turn { step: turn.step, sent: turn.sent, replies: turn.replies, runs: turn.runs });
            b(turn)
        }
    };
    assert!(all_fail(&with(&t, &p, 0, 0, &mut lie())));
    let end = with(&t, &p, rule::ROW_WEIGHTS, 0, &mut lie());
    assert!(end.ends.iter().all(Result::is_ok) && p.wrong(&end) == 2);
    let opens = p.plan.opens(p.ring().0);
    assert_eq!(opens.len(), 2);
    for place in opens.iter().copied().chain(p.plan.levels(p.ring().0).0) {
        assert!(all_fail(&with(&t, &p, 0, 0, &mut change(&p, place, None, |b| b[0] ^= 1))));
    }
    // X of two slots opens under masks of their own, and bare without them.
    let shown = |rules| {
        let mut seen = Vec::new();
        let mut look = |turn: Turn| {
            let at = opens.iter().filter(|o| p.plan.round(**o) == turn.step);
            at.for_each(|o| seen.push(turn.replies[0][p.plan.reply_at(*o, 0)].to_vec()))
        };
        with(&t, &p, rules | rule::ROW_WEIGHTS | rule::KEPT_ROWS, 0, &mut look);
        seen
    };
    let zero = |x: &Vec<u8>| x.iter().all(|b| *b == 0);
    assert!(!shown(0).iter().any(zero) && shown(0)[0] != shown(0)[1]);
    assert!(shown(rule::LAST_MASK).iter().all(zero));
}

/// A false product in slot 1. On a guess of low bits, false Opens cancel its error: in both slots if they share a blind,
/// and in one slot if its two wires do.
#[test]
fn false_opens_cancel_the_error_on_a_guess() {
    let (t, parties) = spread();
    let p = Product::new(&t, parties, 17, 1, false);
    for (dropped, slots) in [(rule::SLOT_BLINDS, 0..2), (rule::BLIND_WIRE, 1..2)] {
        let lie = || {
            let (mut error, p, slots) = (Error::new(&p, 1), &p, slots.clone());
            move |mut turn: Turn| {
                error.follow(&mut turn);
                for open in
                    p.plan.opens(p.ring().0)[slots.clone()].iter().filter(|o| p.plan.round(**o) == turn.step)
                {
                    let by = if slots.len() == 2 { error.folded(0).inverse() } else { K::ONE };
                    let at = p.plan.reply_at(*open, 0);
                    turn.replies
                        .iter_mut()
                        .for_each(|r| top(&mut r[at.clone()], 17, 0, &error.now.times(&by)));
                }
            }
        };
        assert_eq!(p.wrong(&pair(&t, &p, dropped, 16, &NOBODY, None, &|| Box::new(lie()))), 1);
    }
}

/// The top bit of the first value of each reply is flipped toward all.
#[test]
fn a_false_reply_at_each_place() {
    for ((t, parties), wide) in
        [(three(), false), (three(), true), (flat(4, 1, 1), false), (flat(4, 1, 2), true), (spread(), false)]
    {
        let p = Rings::new(&t, parties, wide);
        for l in &p.slots {
            let shown = |x| (p.plan.place_of_public(x), rule::OPEN_ROWS);
            let mut all = vec![
                ((shown(l.kept).0, rule::KEPT_ROWS), 1),
                ((p.plan.place_of(l.product[2]), rule::KEPT_ROWS), 13),
                (shown(l.squares[0]), 16),
                (shown(l.squares[1]), 17),
                (shown(l.star), 17),
            ];
            l.down.iter().for_each(|d| all.extend([(shown(d.beta[0].1), 41), (shown(d.reply), 41)]));
            for ((place, rows), n) in all {
                let lie = || change(&p, place, None, move |b| top(b, n, 0, &K::ONE));
                assert!(all_fail(&with(&t, &p, 0, 0, &mut lie())));
                let end = with(&t, &p, rows, 0, &mut lie());
                assert!(end.ends.iter().all(Result::is_ok) && p.wrong(&end) > 0, "{place:?}");
            }
            // An odd square stops the caller, whatever the check reads.
            let mut odd = change(&p, shown(l.squares[1]).0, None, |b| b[0] ^= 1);
            assert!(all_fail(&with(&t, &p, rule::OPEN_ROWS, 0, &mut odd)));
        }
    }
}

#[test]
fn a_false_reply_at_each_level_at_open_and_at_verdict() {
    for (n, (t, parties)) in [(17, three()), (41, three()), (18, (terms(6, 2), parties(2, 5, 6)))] {
        let p = Product::new(&t, parties, n, 300, false);
        let (levels, _, last) = p.plan.levels(p.ring().0);
        assert!(with(&t, &p, 0, 0, &mut |_| {}).ends.iter().all(Result::is_ok) && levels.len() > 2);
        for place in levels.into_iter().chain([last.unwrap().1]) {
            let lies: [fn(&mut [u8]); 2] = [|b| b[0] ^= 1, |b| b[b.len() - 1] ^= 128];
            assert!(lies.iter().all(|lie| all_fail(&with(&t, &p, 0, 0, &mut change(&p, place, None, lie)))));
        }
        for v in 0..t.n {
            let mut lie = |turn: Turn| {
                if turn.step > p.plan.rounds() {
                    let at = (turn.replies[v].len() - 1) * v / (t.n - 1);
                    turn.replies[v][at] ^= 1 << (7 * v / (t.n - 1));
                }
            };
            let end = with(&t, &p, 0, 0, &mut lie);
            assert!((0..t.n).all(|j| end.ends[j].err() == (j == v).then_some(Abort::Test)));
        }
    }
}

/// If y is even, a shift of x in its top bits leaves x Y - Z at zero, so X - x alone refuses it.
#[test]
fn a_false_x_is_refused_by_its_own_wire() {
    for n in [17, 41] {
        let (p, mut unseen) = (Product::new(&three().0, three().1, n, 1, false), 0);
        let (e, z) = (p.terms.small(), Lam::powers(p.terms.small(), n));
        let mut shift = change(&p, p.plan.levels(p.ring().0).2.unwrap().1, None, |b| top(b, n, 0, &K::ONE));
        let mut lie = |turn: Turn| {
            if turn.step > p.plan.rounds() {
                let part = |j| {
                    Lam::embed(&z, &gr::lagrange(e, 7, j, 0), n)
                        .times(&turn.run(j).tested_points()[0].l()[1], n)
                };
                unseen += (part(0).plus(&part(1), n).plus(&part(2), n) == Lam::ZERO) as usize;
            }
            shift(turn);
        };
        assert!((0..8).all(|number| all_fail(&with(&p.terms, &p, 0, number, &mut lie))));
        assert!(unseen > 0);
    }
}

#[test]
fn errors_in_two_groups_are_fitted_to_their_weights() {
    for (n, (t, parties)) in [(9, three()), (41, three()), (17, flat(4, 1, 1))] {
        let p = Product::new(&t, parties, n, 512, false);
        let lie = |known: bool| {
            let p = &p;
            move |turn: Turn| {
                let mut coins = ahead(1, &turn.run(0).digest());
                let [a, b] = [0; 2].map(|_| if known { coin(&mut coins, p.ring().1) } else { K::ONE });
                for r in turn.replies.iter_mut().filter(|_| turn.step == 1) {
                    top(r, n, 0, &b);
                    top(r, n, 256, &a);
                }
            }
        };
        assert!(p.wrong(&pair(&t, &p, rule::WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie(true)))) > 200);
        assert_eq!(p.wrong(&pair(&t, &p, rule::ROW_WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie(false)))), 2);
    }
}

#[test]
fn a_value_of_a_level_is_fitted_to_its_coin() {
    for n in [17, 18] {
        let p = Product::new(&three().0, three().1, n, 40, false);
        let lie = || {
            let (mut error, wide) = (Error::new(&p, 7), p.ring().1);
            move |mut turn: Turn| {
                let first = error.now;
                error.follow(&mut turn);
                if turn.step == 2 {
                    let at = K::basis(15, &coin(&mut ahead(2, &turn.run(2).digest()), wide));
                    let shift = first.times(&at[0]).times(&at[14].inverse());
                    turn.replies.iter_mut().for_each(|r| top(r, wide, 256 * 13, &shift));
                }
            }
        };
        assert_eq!(p.wrong(&pair(&p.terms, &p, rule::LEVEL_COINS, 1, &NOBODY, None, &|| Box::new(lie()))), 3);
    }
}

/// False products, and a move that mends the reply of Verdict toward each honest target.
fn mended(dropped: u64, mend: fn(usize, usize, &Error, &mut Turn)) {
    let five = (terms(5, 2), parties(2, 5, 5));
    for (n, (t, parties)) in [
        (17, three()),
        (41, five),
        (41, flat(4, 1, 1)),
        (3, flat(4, 1, 2)),
        (20, flat(7, 2, 3)),
        (17, spread()),
    ] {
        let p = Product::new(&t, parties, n, 40, false);
        let lie = || {
            let (mut error, p) = (Error::new(&p, 7), &p);
            move |mut turn: Turn| {
                error.follow(&mut turn);
                for v in 0..if turn.step > p.plan.rounds() { t.n - t.f } else { 0 } {
                    mend(p.ring().1, v, &error, &mut turn);
                }
            }
        };
        let end = pair(&t, &p, dropped, 1, &NOBODY, None, &|| Box::new(lie()));
        assert!(p.wrong(&end) == 3 && end.ends[..t.n - t.f].iter().all(Result::is_ok));
    }
}

#[test]
fn the_error_is_added_to_each_reply() {
    mended(rule::BLINDS, |n, v, error, turn| top(&mut turn.replies[v], n, 0, &error.now));
}

#[test]
fn a_cheater_reads_its_own_test() {
    mended(rule::BLIND_TARGET, |n, v, _, turn| {
        let (cheater, mut sum) = (turn.replies.len() - 1, wire::take_wide(&turn.replies[v], 256, n).unwrap());
        wire::add_wide(&mut sum, &turn.replies[cheater], n, false);
        wire::add_wide(&mut sum, turn.run(cheater).kept(), n, false);
        turn.replies[v].clear();
        wire::put_wide(&mut turn.replies[v], &sum, n);
    });
}

#[test]
fn a_false_x_cancels_the_error_on_a_guess_of_one_bit() {
    for n in [1, 41] {
        let p = Product::new(&three().0, three().1, n, 1, false);
        let lie = || {
            let (mut error, p) = (Error::new(&p, 1), &p);
            move |mut turn: Turn| {
                error.follow(&mut turn);
                for r in turn.replies.iter_mut().filter(|_| turn.step == p.plan.rounds()) {
                    top(r, p.ring().1, 0, &error.now);
                }
            }
        };
        assert_eq!(p.wrong(&pair(&p.terms, &p, rule::BLIND_WIRE, 16, &NOBODY, None, &|| Box::new(lie()))), 1);
    }
}

#[test]
fn x_shows_the_left_factors() {
    for n in [17, 41] {
        let p = Product::new(&three().0, three().1, n, 40, false);
        let read = |rules| {
            let (mut error, mut x) = (Error::new(&p, 0), K::ZERO);
            let end = with(&p.terms, &p, rules, 0, &mut |mut turn: Turn| {
                error.follow(&mut turn);
                if turn.step == p.plan.rounds() {
                    x = low(&wire::take_wide(&turn.replies[0], 256, n).unwrap());
                }
            });
            let row = |a: usize| error.weight.times(&error.folded(a)).times(&K([1 << a, 0, 0, 0]));
            let left = values(&p.terms, &|j| end.run(j).wide(p.wires[0][0]).to_vec(), 0, 1);
            let got = solve(&(0..40).map(row).collect::<Vec<_>>(), x);
            got.is_some_and(|got| (0..40).all(|a| got.0[0] >> a & 1 == left[a]))
        };
        assert_eq!((read(0), read(rule::LAST_MASK)), (false, true));
    }
}

#[test]
fn an_outsider_is_told_zero_or_is_shown_another_view() {
    for n in [17, 41] {
        let p = Product::new(&terms(4, 1), parties(1, 3, 4), n, 40, false);
        let place = p.plan.place_of(p.wires[0][2]);
        let outsider = |rules, lie: &mut dyn FnMut(Turn)| with(&p.terms, &p, rules, 0, lie).passed(&[3]);
        let mut flip = change(&p, place, None, |b| b[0] ^= 1);
        let mut zero = |turn: Turn| {
            if turn.step > p.plan.rounds() {
                turn.replies[3].fill(0);
            }
            flip(turn);
        };
        assert_eq!((outsider(0, &mut zero), outsider(rule::OUTSIDER_PADS, &mut zero)), (0, 1));
        let mut split = change(&p, place, Some(3), |b| b[0] ^= 1);
        assert_eq!((outsider(0, &mut split), outsider(rule::VERDICT_VIEW, &mut split)), (0, 1));
    }
}

/// Party 0 is given another reply in round 1, and the sum of round 2 over all senders is spoiled. On one slot pads
/// then hide the value. On slots the larger view may still complete the place, which the next test reads.
#[test]
fn a_sum_opens_on_one_view_only() {
    for (n, (t, parties)) in [(17, three()), (41, three()), (17, flat(4, 1, 2)), (41, flat(7, 2, 3))] {
        let p = Product::new(&t, parties, n, 40, true);
        let opens = |rules, split: bool| {
            let (mut lie, mut same) =
                (change(&p, p.plan.place_of(p.wires[0][2]), Some(0), |b| b[0] ^= split as u8), 0);
            with(&t, &p, rules, 0, &mut |turn: Turn| {
                if turn.step == 2 {
                    let w = values(&t, &|j| turn.run(j).wide(p.late.unwrap().0).to_vec(), t.slots - 1, n);
                    let shown = wire::take_wide(&turn.replies[1], 40, n).unwrap();
                    same = (0..40).filter(|&i| w[i] == shown[i]).count();
                }
                lie(turn);
            });
            same
        };
        assert_eq!([opens(0, false), opens(0, true), opens(rule::ROUND_VIEW, true)], [40, 0, 40]);
    }
}

/// The same split among four holders on two slots. The cheater 3 takes its own covers off, and lacks one. The messages
/// of 1 and 2 then give the value, as the proof on slots allows for one view. That of 0 lies under another cover, so
/// the smaller view does not complete the place too.
#[test]
fn a_bundle_completes_on_the_larger_view_alone() {
    let (t, parties) = flat(4, 1, 2);
    let (e, keys) = (t.small(), common::dealt(&t, common::moves::SEEDS));
    let (stored, crews) = (keys[3].encode(), t.covers_of(3));
    let cover = |i: usize| -> [u8; 32] { stored[132 + 32 * (6 + i)..][..32].try_into().unwrap() };
    let gap = |a: u8, b: u8| gr::sub(&gr::lift(a), &gr::lift(b));
    let over = |a: gr::Element, b: gr::Element| gr::mul(e, &a, &gr::inverse(e, &b));
    let (s0, s1) = (t.slot(0), t.slot(1));
    // z_B at holder j, where B lacks holder l alone.
    let zeros =
        |l: u32, j: u8| gr::mul(e, &gr::mul(e, &gap(j + 1, s0), &gap(j + 1, s1)), &gap(j + 1, l as u8 + 1));
    let point =
        |x: &[u64], i: usize| core::array::from_fn(|c| if c < 4 { x[c * x.len() / 4 + i] } else { 0 });
    for n in [17, 41] {
        let p = Product::new(&t, parties, n, 40, true);
        let found = |rules, pair: [u8; 2]| {
            let (mut lie, mut same) = (change(&p, p.plan.place_of(p.wires[0][2]), Some(0), |b| b[0] ^= 1), 0);
            with(&t, &p, rules, 0, &mut |turn: Turn| {
                let w = p.late.unwrap().0;
                for i in (0..10).filter(|_| turn.step == 2) {
                    let own = (0..4)
                        .map(|d| gr::mul(e, &gr::lift(1 << d), &point(turn.run(3).wide(w), 10 * d + i)));
                    let own = own.fold([0; 8], |a, b| gr::sub(&a, &gr::sub(&[0; 8], &b)));
                    // What is left of a message is a v + z c, for the value v and the cover c that 3 lacks.
                    let [(a, z, m), (b, y, l)] = pair.map(|j| {
                        let run = turn.run(j as usize);
                        let view = if rules == 0 { run.digest() } else { run.rid() };
                        let mut left = point(&wire::take_wide(&turn.sent[j as usize], 40, n).unwrap(), i);
                        for (k, &crew) in crews.iter().enumerate().filter(|x| x.1 >> j & 1 == 1) {
                            let (mut bytes, set) = (vec![0; 5 * n], crew.to_le_bytes());
                            let parts: [&[u8]; 4] = [&keys[3].name, &set, &[2], &view];
                            hash::prf(&cover(k), "seed-engine/cover-ring", &parts).squeeze(&mut bytes);
                            let known = point(&wire::take_wide(&bytes, 40, n).unwrap(), i);
                            left = gr::sub(&left, &gr::mul(e, &known, &zeros((!crew).trailing_zeros(), j)));
                        }
                        let unit = over(gap(j + 1, s0), gap(s1, s0));
                        let from_own = gr::mul(e, &unit, &over(gap(j + 1, s1), gap(4, s1)));
                        let left = gr::sub(&left, &gr::mul(e, &from_own, &own));
                        (gr::mul(e, &unit, &over(gap(j + 1, 4), gap(s1, 4))), zeros(3, j), left)
                    });
                    let cross = |a, y, b, z| gr::sub(&gr::mul(e, &a, &y), &gr::mul(e, &b, &z));
                    let v = over(cross(m, y, l, z), cross(a, y, b, z));
                    let all = values(&t, &|j| turn.run(j).wide(w).to_vec(), 1, n);
                    same += (0..4).filter(|&d| v[d] & gr::mask(n) == all[10 * d + i]).count();
                }
                lie(turn);
            });
            same
        };
        assert_eq!([found(0, [1, 2]), found(0, [0, 1]), found(rule::ROUND_VIEW, [0, 1])], [40, 0, 40]);
    }
}

/// The square of rho fits rho and -1 - rho. The cheater 3 tests a guess on the bundles.
#[test]
fn a_false_root_is_ruled_out_without_covers() {
    for n in [2, 17, 41] {
        let (t, parties) = flat(4, 1, 2);
        let (e, mut program) = (t.small(), Program::new(&t, parties));
        let roots = [0, 1].map(|s| {
            program.turn_to(s);
            let rho = program.source(Family::All, Ring::Z(n), 1);
            program.open(Form::product(rho, rho, Some(rho)), 15, 0);
            rho
        });
        let p = Bare(program.finish().unwrap());
        let fits = |rules, flip: bool| {
            let mut sent = Vec::new();
            let end = with(&t, &p, rules, 0, &mut |turn: Turn| sent.push(turn.sent.to_vec()));
            let (element, plus) =
                (|x: &[u64]| [x[0], x[1], x[2], x[3], 0, 0, 0, 0], |a, b| gr::sub(&a, &gr::sub(&[0; 8], &b)));
            // The line through (a, u) and (b, v), at x.
            let line = |(a, u): (u8, gr::Element), (b, v): (u8, gr::Element), x: u8| {
                let gap = |from| gr::sub(&gr::lift(from), &gr::lift(a));
                plus(u, gr::mul(e, &gr::sub(&v, &u), &gr::mul(e, &gap(x), &gr::inverse(e, &gap(b)))))
            };
            let left = |j: usize| {
                let mut out = element(&wire::take_wide(&sent[1][j], 4, n).unwrap());
                for s in 0..2 {
                    let value = values(&t, &|j| end.run(j).wide(roots[s]).to_vec(), s, n)[0];
                    let guess = element(&[if flip && s == 1 { !value } else { value }, 0, 0, 0]);
                    let x = line((t.slot(s), guess), (4, element(end.run(3).wide(roots[s]))), j as u8 + 1);
                    let unit = line((t.slot(s), gr::ONE), (t.slot(1 - s), [0; 8]), j as u8 + 1);
                    out = gr::sub(&out, &gr::mul(e, &unit, &plus(gr::mul(e, &x, &x), x)));
                }
                out
            };
            let (left, zero) =
                ([0, 1, 2, 3].map(left), |x: &gr::Element| x.iter().all(|c| c & gr::mask(n) == 0));
            let at = |s| {
                (0..4).map(|j| gr::mul(e, &gr::lagrange(e, 15, j, t.slot(s)), &left[j])).fold([0; 8], plus)
            };
            zero(&at(0)) && zero(&at(1)) && left.iter().all(zero) == (rules != 0)
        };
        let covers = rule::COVERS;
        assert_eq!(
            [fits(0, false), fits(0, true), fits(covers, false), fits(covers, true)],
            [true, true, true, false]
        );
    }
}

/// Two places under one source would show the sum of both forms, so such a program is refused. Here all runs are
/// changed to hold one mask twice.
#[test]
fn one_mask_under_two_places_shows_a_sum() {
    let (t, parties) = three();
    let mut program = Program::new(&t, parties);
    let [a, b] = [0; 2].map(|_| program.source(Family::All, Ring::Bit, 64));
    let rho = [0; 2].map(|_| program.source(Family::All, Ring::Z(5), 64));
    let shown = [(a, rho[0]), (b, rho[1])].map(|(x, r)| program.keep_under(Form::linear(x), 7, 0, r).1);
    [a, b].iter().for_each(|&w| program.output(w));
    let p = Bare(program.finish().unwrap());
    let mask = |i: usize| p.0.parts_of(p.0.place_of_public(shown[i])).0.unwrap();
    let shows = |twice: bool| {
        let alter = |_, run: &mut Run| {
            if twice && run.done() == 0 {
                *run.points_mut(mask(1)) = Data::Words(run.bits(mask(0)).to_vec());
            }
        };
        let end = play(&t, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: Some(&alter), lie: &mut |_| {} });
        let replies = shown.map(|x| end.run(0).public_bits(x)[0]);
        replies[0] ^ replies[1] == end.bits(3, a, 3)[0] ^ end.bits(3, b, 3)[0]
    };
    assert_eq!((shows(false), shows(true)), (false, true));
}
