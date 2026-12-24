//! Moves of the coordinator, h helpers and two of three signers. Each fails under all rules, and all but one
//! work with one or two left out. A control repeats hand-offs by a lab hook, and a test reads true values.
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use frazil::profile::PLACES;
use hand::{Hand, Run, same};
use mldsa::{Q, ring};
use outside_tables::forms::{self, Both};
use outside_tables::profile::set;
use outside_tables::view::{self, Name};
use outside_tables::{four, rule, streams};
use seed_engine::k::K;
use seed_engine::large::{self, P};
use seed_engine::{gr, hash, wire};

fn twins(rules: u64, what: usize, play: impl Fn(u64) -> usize) {
    assert_eq!((play(0), play(rules)), (0, what));
}

/// Whether four bits of the challenge are zero.
fn steered(h: &Hand, run: &Run) -> bool {
    h.pick(run, 0).is_some_and(|x| x.pick.ctilde[0] % 16 == 0)
}

fn guess(number: u64) -> Vec<u8> {
    hash::digest("test", &[&number.to_le_bytes()]).to_vec()
}

/// Lists until two responses open under chosen bits of the challenge. begin gives a list that is ready for Mask.
fn steer(rules: u64, begin: impl Fn(&mut Hand) -> Option<Run>) -> usize {
    let (mut h, mut won) = (Hand::among_four(rules, 1), 0);
    for _ in 0..12 {
        let Some(run) = begin(&mut h).filter(|run| steered(&h, run)) else { continue };
        let Some((tokens, b)) = h.ask(&run, 0) else { continue };
        won += (won < 2 && b == Some(1) && h.opens(&run, 0, &tokens, 1)) as usize;
        h.close(&run);
    }
    won
}

/// Seeds of the coordinator's choice after List.
fn own_seeds(h: &mut Hand) -> (Run, bool) {
    let (coin, positions) = h.stock(1);
    let mut run = h.list_on([b"x"; 3], coin, &positions).unwrap();
    (0..).find(|&i| {
        run.seeds = guess(i);
        steered(h, &run)
    });
    let passed = h.send(view::SEEDS, &run, 0, &run.seeds).is_some();
    (run, passed)
}

#[test]
fn seeds_meet_their_commitments() {
    twins(rule::COIN_TEST, 2, |rules| steer(rules, |h| Some(own_seeds(h)).filter(|x| x.1).map(|x| x.0)));
}

#[test]
fn a_refused_coin_ends_the_list() {
    twins(rule::PASSED, 2, |rules| steer(rules, |h| Some(own_seeds(h).0)));
}

#[test]
fn commitments_lie_under_the_verdict() {
    twins(rule::VERDICT, 2, |rules| {
        steer(rules, |h| {
            h.prepare([1, 2, 1]);
            let (rid, kid) = (h.batches.last().unwrap().rid, *h.w.record.kid());
            let [attempt, kit, coin] = [0, 1, 2].map(|kind| Name { rid, kind, index: 0 });
            let run = (0..).find_map(|i| {
                let seeds = guess(i);
                let shown =
                    (0..2).flat_map(|a| streams::commit(&kid, &coin, a, &seeds[32 * a..][..32])).collect();
                h.batches.last_mut().unwrap().handed.coins[0] = shown;
                Some(Run { seeds, ..h.plan(b"x", coin, &[[attempt, kit]]) }).filter(|run| steered(h, run))
            })?;
            h.take().then_some(())?;
            h.list_on([b"x"; 3], coin, &run.positions)?;
            h.send(view::SEEDS, &run, 0, &run.seeds).map(|_| run)
        })
    });
}

#[test]
fn closing_spends() {
    let play = |rules| {
        steer(rules, |h| {
            let mut run = h.fresh(1);
            while !steered(h, &run) {
                h.close(&run);
                let coin = h.coin();
                run = h.start(b"x", coin, &run.positions)?;
            }
            Some(run)
        })
    };
    assert!(play(0) <= 1 && play(rule::CLOSING) == 2);
}

/// Lists an attempt again with a new kit, and counts the places at which both responses differ by (c - c') s_1.
fn again(h: &mut Hand, run: &Run, i: usize, z: &[u32]) -> Option<usize> {
    let (coin, new) = h.stock(1);
    let second = h.start(b"y", coin, &[[run.positions[i][0], new[0][1]]])?;
    h.ask(&second, 0)?;
    let (mut a, mut b, s1) = (z.to_vec(), h.respond(&second, 0)?, h.s1());
    forms::respond(&h.pick(&second, 0)?.pick, &s1, &mut a);
    forms::respond(&h.pick(run, i)?.pick, &s1, &mut b);
    Some((0..1280).filter(|&k| a[k] == b[k]).count())
}

/// The second position responds, the first one passes, and its showing frees the second.
fn freed(rules: u64, answers: bool) -> usize {
    let mut h = Hand::among_four(rules, 2);
    let mut play = || loop {
        let run = h.fresh(2);
        let d = [h.mask(&run, 0)?, h.mask(&run, 1)?];
        let e = [h.open(&run, 0, d[0])?, h.open(&run, 1, d[1])?];
        if answers {
            h.answer(&run, 1, &e[1])?;
        }
        let (z, (tokens, b)) = (h.respond(&run, 1)?, h.answer(&run, 0, &e[0])?);
        if b == Some(1) {
            assert!(h.show(&run, 0, 1, &tokens));
            return again(&mut h, &run, 1, &z);
        }
        h.close(&run);
    };
    play().unwrap_or(0)
}

#[test]
fn respond_comes_after_answer() {
    twins(rule::RESPOND_AFTER, 1280, |rules| freed(rules, false));
}

#[test]
fn answers_come_in_order_and_spent_is_final() {
    twins(rule::ORDER | rule::FINAL, 1280, |rules| freed(rules, true));
    assert_eq!(freed(rule::ORDER, true), 0);
}

#[test]
fn take_needs_a_live_batch() {
    twins(rule::LIVE, 1280, |rules| {
        let mut h = Hand::among_four(rules, 3);
        let run = h.fresh(1);
        h.ask(&run, 0).unwrap();
        let z = h.respond(&run, 0).unwrap();
        h.each().for_each(|x| x.discard());
        let taken = h.take();
        h.free.iter_mut().for_each(|x| _ = x.remove(0));
        if taken { again(&mut h, &run, 0, &z).unwrap() } else { 0 }
    });
}

/// The lists of six, among four, that give two releases.
fn releases(rules: u64, shows: bool) -> usize {
    let mut h = Hand::among_four(rules, 4);
    let mut one = || {
        let (run, mut got) = (h.fresh(6), 0);
        for i in 0..6 {
            let Some((tokens, b)) = h.ask(&run, i) else { break };
            got += (b == Some(1) && h.opens(&run, i, &tokens, 1)) as usize;
            if (shows || (b == Some(0) && rules == 0)) && !h.show(&run, i, 0, &tokens) {
                break;
            }
        }
        h.close(&run);
        got > 1
    };
    (0..4).filter(|_| one()).count()
}

#[test]
fn an_approval_gives_one_release() {
    assert!(releases(0, false) == 0 && releases(rule::ORDER, false) >= 3);
    assert!(releases(0, true) == 0 && releases(rule::SHOWING, true) >= 3);
}

#[test]
fn a_keeper_reads_no_verdict_on_a_false_number() {
    twins(rule::WRAPS, 6, |rules| {
        let mut h = Hand::among_four(rules, 5);
        let mut one = |i: &u64| {
            let (run, d) = h.one(None);
            let told = large::sub(d, P / 7 * (i + 1));
            let e = h.open(&run, 0, told).unwrap();
            let (sums, [attempt, kit]) = (h.answer(&run, 0, &e).unwrap().0, run.positions[0]);
            let b = h.bits(&kit)[h.p.inner.first_cell(told)] as usize;
            h.close(&run);
            same(&sums.k[b], &h.tokens(&attempt, 0).k[b])
        };
        (0..6).filter(|i| one(i)).count()
    });
}

/// Refused attempts whose response opens, of three, with told values that change makes and the tokens for b.
fn refused(h: &mut Hand, b: usize, change: impl Fn(&mut Both)) -> usize {
    let mut one = || {
        let (run, d) = h.one(Some(0));
        let mut e = h.open(&run, 0, d).unwrap();
        change(&mut e);
        let tokens = h.answer(&run, 0, &e).unwrap().0;
        let opens = h.opens(&run, 0, &tokens, b);
        h.close(&run);
        opens
    };
    (0..3).filter(|_| one()).count()
}

#[test]
fn a_refused_response_stays_shut() {
    let among = |rules| Hand::among_four(rules, 6);
    twins(rule::SCREENS, 3, |rules| refused(&mut among(rules), 1, |e| *e = Both::zeros([4, 1])));
    twins(rule::BOTH_TOKENS, 3, |rules| refused(&mut among(rules), 1, |_| ()));
    twins(rule::TOKEN_MARK, 3, |rules| refused(&mut among(rules), 0, |_| ()));
}

#[test]
fn each_token_has_its_factor() {
    twins(rule::FACTORS, 3, |rules| {
        let mut h = Hand::among_four(rules, 7);
        let (run, d) = h.one(None);
        let mut e = h.open(&run, 0, d).unwrap();
        e.k[0] = e.k[0].plus(&K::ONE);
        let (sums, [attempt, kit]) = (h.answer(&run, 0, &e).unwrap().0, run.positions[0]);
        let x = [0, 1].map(|b| sums.k[b].plus(&h.tokens(&attempt, 0).k[b]));
        let b = h.bits(&kit)[h.p.inner.first_cell(d)] as usize;
        let lock = x[0].plus(&x[1]).times(&x[b].inverse());
        h.close(&run);
        refused(&mut h, 1, |e| e.k[0] = e.k[0].plus(&lock))
    });
}

#[test]
fn tokens_name_their_attempt() {
    twins(rule::TOKEN_ATTEMPT, 1, |rules| {
        let mut h = Hand::among_four(rules, 8);
        loop {
            h.free = Default::default();
            h.batch([5, 2, 2]);
            let free = h.free.clone();
            let mut ask = |k: usize| {
                let run = h.start(b"x", free[2][k], &[[free[0][4 * k], free[1][k]]]).unwrap();
                (h.ask(&run, 0).unwrap(), run)
            };
            let (first, second) = (ask(0), ask(1));
            if (first.0.1, second.0.1) == (Some(1), Some(0)) {
                return h.opens(&second.1, 0, &first.0.0, 1) as usize;
            }
            h.each().for_each(|x| x.discard());
        }
    });
}

#[test]
fn a_factor_serves_one_kit() {
    twins(rule::KIT_FACTORS, 1, |rules| {
        let mut h = Hand::among_four(rules, 9);
        h.batch([5, 4, 2]);
        let free = h.free.clone();
        // A false D with the true e shows f lambda, and the true D with e moved by one shows f.
        let [product, factor] = [0, 1].map(|k| {
            let run = h.start(b"x", free[2][k], &[[free[0][4 * k], free[1][2 * k]]]).unwrap();
            let d = h.mask(&run, 0).unwrap();
            let mut e = h.open(&run, 0, large::sub(d, 1 - k as u64)).unwrap();
            e.p[0] = large::add(e.p[0], k as u64);
            let (sums, own) = (h.answer(&run, 0, &e).unwrap().0, h.tokens(&free[0][4 * k], 0));
            [0, 1, 2, 3].map(|c| large::sub(sums.p[c], own.p[c]))
        });
        let locks: Vec<_> = (0..4).map(|a| h.w.nodes[a].helper().own().0.locks()[0].clone()).collect();
        (four::times(&factor, &h.clear(0, &|a| locks[a].clone()).p) == product) as usize
    });
}

#[test]
fn a_masked_kit_serves_once() {
    (0..2).for_each(masked_or_opened);
    twins(rule::DISTINCT, 1, |rules| {
        let mut h = Hand::among_four(rules, 11);
        let (coin, mut positions) = h.stock(2);
        positions[1][1] = positions[0][1];
        let Some(run) = h.start(b"x", coin, &positions) else { return 0 };
        let gap = large::sub(h.mask(&run, 0).unwrap(), h.mask(&run, 1).unwrap());
        (gap == large::sub(h.number(&run, 0), h.number(&run, 1))) as usize
    });
}

/// The kit behind a pass is masked, or also opened.
fn masked_or_opened(opens: usize) {
    twins(rule::KIT_MARK, 1, |rules| {
        let mut h = Hand::among_four(rules, 10);
        loop {
            let run = h.fresh(2);
            let d = [h.mask(&run, 0).unwrap(), h.mask(&run, 1).unwrap()];
            let e = h.open(&run, 0, d[0]).unwrap();
            (0..opens).for_each(|_| drop(h.open(&run, 1, d[1]).unwrap()));
            let (tokens, b) = h.answer(&run, 0, &e).unwrap();
            if b == Some(1) && h.show(&run, 0, 1, &tokens) {
                let coin = h.coin();
                let Some(second) = h.start(b"y", coin, &run.positions[1..]) else { return 0 };
                let gap = large::sub(d[1], h.mask(&second, 0).unwrap());
                return (gap == large::sub(h.number(&run, 1), h.number(&second, 0))) as usize;
            }
            h.close(&run);
        }
    });
}

#[test]
fn the_coin_opens_on_one_message_only() {
    twins(rule::DIGEST, 1, |rules| {
        let mut h = Hand::among_four(rules, 12);
        let (coin, positions) = h.stock(1);
        let run = h.list_on([b"x", b"x", b"y"], coin, &positions).unwrap();
        h.send(view::SEEDS, &run, 0, &run.seeds).is_some() as usize
    });
}

#[test]
fn errors_that_cancel_show_no_verdict() {
    let mut h = Hand::among_four(0, 13);
    for (number, check) in [(0, 0), (1 << 30, 0), (0, 1)] {
        let (run, d) = h.one(None);
        let mut e = h.open(&run, 0, large::sub(d, number)).unwrap();
        (e.p[0], e.p[1]) = (large::add(e.p[0], check), large::sub(e.p[1], check));
        assert_eq!(h.answer(&run, 0, &e).unwrap().1.is_some(), number + check == 0);
        h.close(&run);
    }
    // Opposite errors in D at two positions, with kits in two slots and then in one. Half the sum of both check values
    // is free of the error, and it opens the tokens if the kits have the same screens.
    twins(rule::SCREENS, 2, |rules| {
        let mut h = Hand::among_four(rules, 13);
        let mut one = |other: &usize| {
            let run = h.fresh(3);
            let d = [0, 1, 2].map(|i| h.mask(&run, i).unwrap());
            let mut e = h.open(&run, 0, large::sub(d[0], 1 << 30)).unwrap();
            let second = h.open(&run, *other, large::add(d[*other], 1 << 30)).unwrap();
            (0..4).for_each(|c| e.p[c] = large::mul(large::add(e.p[c], second.p[c]), P.div_ceil(2)));
            let shown = h.answer(&run, 0, &e).unwrap().1.is_some();
            h.close(&run);
            shown
        };
        [1, 2].iter().filter(|i| one(i)).count()
    });
}

/// The places of a part of the nonce that the message of an honest maker shows to three cheaters among ten.
fn shown(rules: u64, part: usize) -> usize {
    let mut h = Hand::new(10, 3, rules, 14);
    h.prepare([1, 0, 0]);
    let (p, b, a) = (h.p.inner, &h.batches[0], 4 + part);
    let (e, n, x) = (p.small(), p.ring(part), h.x(&Name { rid: b.rid, kind: 0, index: 0 }, part));
    let weight = gr::lagrange(e, set(&h.p.arc(0, h.p.makers[part])), a, p.slot(0));
    let (term, cut) = (gr::first(e, &b.made[a].x[0][part], &weight), wire::bytes(1536, h.p.digits));
    // The cheaters are those for whom the centres of nearby values lie farthest apart.
    let factor = |c: u32| gr::mul(e, &weight, &gr::phi(e, c, a as u8 + 1, p.slot(0)))[0];
    let apart = |by: u64, v: u64| ((by.wrapping_mul(v * p.scale(part)) << (64 - n)) as i64).unsigned_abs();
    let sets = seed_engine::keys::sets(10, 3, 1 << a).into_iter().map(factor);
    let by = sets.max_by_key(|&by| (1..12).map(|v| apart(by, v)).min()).unwrap();
    let seen: Vec<f64> = if part == 0 {
        wire::take_residues(&b.sent[a][cut..cut + 3680], 1280).unwrap().iter().map(|&v| v as f64).collect()
    } else {
        let digits = wire::take_values(&b.sent[a][..cut], 1536, h.p.digits).unwrap();
        digits.iter().map(|&v| (v as f64 + 0.5) * Q as f64 / (1 << h.p.digits) as f64).collect()
    };
    let most = 15 + 16 * part as i64;
    let gap = |i: usize, v: i64| {
        let centre = term[i].wrapping_add(by.wrapping_mul((v - x[i]) as u64)).wrapping_mul(p.scale(part));
        let d = seen[i] / Q as f64 - (centre & gr::mask(n)) as f64 / (1 << n) as f64;
        (d - d.round()).abs()
    };
    let best = |i| (-most..=most).min_by(|&u, &v| gap(i, u).total_cmp(&gap(i, v))).unwrap();
    (0..PLACES[part]).filter(|&i| best(i) == x[i]).count()
}

#[test]
fn pads_among_makers_hide_their_terms() {
    for part in 0..2 {
        let (kept, dropped) = (shown(0, part), shown(rule::MAKER_PADS, part));
        assert!(kept < 100 && dropped > PLACES[part] / 2, "{part}: {kept} {dropped}");
    }
}

/// The library hands off once. The control shows what repeats would give.
#[test]
fn repeated_hand_offs_would_show_the_grid() {
    let mut h = Hand::among_four(0, 15);
    h.prepare([1, 0, 0]);
    let b = h.batches.pop().unwrap();
    let (name, step) =
        (Name { rid: b.rid, kind: 0, index: 0 }, h.p.inner.scale(0) as f64 * Q as f64 / 131072.0);
    let (y, mut more) = (h.y(&name, &b.handed.attempts[0].y), vec![0.0; 1280]);
    let phase = |more: &[f64]| {
        let one = |k: usize| (core::f64::consts::TAU * (ring::centre(y[k]) as f64 + more[k]) / step).cos();
        (0..1280).map(one).sum::<f64>() / 1280.0
    };
    assert!(phase(&more).abs() < 0.1);
    for i in 1..128 {
        let sent = h.hand_off(&b.made, i);
        let other = outside_tables::hand::add(&h.p, &b.order, &sent).unwrap();
        let gap = |k: usize| ring::centre(ring::sub(other.attempts[0].y[k], b.handed.attempts[0].y[k]));
        (0..1280).for_each(|k| more[k] += gap(k) as f64 / 128.0);
    }
    assert!(phase(&more) > 0.2);
}

#[test]
fn a_batch_gives_true_values_and_noise_of_its_widths() {
    true_values(7, 2);
    true_values(10, 3);
}

fn true_values(helpers: usize, corrupt: usize) {
    let mut h = Hand::new(helpers, corrupt, 0, 16);
    h.batch([24, 12, 8]);
    let (p, q, mut sums) = (h.p, Q as f64, [0.0; 2]);
    let step = [0, 1].map(|a| p.inner.scale(a) as f64 * q / (1 << p.inner.ring(a)) as f64);
    for name in h.free[0].clone() {
        let (x, y) = ([h.x(&name, 0), h.x(&name, 1)], h.y(&name, &h.kept(&name).y.clone()));
        let (product, off) = (frazil::view::times(h.w.record.group(), &y), |v: f64| v - q * (v / q).round());
        let low = |i: usize| h.kept(&name).w[i] as f64 * q / 16384.0 - product[i] as f64;
        sums[0] += (0..1280).map(|i| off(y[i] as f64 - step[0] * x[0][i] as f64).powi(2)).sum::<f64>();
        sums[1] += (0..1536).map(|i| off(low(i) - step[1] * x[1][i] as f64).powi(2)).sum::<f64>();
        let (x, u) = (x.concat(), h.u(&name));
        let term = |i: usize, k: usize| {
            let sign = if k % 256 + i < 256 { 1 } else { -1 } * if k < 1280 { 1 } else { 2 };
            x[k / 256 * 256 + (k + i) % 256] * h.w.secret[k] as i64 * sign
        };
        for i in (0..256).step_by(5) {
            let gap = u[i] as f64 / P as f64 - (0..2816).map(|k| term(i, k)).sum::<i64>() as f64 / 131072.0;
            assert!((gap - gap.round()).abs() < 1e-12);
        }
    }
    let cuts = (p.makers[1] as f64 / 4f64.powi(p.digits as i32) + 4f64.powi(-14)) * q * q / 12.0;
    for (a, hidden, smooth, rest) in [(0, 2.6, 32.0 * 1183.0 * 1183.0, 0.0), (1, 1.7, 1200.0 * 1200.0, cuts)]
    {
        let want =
            (hidden * step[a] * step[a] + smooth) * p.makers[a] as f64 / (p.makers[a] - p.h) as f64 + rest;
        let got = sums[a] / (24 * PLACES[a]) as f64;
        assert!((got / want - 1.0).abs() < 0.035, "{a}: {got} {want}");
    }
    // The verdict bits form one arc, which starts four cells before the cell of the mask or of the next one.
    let mask_of = |h: &Hand, kit: &Name| {
        h.clear(kit.index % p.slots(), &|a| h.of(kit).made[a].wires[kit.index].clone()).p[0]
    };
    for kit in h.free[1].clone() {
        let mask = mask_of(&h, &kit);
        let (bits, cell) = (h.bits(&kit), (mask as u128 * 128 / P as u128) as usize);
        let starts: Vec<_> = (0..128).filter(|&j| bits[j] < bits[(j + 1) % 128]).collect();
        assert!(bits.iter().all(|&b| b < 2) && bits[cell] == 1 && starts.len() < 2);
        assert!(starts.iter().all(|j| (cell + 128 - j) % 128 / 2 == 2));
    }
    // Mask opens the number plus the mask, and the tokens that open are those of the bit at its cell.
    for _ in 0..8 {
        let run = h.fresh(1);
        let (kit, d) = (run.positions[0][1], h.mask(&run, 0).unwrap());
        assert_eq!(d, large::add(h.number(&run, 0), mask_of(&h, &kit)));
        let e = h.open(&run, 0, d).unwrap();
        let b = h.answer(&run, 0, &e).unwrap().1.unwrap();
        assert_eq!(b as u8, h.bits(&kit)[p.inner.first_cell(d)]);
    }
}
