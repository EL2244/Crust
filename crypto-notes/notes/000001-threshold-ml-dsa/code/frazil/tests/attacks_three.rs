//! Moves of the coordinator and one cheater in three rounds, some also in two. Each fails under all rules, and works
//! with one rule left out.
//! No bit of rule leaves out the pad of Mask, so its test takes this pad off the terms itself.
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use frazil::profile::Form::{Three, Two};
use frazil::profile::Profile;
use frazil::sources::{self, Want};
use frazil::view::{self, Name};
use frazil::{Approval, commit, lab, rule};
use hand::{FIRST, Hand, Run, solve, xor};
use mldsa::{Q, ring};
use seed_engine::k::K;
use seed_engine::large::{self, P};
use seed_engine::{hash, program::members};

fn twins(rule: u64, what: usize, play: impl Fn(u64) -> usize) {
    assert_eq!((play(0), play(rule)), (0, what));
}

#[test]
fn an_attempt_is_answered_once() {
    for form in [Three, Two] {
        twins(rule::FREE, 1280, |rules| {
            let mut h = Hand::among_four(form, rules, 1);
            let mut tries = (0..12).map(|_| h.until(&[true], 1)).collect::<Vec<_>>().into_iter();
            tries.find_map(|run| Some(h.again(&run, 0)).filter(|x| *x > 0)).unwrap_or(0)
        });
    }
}

#[test]
fn two_signer_sets_share_an_honest_holder() {
    let four = Profile::row(Three, 3, 4, 1).unwrap();
    assert!(Hand::new(Profile { n: 5, ..four }, 0, 2).is_none());
    twins(rule::SIZES, 1280, |rules| {
        let (n, other) = if rules == 0 { (4, 0b1011) } else { (5, 0b11001) };
        let mut h = Hand::new(Profile { n, ..four }, rules, 2).unwrap();
        loop {
            let (run, kit) = (h.until(&[true], 1), h.prepare(1)[0].1);
            let Some((second, out)) = h.play(other, b"second", &[(run.positions[0].0, kit)], 1) else {
                return 0;
            };
            if out == [Some(true)] {
                return h.key_from((&run, 0, run.z[0].as_ref()), (&second, 0, second.z[0].as_ref()));
            }
        }
    });
}

#[test]
fn a_cheater_lacks_a_piece_of_each_known_value() {
    twins(rule::ALL_SETS, 1280, |rules| {
        let mut h = Hand::among_four(Three, rules, 3);
        for _ in 0..12 {
            let run = h.until(&[false, true], 2);
            let (kit, keys) = (run.positions[0].1, h.parties[0].secrets().1);
            let rid = h.parties[0].kit(&kit).unwrap().0;
            let accept = |l: usize| {
                let want =
                    |i: usize| Want { block: sources::seed(kit.index, l) + 2 * i, slot: 0, owner: 1 << l };
                let (got, mut key) =
                    (sources::expand_without(keys, &rid, &[want(0), want(1)], rules), Vec::new());
                got.own_k[0].plus(&got.own_k[1]).encode(&mut key);
                key
            };
            let all = [0, 1, 2].map(accept);
            (0..3).for_each(|j| assert_eq!(h.show(&run, 0, j, &all[j]), j == 0 || rules != 0));
            if h.again(&run, 1) == 1280 {
                return 1280;
            }
        }
        0
    });
}

#[test]
fn a_false_number_opens_nothing() {
    let opened = |rules| {
        let (mut h, mut refused, mut opened) = (Hand::among_four(Three, rules, 4), 0, 0);
        while refused < 12 {
            let positions = h.prepare(1);
            let mut run = h.start(FIRST, b"first", &positions).unwrap();
            assert!(h.step(&mut run, 1, None));
            if h.bits(&positions[0].1)[h.p.first_cell(run.masked[0])] == 0 {
                let back = (P as f64 * 0.8 * h.p.level as f64 / 2f64.powi(40)) as u64;
                let told = large::sub(run.masked[0], back);
                assert!(h.step(&mut run, 0, Some(&[told])));
                h.open(&mut run);
                (refused, opened) =
                    (refused + 1, opened + h.is_response(&run, 0, run.z[0].as_ref()) as usize);
            }
            h.close(&run);
        }
        opened
    };
    assert!(opened(0) == 0 && opened(rule::KEEPER_KEY) >= 4);
}

/// The errors in two numbers of one Release add up to zero. Each kit has a blind of its own, so the key stays shut.
#[test]
fn two_false_numbers_that_cancel_open_nothing() {
    let opened = |rules| {
        let (mut h, mut refused, mut opened) = (Hand::among_four(Three, rules, 14), 0, 0);
        while refused < 12 {
            let positions = h.prepare(2);
            let mut run = h.start(FIRST, b"first", &positions).unwrap();
            assert!(h.step(&mut run, 2, None));
            if h.bits(&positions[0].1)[h.p.first_cell(run.masked[0])] == 0 {
                let back = (P as f64 * 0.8 * h.p.level as f64 / 2f64.powi(40)) as u64;
                let told = [large::sub(run.masked[0], back), large::add(run.masked[1], back)];
                assert!(h.step(&mut run, 0, Some(&told)));
                h.open(&mut run);
                (refused, opened) =
                    (refused + 1, opened + h.is_response(&run, 0, run.z[0].as_ref()) as usize);
            }
            h.close(&run);
        }
        opened
    };
    assert!(opened(0) == 0 && opened(rule::KEEPER_KEY) >= 4);
}

#[test]
fn a_kit_serves_one_position() {
    twins(rule::KIT_MARK, 1, |rules| {
        let mut h = Hand::among_four(Three, rules, 5);
        loop {
            let all = h.prepare(5);
            let positions: Vec<_> = all.iter().map(|x| (x.0, all[0].1)).collect();
            let Some((run, out)) = h.play(FIRST, b"first", &positions, 5) else { return 0 };
            if let (Some(false), Some(pass)) = (out[0], out.iter().position(|x| *x == Some(true))) {
                let gap = large::sub(run.masked[0], run.masked[1]) as f64 / P as f64 - h.ratio(&run, 0)
                    + h.ratio(&run, 1);
                let shows = (gap - gap.round()).abs() < 1e-9;
                return (shows && h.is_response(&run, 0, h.response(&run, 0, &run.keys[pass]).as_ref()))
                    as usize;
            }
            h.close(&run);
        }
    });
}

#[test]
fn the_coin_opens_on_one_message_only() {
    twins(rule::DIGEST, 1, |rules| {
        let mut h = Hand::among_four(Three, rules, 6);
        let (positions, coin, mut sum, mut truth) = (h.prepare(1), h.coin(), vec![0; 64], vec![0; 64]);
        let (list, rid, e) =
            (h.list(FIRST, &coin, &positions), h.parties[0].kit(&positions[0].1).unwrap().0, h.p.small());
        for (j, message) in [b"one", b"one", b"two"].into_iter().enumerate() {
            let want = |i: usize| Want { block: sources::coin(coin.index) + 2 * i, slot: 0, owner: 0 };
            let (got, mut term) =
                (sources::expand(h.parties[j].secrets().1, &rid, &[want(0), want(1)], &[]), Vec::new());
            got.k.iter().for_each(|x| x.times(&K::embed(e, e.lagrange(FIRST, j))).encode(&mut term));
            xor(&mut truth, &term);
            xor(&mut sum, &h.parties[j].sign(Approval::new(&h.group, FIRST, b"", message), &list).unwrap());
        }
        (sum == truth) as usize
    });
}

#[test]
fn commit_is_sent_once() {
    twins(rule::COMMIT_ONCE, 1, |rules| {
        let mut h = Hand::among_four(Three, rules, 7);
        let run = h.until(&[true], 1);
        let (name, mut more, mut count) = (run.positions[0].0, vec![0i64; 1280], 1.0);
        for i in 0..99 {
            let all: Result<Vec<_>, _> =
                h.parties.iter_mut().map(|x| x.commit_again(&name.batch, &[i; 48])).collect();
            let Ok(all) = all else { break };
            let e = commit::add(&h.group, 0, &all).unwrap().0;
            let first = &h.attempt(&name).e;
            (0..1280).for_each(|k| more[k] += ring::centre(ring::sub(e[k], first[k])) as i64);
            count += 1.0;
        }
        let (step, z) = (h.step_size(), run.z[0].as_ref().unwrap());
        let phase =
            |k: usize| core::f64::consts::TAU * (ring::centre(z[k]) as f64 + more[k] as f64 / count) / step;
        ((0..1280).map(|k| phase(k).cos()).sum::<f64>() / 1280.0 > 0.15) as usize
    });
}

#[test]
fn the_masked_number_holds_the_term_in_gamma() {
    for form in [Three, Two] {
        twins(rule::GAMMA, 8, |rules| {
            let mut h = Hand::among_four(form, rules, 8);
            let off = |_: &usize| {
                let run = h.until(&[], 1);
                let mask = h.kits.iter().find(|k| k.0 == run.positions[0].1).unwrap().1 as f64;
                let mut run = run;
                h.open(&mut run);
                let shown = if form == Three { run.masked[0] } else { h.labels(&run, 0).unwrap().0 };
                let gap = (shown as f64 - mask) / h.p.modulus() as f64 - h.ratio(&run, 0);
                (gap - gap.round()).abs() > 1e-4
            };
            (0..8).filter(off).count()
        });
    }
}

/// Signer j masks all 16 positions on the coin of the run. For each position: the weights of its challenge on Gamma, and
/// the value at 0 of the line through the cheater's point and the term of j, with no pad taken off, with the pad that
/// the cheater shares taken off, and with all pads taken off.
fn masks_of(h: &mut Hand, run: &Run, j: usize) -> Vec<(Vec<i64>, [u64; 3])> {
    let message = h.entry(view::STEP, run, &[&[16], &run.kappa[..]].concat());
    let terms = large::take(&h.parties[j].sign(None, &message).unwrap(), 16).unwrap();
    let (picks, mut named) = ((0..16).map(|i| h.pick(run, i).unwrap().pick).collect::<Vec<_>>(), Vec::new());
    picks.iter().for_each(|x| view::challenge(x, &mut named));
    let (d, cheater) = (view::step(&run.first, 16, &named, &run.kappa), &h.parties[0]);
    let dot = |weights: &[i64], points: &[u64]| {
        let one = |(w, x): (&i64, &u64)| large::mul(w.rem_euclid(P as i64) as u64, *x);
        weights.iter().zip(points).map(one).fold(0, large::add)
    };
    let one = |i: usize| {
        let weights: Vec<i64> = (0..128).map(|k| picks[i].cc[k] << (k > 0) as usize).collect();
        let (u, mask) = (
            &cheater.attempt(&run.positions[i].0).unwrap().2.u,
            cheater.kit(&run.positions[i].1).unwrap().1.mask,
        );
        let own = large::add(dot(&picks[i].c, u), dot(&weights, cheater.secrets().0.points().2));
        let own = large::mul(j as u64 + 1, large::add(own, mask));
        let off = |term: u64, l: usize| {
            let tail = [4, i as u8, l.min(j) as u8, l.max(j) as u8];
            let pad = large::draw(&mut hash::prf(
                &h.parties[l].secrets().2[j],
                "frazil/pad",
                &[&h.group.kid, &d, &tail],
            ));
            if j < l { large::sub(term, pad) } else { large::add(term, pad) }
        };
        let value = |others| {
            let term = members(others & !(1 << j)).into_iter().fold(terms[i], off);
            let point = large::mul(term, large::inverse(large::lagrange(FIRST, j)));
            large::mul(large::sub(own, point), large::inverse(j as u64))
        };
        (weights, [0, 1, FIRST].map(value))
    };
    (0..16).map(one).collect()
}

/// Two honest signers hear different coins. Without their pad the mask of the kit cancels, and each position shows
/// P a / 2^n + g_0 b up to roundings, where b is the difference of two sums on Gamma. Gamma_0 has one weight in both.
#[test]
fn masks_on_two_coins_show_no_gamma() {
    let (mut h, mut rows) = (Hand::among_four(Three, 0, 11), Vec::new());
    let (n, g) = (h.p.ring(0), h.p.factor() as i128);
    let sum = |y: u64| {
        let split = |a: i128| {
            let rest = y as i128 - ((a * P as i128) >> n);
            let b = (rest + g / 2).div_euclid(g);
            ((rest - b * g).abs(), b)
        };
        let near = ((y as i128) << n) / P as i128;
        (near - 100..near + 100).map(split).min().unwrap().1 as i64
    };
    for _ in 0..8 {
        let positions = h.prepare(16);
        let mut run = h.start(FIRST, b"first", &positions).unwrap();
        let first = masks_of(&mut h, &run, 1);
        run.kappa[0] ^= 1;
        for (x, y) in first.iter().zip(masks_of(&mut h, &run, 2)) {
            let row =
                (1..128).map(|k| x.0[k] - y.0[k]).chain((0..3).map(|k| sum(large::sub(x.1[k], y.1[k]))));
            rows.push(row.map(|v| v.rem_euclid(Q as i64) as u32).collect());
        }
        h.close(&run);
    }
    rows.truncate(127);
    let (found, gamma) = (solve(rows), lab::gamma(&h.s));
    let right =
        |k: usize| (0..127).filter(|&i| ring::centre(found[i][127 + k]) as i64 == gamma[i + 1]).count();
    assert_eq!([0, 1, 2].map(right), [0, 0, 127]);
}

/// The reject or accept seed that holder j has in a held kit.
fn own_key(h: &Hand, j: usize, kit: &Name, accept: bool) -> Vec<u8> {
    let (rid, held) = h.parties[j].kit(kit).unwrap();
    let want =
        |half: usize| Want { block: sources::seed(kit.index, j) + 2 * half, slot: held.slot, owner: 1 << j };
    let (x, mut out) =
        (sources::expand(h.parties[j].secrets().1, &rid, &[want(0), want(1)], &[]), Vec::new());
    (if accept { x.own_k[0].plus(&x.own_k[1]) } else { x.own_k[0] }).encode(&mut out);
    out
}

/// Without the mark a second list on the kit shows the difference of two log-ratios. Under all rules the attempt is
/// free again, and its new body stays shut under the keys that the first list showed.
#[test]
fn a_reclaim_frees_no_masked_kit() {
    twins(rule::KIT_MARK, 1, |rules| {
        let mut h = Hand::among_four(Three, rules, 2);
        loop {
            let all = h.prepare(3);
            let mut run = h.start(FIRST, b"one", &all[..2]).unwrap();
            assert!(h.step(&mut run, 1, None) && h.step(&mut run, 1, None));
            if h.open(&mut run) == Some(true) {
                assert!(h.reclaim(&run, 0));
                let Some(mut second) = h.start(FIRST, b"two", &[(all[2].0, all[1].1)]) else { return 0 };
                assert!(h.step(&mut second, 1, None));
                let gap = large::sub(run.masked[1], second.masked[0]) as f64 / P as f64 - h.ratio(&run, 1)
                    + h.ratio(&second, 0);
                return ((gap - gap.round()).abs() < 1e-9) as usize;
            }
            h.close(&run);
        }
    });
    let mut h = Hand::among_four(Three, 0, 2);
    loop {
        let all = h.prepare(3);
        let mut run = h.start(FIRST, b"one", &all).unwrap();
        assert!(h.step(&mut run, 1, None) && h.step(&mut run, 1, None));
        if h.open(&mut run) == Some(true) {
            assert!(h.reclaim(&run, 0) && h.start(FIRST, b"two", &all[1..2]).is_none());
            let (second, out) = h.play(FIRST, b"two", &[(all[1].0, all[2].1)], 1).unwrap();
            let own = |j: usize| own_key(&h, j, &all[2].1, out[0] == Some(true));
            assert!((0..3).all(|j| second.keys[0][j] == own(j)));
            return assert!(h.response(&second, 0, &run.keys[0]).is_none());
        }
        h.close(&run);
    }
}

/// The old body behind a pass stays shut. In two rounds a second list shows the accept keys of all holders.
#[test]
fn a_freed_attempt_has_shown_nothing() {
    twins(rule::REJECT_KEY, 3, |rules| {
        let mut h = Hand::among_four(Three, rules, 9);
        let mut run = h.until(&[true], 2);
        let both = |j: usize| [false, true].map(|accept| own_key(&h, j, &run.positions[1].1, accept));
        let own: Vec<_> = (0..3).map(both).collect();
        h.open(&mut run);
        (0..3).filter(|&j| own[j].contains(&run.keys[1][j])).count()
    });
    twins(rule::REJECT_KEY, 1, |rules| {
        let mut h = Hand::among_four(Two, rules, 14);
        loop {
            let mut run = h.until(&[true], 2);
            assert!(h.reclaim(&run, 0));
            let (second, out) = h.play(0b1110, b"two", &[run.positions[1]], 1).unwrap();
            if h.open(&mut run) != Some(true) && out[0] == Some(true) {
                return h.is_response(&run, 1, h.response(&run, 1, &second.keys[0]).as_ref()) as usize;
            }
            h.close(&second);
            h.close(&run);
        }
    });
}
