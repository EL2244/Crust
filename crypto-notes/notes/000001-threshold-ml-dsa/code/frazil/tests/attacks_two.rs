//! Moves of the coordinator and one cheater among four holders in two rounds, one also in three. All but the
//! last fail under all rules, and work with one rule left out. The last runs under all rules only.
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use frazil::garble::{self, Walk};
use frazil::items::LABEL;
use frazil::profile::Form::{self, Three, Two};
use frazil::rule;
use frazil::sources::{self, Want};
use frazil::view::{self, Name};
use hand::{FIRST, Hand, Run, solve, weight};
use mldsa::{Q, ring};
use seed_engine::k::K;
use seed_engine::program::members;
use seed_engine::{Set, fq};

/// The signers with the holder that was absent at first.
const LATER: Set = 0b1011;

fn twins(rule: u64, what: usize, play: impl Fn(u64) -> usize) {
    assert_eq!((play(0), play(rule)), (0, what));
}

#[test]
fn bodies_of_an_absent_holder_stay_shut() {
    twins(rule::COIN_KEY, 1280, |rules| {
        let (mut h, mut rows) = (Hand::among_four(Two, rules, 1), Vec::new());
        for _ in 0..2 {
            let (run, coin) = (h.until(&[true], 1), h.coin());
            let old = h.points(&run, 0, &run.opened[0], &run.keys[0]).unwrap();
            assert!(h.start_at(LATER, 0b10, b"second", coin, &run.positions).is_none());
            let mut late = h.start_at(LATER, 0b1000, b"second", coin, &run.positions).unwrap();
            assert!(h.step(&mut late, 1, None));
            let Some(new) = h.points(&late, 0, &h.unwrap(&late, 0), &run.keys[0]) else { return 0 };
            let (c, d) = (h.pick(&late, 0).unwrap().pick.c, h.pick(&run, 0).unwrap().pick.c);
            let gap: [u32; 256] = core::array::from_fn(|i| ring::from_signed((c[i] - d[i]) as i32));
            let (own, mut part) = (h.parties[0].secrets().0.points().0, vec![vec![0; 261]; 128]);
            for (t, l) in (0..640).map(|t| (t % 128, t / 128)) {
                let at =
                    (0..3).fold(0, |s, j| ring::add(s, ring::mul(weight(FIRST, j, 4), old[j][128 * l + t])));
                part[t][256 + l] = ring::sub(new[0][128 * l + t], at);
            }
            for lane in 0..2 {
                // The points of a lane have degree 1, the key at -(lane + 1) and the cheater's point at 1.
                let (by, over) = (view::lane_weight(&h.p, lane, 3), fq::inverse(lane as u32 + 2));
                let (key, known) =
                    (ring::mul(by, ring::mul(Q - 3, over)), ring::mul(by, ring::mul(5 + lane as u32, over)));
                for (t, k) in (0..128 * 256).map(|i| (i / 256, i % 256)) {
                    let i = 2 * t + lane;
                    let turned = if i >= k { gap[i - k] } else { ring::sub(0, gap[256 + i - k]) };
                    part[t][k] = ring::add(part[t][k], ring::mul(key, turned));
                    for l in 0..5 {
                        let term = ring::mul(known, ring::mul(turned, own[lane][256 * l + k]));
                        part[t][256 + l] = ring::sub(part[t][256 + l], term);
                    }
                }
            }
            rows.extend(part);
        }
        let found = solve(rows);
        (0..1280).filter(|i| ring::centre(found[i % 256][256 + i / 256]) == h.s[*i]).count()
    });
}

/// Whether the keys that position i gave for two honest signers are theirs.
fn shown(h: &Hand, run: &Run, i: usize) -> bool {
    let own = |j: usize| match h.parties[j].attempt(&run.positions[i].0).unwrap() {
        (_, _, _, Some(_), keys) => keys.map(|k| k.to_vec()),
        _ => seeds(h, j, &run.positions[i].1, j).1,
    };
    run.who[1..].iter().all(|&j| own(j).contains(&run.keys[i][j]))
}

/// The points of sigma and delta of an owner at holder j, and both seeds if j is the owner.
fn seeds(h: &Hand, j: usize, kit: &Name, owner: usize) -> ([K; 2], [Vec<u8>; 2]) {
    let x = &h.parties[j];
    let rid = x.attempt(kit).map(|a| a.0).or(x.kit(kit).map(|k| k.0)).unwrap();
    let want = |i: usize| Want {
        block: sources::seed(kit.index, owner) + 2 * i,
        slot: kit.index % 2,
        owner: 1 << owner,
    };
    let (got, mut out) =
        (sources::expand(x.secrets().1, &rid, &[want(0), want(1)], &[]), [Vec::new(), Vec::new()]);
    got.own_k[0].encode(&mut out[0]);
    got.own_k[0].plus(&got.own_k[1]).encode(&mut out[1]);
    ([got.k[0], got.k[1]], out)
}

#[test]
fn a_false_coin_opens_nothing() {
    for form in [Two, Three] {
        twins(rule::COIN_KEY, 1, |rules| {
            let mut h = Hand::among_four(form, rules, 2);
            for _ in 0..12 {
                let positions = h.prepare(1);
                let mut run = h.start(FIRST, b"first", &positions).unwrap();
                let truth = run.kappa.clone();
                while run.kappa == truth || h.pick(&run, 0).is_none_or(|x| x.pick.ctilde[0] >= 16) {
                    run.kappa = seed_engine::hash::digest("frazil/test", &[&run.kappa]).to_vec();
                }
                h.finish(&mut run, 1).unwrap();
                assert_eq!(shown(&h, &run, 0), rules != 0);
                if let Some(sig) = h.signature(&run, 0) {
                    harness::stock::assert_verifies(h.group.pk(), b"", b"first", &sig);
                    return (sig[0] < 16) as usize;
                }
            }
            0
        });
    }
}

/// For each garbler and prime, (a - b) / by.
fn slopes(walk: &Walk, a: &[Vec<u64>], b: &[Vec<u64>], by: u64) -> Option<Vec<Vec<u64>>> {
    let one = |i: usize| {
        let p = walk.primes[i % 5].0;
        (!by.is_multiple_of(p.m))
            .then(|| a[i].iter().zip(&b[i]).map(|(x, y)| p.mul(p.sub(*x, *y), p.inverse(by))).collect())
    };
    (0..a.len()).map(one).collect()
}

/// The vectors K, from the labels of v and the vectors Delta.
fn zeros(walk: &Walk, v: u64, labels: &[Vec<u64>], delta: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let one = |i: usize| {
        let p = walk.primes[i % 5].0;
        labels[i].iter().zip(&delta[i]).map(|(x, d)| p.sub(*x, p.mul(v % p.m, *d))).collect()
    };
    (0..labels.len()).map(one).collect()
}

#[test]
fn an_attempt_stands_once_in_a_list() {
    twins(rule::DISTINCT, 1280, |rules| {
        let mut h = Hand::among_four(Two, rules, 3);
        let walk = Walk::new(&h.p);
        loop {
            let a = h.prepare(1)[0];
            let Some((run, out)) = h.play(FIRST, b"first", &[a, a], 2) else { return 0 };
            if let (Some(false), Some((v, x)), Some((w, y))) = (out[0], h.labels(&run, 0), h.labels(&run, 1))
                && let Some(delta) = slopes(&walk, &x, &y, walk.whole.sub(v, w))
            {
                let (z, keys) = h.first(&run, 0, h.both(&a.0, &zeros(&walk, v, &x, &delta), &delta)).unwrap();
                return h.key_from((&run, 0, Some(&z)), (&run, 1, h.response(&run, 1, &keys).as_ref()));
            }
        }
    });
}

#[test]
fn a_reclaim_needs_the_key() {
    twins(rule::SHOWING, 1280, |rules| {
        let mut h = Hand::among_four(Two, rules, 4);
        let run = h.until(&[false, true], 2);
        (0..3).for_each(|j| assert_eq!(h.show(&run, 0, j, &[0; 64]), j == 0 || rules != 0));
        h.again(&run, 1)
    });
}

#[test]
fn a_list_is_reclaimed_once() {
    twins(rule::FORGET, 1280, |rules| {
        let mut h = Hand::among_four(Two, rules, 5);
        loop {
            let run = h.until(&[true], 2);
            assert!(h.reclaim(&run, 0));
            let (second, out) = h.play(FIRST, b"other", &run.positions[1..], 1).unwrap();
            if out == [Some(true)] {
                h.reclaim(&run, 0);
                return h.again(&second, 0);
            }
        }
    });
}

#[test]
fn bodies_behind_a_pass_stay_shut() {
    twins(rule::REJECT_KEY, 1280, |rules| {
        let mut h = Hand::among_four(Two, rules, 6);
        for _ in 0..12 {
            let mut run = h.until(&[true], 2);
            if h.open(&mut run) == Some(true) {
                assert!(h.reclaim(&run, 0));
                return h.again(&run, 1);
            }
            h.close(&run);
        }
        0
    });
}

/// Equal pads leave bare points of differences, and the top coefficient of the labels gives each Delta.
fn from_points(h: &Hand, a: (&Run, usize), b: (&Run, usize)) -> Option<bool> {
    let (walk, name) = (Walk::new(&h.p), a.0.positions[a.1].0);
    let one = |(run, i): (&Run, usize), j: usize| {
        garble::sums(&h.p, &walk, &[run.opened[i][j][..garble::term_bytes(&h.p)].to_vec()])
    };
    let (mut v, mut labels) = (Vec::new(), Vec::new());
    for j in 0..3 {
        let ((x, first), (y, second), by) = (one(a, j)?, one(b, j)?, walk.whole.lagrange(FIRST, j));
        v.push(walk.whole.mul(walk.whole.sub(x, y), walk.whole.inverse(by)));
        labels.push(slopes(&walk, &first, &second, by)?);
    }
    let twice = walk.whole.mul(2, walk.whole.sub(v[1], v[0]));
    let (high, low) =
        (slopes(&walk, &labels[2], &labels[1], twice)?, slopes(&walk, &labels[1], &labels[0], twice)?);
    let (steps, garblers) =
        (h.parties[0].attempt(&name)?.1, members(h.attempt(&name).left.as_ref()?.garblers));
    let own = |i: usize| {
        let (p, n, _) = walk.primes[i % 5];
        steps[LABEL * garblers[i / 5]..][..n].iter().map(|x| *x as u64 % p.m).collect()
    };
    let own: Vec<Vec<u64>> = (0..10).map(own).collect();
    let (delta, (v, x)) = (slopes(&walk, &own, &slopes(&walk, &high, &low, 1)?, 1)?, h.labels(a.0, a.1)?);
    let found = h.first(a.0, a.1, h.both(&name, &zeros(&walk, v, &x, &delta), &delta));
    Some(h.is_response(a.0, a.1, found.map(|x| x.0).as_ref()))
}

#[test]
fn pads_differ_between_lists_and_positions() {
    for (rule, across) in [(rule::DIGEST, true), (rule::POSITION, false)] {
        twins(rule, 1, |rules| {
            let (mut h, mut tried) = (Hand::among_four(Two, rules, 7), 0);
            while tried < 3 {
                let all = h.prepare(3);
                let (first, upto) = if across { (vec![all[0]], 1) } else { (vec![all[0], all[2]], 2) };
                let (run, out) = h.play(FIRST, b"first", &first, upto).unwrap();
                let other = across.then(|| h.play(FIRST, b"first", &all[2..], 1).unwrap().0);
                let second = other.as_ref().map_or((&run, 1), |x| (x, 0));
                match (out[0], from_points(&h, (&run, 0), second)) {
                    (Some(false), Some(true)) => return 1,
                    (Some(false), Some(false)) => tried += 1,
                    _ => {}
                }
            }
            0
        });
    }
}

#[test]
fn the_challenge_is_unknown_before_the_list() {
    twins(rule::HIDDEN_COIN, 1, |rules| {
        let mut h = Hand::among_four(Two, rules, 8);
        let (positions, coin) = (h.prepare(1), h.coin());
        let told = |i: u16| {
            let mut run = h.plan(FIRST, FIRST, &i.to_le_bytes(), coin, &positions);
            (run.kappa[0], run.kappa[32]) = (coin.index as u8, 1);
            h.pick(&run, 0).map(|x| (i, x.pick.ctilde)).filter(|x| x.1[0] < 16)
        };
        let (i, hash) = (0..).find_map(told).unwrap();
        let run = h.start_at(FIRST, FIRST, &i.to_le_bytes(), coin, &positions).unwrap();
        (h.pick(&run, 0).unwrap().pick.ctilde == hash) as usize
    });
}

#[test]
fn rows_stay_covered() {
    twins(rule::COVERS, 1, |rules| {
        let mut h = Hand::among_four(Two, rules, 9);
        let run = h.until(&[false], 1);
        let name = run.positions[0].0;
        let left = h.attempt(&name).left.as_ref().unwrap();
        let keys = |row: &[u8]| {
            garble::keys_of(&h.p, &h.name(&name), left, row, 1).iter().map(|k| k.to_vec()).collect()
        };
        h.is_response(
            &run,
            0,
            h.first(&run, 0, left.rows.chunks(64).map(keys).collect()).map(|x| x.0).as_ref(),
        ) as usize
    });
}

/// An attempt that the cheater garbles, with its rank among the garblers.
fn garbled(h: &mut Hand) -> (Name, usize) {
    let all = h.prepare(2);
    let set = |x: &Name| h.attempt(x).left.as_ref().unwrap().garblers;
    (all.iter().map(|x| x.0).find(|x| set(x) & 1 == 1).unwrap(), 0)
}

#[test]
fn a_garbler_reads_no_verdict_bit_from_its_column() {
    twins(rule::OTHER_COVERS, 32, |rules| {
        let mut h = Hand::among_four(Two, rules, 10);
        let ((name, rank), walk) = (garbled(&mut h), Walk::new(&h.p));
        let (left, own, m) = (h.attempt(&name).left.as_ref().unwrap(), seeds(&h, 0, &name, 0).1, walk.whole);
        // The cheater knows its K and Delta, which the test takes from two points.
        let [a, b] = [0, 1].map(|j| h.parties[j].attempt(&name).unwrap());
        let value = |x: &[u32], y: &[u32], i: usize| m.sub(m.mul(2, x[i] as u64), y[i] as u64);
        let read = |arc: usize| {
            let v = (0..m.m).step_by(100_003).find(|v| walk.arcs[walk.end(*v)] == arc).unwrap();
            let label = |i| m.add(value(&a.2.labels, &b.2.labels, LABEL * rank + i), v * value(a.1, b.1, i));
            let labels: Vec<Vec<u64>> =
                walk.primes.iter().map(|(p, n, _)| (0..*n).map(|i| label(i) % p.m).collect()).collect();
            let key = garble::walk_to(&walk, &h.name(&name), 0, &left.garbled[rank], v, &labels).unwrap();
            let row = garble::uncover(&h.name(&name), left, arc, &[key; 2], rule::OTHER_COVERS);
            row[32 * rank..][..32] == own[h.bits(&name)[arc] as usize]
        };
        (0..32).filter(|arc| read(*arc)).count()
    });
}

#[test]
fn a_garbler_reads_no_difference_of_verdict_bits() {
    twins(rule::ROW_NUMBER, 31, |rules| {
        let mut h = Hand::among_four(Two, rules, 11);
        let ((name, rank), e) = (garbled(&mut h), h.p.small());
        let (held, slot) = (h.attempt(&name), h.p.slot(name.index % 2));
        let l = (1..4).find(|&l| held.parts[l].len() == 2048).unwrap();
        let panel = held.left.as_ref().unwrap().garblers | 1 << l;
        let by = |set, j| K::embed(e, e.lagrange_at(set, j, slot));
        let over = by(panel, l).times(&seeds(&h, l, &name, 0).0[1]).inverse();
        let (own, bits) = (&h.parties[0].attempt(&name).unwrap().3.unwrap().bits, h.bits(&name));
        let read = |i: usize| {
            let term = |i: usize| K::decode(&held.parts[l][64 * i + 32 * rank..]);
            let theirs = by(1 | 1 << l, l).times(&over).times(&term(i).plus(&term(0)));
            theirs.plus(&by(1 | 1 << l, 0).times(&K::embed(e, own[i] ^ own[0])))
                == K::node((bits[i] ^ bits[0]) as usize)
        };
        (1..32).filter(|i| read(*i)).count()
    });
}

#[test]
fn a_stale_showing_frees_an_attempt_that_is_answered_once() {
    let mut h = Hand::among_four(Form::Two, 0, 12);
    let (run, next, coin) = (h.until(&[true], 1), h.prepare(1)[0], h.coin());
    let mut old = h.start_at(LATER, 0b1000, b"second", coin, &[run.positions[0], next]).unwrap();
    assert!(h.step(&mut old, 2, None) && h.show(&old, 0, 3, &run.keys[0][3]));
    let (new, out) = h.play(LATER, b"third", &[next], 1).unwrap();
    assert!(out[0].is_some() && shown(&h, &new, 0));
    assert!(h.open(&mut old).is_none() && h.open(&mut old).is_none());
    assert!(h.start(LATER, b"fourth", &[next]).is_none());
}
