//! Each kind of place gives true values on wires that fit their degree and domain.
mod common;

use common::{honest, planes, share, slots, values};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::base::{Base, Bit, Data, Held, Q, Ring, Small, Wide, mask};
use large_engine::keys;
use large_engine::points::{self, Terms};
use large_engine::program::{Form, Lifted, Program, Shape, Star, To, Wire, deals};

fn product(a: Wire, b: Wire, linear: Option<Wire>) -> Form {
    Form { products: vec![(a, b)], linear, star: None }
}

fn numbers(rows: usize, count: usize, top: u64, seed: u64) -> Vec<Vec<u64>> {
    let one = |i: usize| {
        (i as u64 + seed).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(29).wrapping_mul(seed | 1) % top
    };
    (0..rows).map(|v| (0..count).map(|i| one(v * count + i)).collect()).collect()
}

fn turned<B: Base>(x: &[u64], s: &[u64], p: usize, t: usize) -> u64 {
    let term = |k: usize| {
        let (l, i) = (k / p, k % p);
        let y = B::mul(x[l * p + (i + t) % p], s[k]);
        if i + t < p { y } else { B::neg(y) }
    };
    (0..x.len()).fold(0, |sum, k| B::add(sum, term(k))) & mask(B::RING.bits())
}

fn start(t: &Terms, groups: bool) -> Program {
    let mut p = Program::new(t);
    if groups {
        p.on_groups();
    }
    p
}

/// Gates, sums, parts, all targets of places by values, and sources of each shape.
fn in_ring<B: Held>(t: &Terms, groups: bool) {
    let (ring, mut p, low) = (B::RING, start(t, groups), mask(B::RING.bits()));
    let (v, top) = (t.values(ring), if ring == Ring::Q { mldsa::Q as u64 } else { low.max(2) });
    let (a, b) = (p.source(ring, Shape::Lanes, 68), p.given(ring, Shape::Equal, 68));
    let c = p.chosen(ring, Shape::Lanes, 68, 5);
    let sum = p.sum(&[(a, B::of(3)), (c, 1)], 1);
    let gate = p.keep(product(a, b, Some(sum)));
    let (left, right) = (p.part(gate, 60, 8), p.part(a, 1, 8));
    let mut targets = vec![To::Plain, To::Equal];
    targets.extend([To::Rows, To::Slots].into_iter().filter(|_| ring != Ring::Q));
    let kept: Vec<_> = targets.iter().map(|to| p.keep_values(product(left, right, None), *to)).collect();
    let same =
        [Shape::OnePlain, Shape::Equal].map(|shape| p.keep_values(product(b, b, None), To::Same(shape)));
    let mut shapes = vec![Shape::Whole, Shape::Equal, Shape::OneLanes, Shape::OneWhole, Shape::OnePlain];
    shapes.push(if ring == Ring::Q { Shape::Low(2) } else { Shape::OneTrace });
    let drawn: Vec<_> = shapes.iter().map(|shape| p.source(ring, *shape, 70)).collect();
    let (key, plan) = (numbers(1, 68, top, 5), p.finish().unwrap());
    let own = |j: usize| numbers(v, 68, top, 7 + j as u64);
    let inputs =
        share::<B>(t, &key, 1).into_iter().enumerate().map(|(j, x)| (vec![x], vec![planes::<B>(&own(j))]));
    let runs =
        honest(&mut Meter::new(t.n), &keys::deal_groups(t, &[1; 64]), &plan, inputs.collect(), Seeds::Run(1));
    let (a, c, gate) = (
        values::<B>(t, &runs, a, false),
        values::<B>(t, &runs, c, false),
        values::<B>(t, &runs, gate, false),
    );
    for (s, i) in (0..v * 68).map(|k| (k / 68, k % 68)) {
        let chosen = (0..t.n).filter(|j| deals(t, 5, i, *j)).fold(0, |sum, j| B::add(sum, own(j)[s][i]));
        let want = B::add(B::mul(a[s][i], B::add(key[0][i], B::of(3))), B::add(chosen, 1));
        assert_eq!((c[s][i], gate[s][i]), (chosen & low, want & low));
    }
    assert!(a[0] != a[1] && a[0] != a[v - 1]);
    for (to, w) in targets.iter().zip(kept) {
        let got = values::<B>(t, &runs, w, *to != To::Equal);
        for (s, i) in (0..v * 8).map(|k| (k / 8, k % 8)) {
            let (lane, at) = match to {
                To::Rows => (i % 4, (8 * s + i) / 4),
                To::Slots => (s % 4, s / 4 * 8 + i),
                _ => (got.len() - 1, 8 * s + i),
            };
            assert_eq!(got[lane][at], B::mul(gate[s][60 + i], a[s][1 + i]) & low);
        }
    }
    for (w, single) in same.into_iter().zip([true, false]) {
        let squares: Vec<_> = key[0].iter().map(|x| B::mul(*x, *x) & low).collect();
        assert!(values::<B>(t, &runs, w, single).iter().all(|x| *x == squares));
    }
    for (shape, w) in shapes.iter().zip(drawn) {
        let (x, each) = (slots::<B>(t, &runs, w, shape.single()), ring.planes());
        let zero = |k: usize| (0..70).all(|i| B::get(x.plane(k), i) & low == 0);
        let trace =
            |i| (0..each).fold(0, |s, c| B::add(s, B::mul(points::traces::<B>()[c], B::get(x.plane(c), i))));
        assert!(!zero(0));
        match shape {
            Shape::Whole | Shape::OneWhole => assert!((0..x.planes).all(|k| !zero(k))),
            Shape::Low(k) => assert!((0..x.planes).all(|s| zero(s) == (s >= *k))),
            Shape::OneTrace => assert!((0..70).all(|i| trace(i) & low == 0) && (0..8).all(|k| !zero(k))),
            Shape::OneLanes => assert_eq!(values::<B>(t, &runs, w, true).len(), ring.lanes()),
            _ => assert!(values::<B>(t, &runs, w, shape.single()).windows(2).all(|x| x[0] == x[1])),
        }
    }
}

#[test]
fn places_in_each_ring() {
    for t in [Terms::most(7, 2), Terms::most(13, 4), Terms::new(12, 1, 3), Terms::most(25, 8)] {
        for groups in [false, true] {
            in_ring::<Bit>(&t, groups);
            in_ring::<Small>(&t, groups);
            in_ring::<Wide>(&t, groups);
            in_ring::<Q>(&t, groups);
        }
    }
}

fn lifts<B: Held>(t: &Terms, groups: bool) {
    let (ring, mut p) = (B::RING, start(t, groups));
    let (a, b) = (p.source(Ring::Bit, Shape::Lanes, 9), p.source(Ring::Bit, Shape::Lanes, 9));
    let sizes = [1, 2, ring.bits() - 1, ring.bits()];
    let under = sizes.map(|m| p.lift(ring, m, Some(product(a, b, Some(a))), 9));
    let fresh = sizes.map(|m| p.lift(ring, m, None, 9));
    let weights = sizes.map(|m| 1 << (ring.bits() - m));
    let keep = |(k, x): (usize, &Lifted)| {
        let (left, right) = p.weighed(*x, weights[k % 4]);
        (x.bit, p.keep(product(left, right, None)))
    };
    let all: Vec<_> = under.iter().chain(&fresh).enumerate().map(keep).collect();
    let picked = p.pick(all[3].1, vec![(8, true), (0, false)]);
    let inputs = (0..t.n).map(|_| (Vec::new(), Vec::new())).collect();
    let runs = honest(
        &mut Meter::new(t.n),
        &keys::deal_groups(t, &[2; 64]),
        &p.finish().unwrap(),
        inputs,
        Seeds::Run(2),
    );
    let (a, b) = (values::<Bit>(t, &runs, a, false), values::<Bit>(t, &runs, b, false));
    for (k, (bit, kept)) in all.iter().enumerate() {
        let (bit, kept) = (values::<Bit>(t, &runs, *bit, false), values::<B>(t, &runs, *kept, false));
        for (v, i) in (0..9 * a.len()).map(|x| (x / 9, x % 9)) {
            assert_eq!(kept[v][i], weights[k % 4] * bit[v][i]);
            assert!(k >= 4 || bit[v][i] == a[v][i] & !b[v][i]);
        }
        assert!(bit.iter().flatten().any(|x| *x == 1) && bit.iter().flatten().any(|x| *x == 0));
    }
    let (x, y) = (values::<B>(t, &runs, all[3].1, false), values::<B>(t, &runs, picked, false));
    assert!((0..x.len()).all(|v| y[v] == [B::neg(x[v][8]) & mask(ring.bits()), x[v][0]]));
}

#[test]
fn lifts_give_their_bits() {
    for t in [Terms::most(7, 2), Terms::most(25, 8)] {
        for groups in [false, true] {
            lifts::<Small>(&t, groups);
            lifts::<Wide>(&t, groups);
        }
    }
}

fn stars<B: Held>(t: &Terms, period: usize, runs: usize, lasting: bool) {
    let (ring, mut p, set) = (B::RING, Program::new(t), period * runs);
    let x = p.source(ring, Shape::Lanes, 2 * set);
    let s = if lasting { p.given(ring, Shape::Equal, set) } else { p.source(ring, Shape::Lanes, 2 * set) };
    let to = if lasting { To::Rows } else { To::Plain };
    let u = p.keep_values(Form { star: Some(Star { x, s, period, runs }), ..Form::default() }, to);
    let key = share::<B>(t, &numbers(1, set, 9, 3), 2);
    let inputs =
        key.into_iter().map(|x| (if lasting { vec![x] } else { Vec::<Data>::new() }, Vec::new())).collect();
    let all =
        honest(&mut Meter::new(t.n), &keys::deal(t, &[3; 64]), &p.finish().unwrap(), inputs, Seeds::Run(3));
    let (x, s, u) =
        (values::<B>(t, &all, x, false), values::<B>(t, &all, s, false), values::<B>(t, &all, u, true));
    for (v, k) in (0..x.len() * 2 * period).step_by(7).map(|i| (i / (2 * period), i % (2 * period))) {
        let (g, at) = (k / period, 2 * period * v + k);
        let want =
            turned::<B>(&x[v][g * set..][..set], &s[v][g * set % s[v].len()..][..set], period, k % period);
        assert_eq!(if lasting { u[k % 4][at / 4] } else { u[0][at] }, want);
    }
}

#[test]
fn stars_follow_their_definition() {
    let t = Terms::most(7, 2);
    stars::<Small>(&t, 256, 2, true);
    stars::<Wide>(&t, 256, 1, true);
    stars::<Bit>(&t, 128, 1, false);
}

/// Words of outputs hold the digits of their ring alone.
#[test]
fn outputs_are_cut_to_their_digits() {
    let t = Terms::most(7, 2);
    let mut p = Program::new(&t);
    let (x, huge) = (p.source(Ring::Small, Shape::Lanes, 40), p.source(Ring::Huge, Shape::Whole, 40));
    let (key, wide) = (p.given(Ring::Small, Shape::Equal, 40), p.source(Ring::Wide, Shape::Lanes, 40));
    let (sum, gate) = (p.sum(&[(x, u64::MAX)], 0), p.keep(product(x, key, None)));
    let kept = p.keep_values(Form { linear: Some(wide), ..Form::default() }, To::Coordinates(1));
    let inputs = share::<Small>(&t, &numbers(1, 40, 1 << 17, 3), 1).into_iter().map(|x| (vec![x], vec![]));
    let (keys, plan) = (keys::deal(&t, &[3; 64]), p.finish().unwrap());
    for run in honest(&mut Meter::new(t.n), &keys, &plan, inputs.collect(), Seeds::Run(5)) {
        for w in [x, key, sum, gate, huge, kept, wide] {
            let top = match run.output(w).unwrap() {
                Data::Small(x) => x.data.iter().fold(0, |a, b| a | b).ilog2(),
                Data::Huge(x) => x.data.iter().fold(0, |a, b| a | b).ilog2(),
                Data::Wide(x) => x.data.iter().fold(0, |a, b| a | b).ilog2(),
                _ => 0,
            };
            assert!([16, 103, 63].contains(&top), "{top}");
        }
    }
}

/// One batch with gates, lifts and places by values among 200 holders.
#[test]
#[ignore = "minutes"]
fn a_batch_among_200() {
    let t = Terms::most(200, 66);
    let (plan, inputs, wires) = common::mixed(&t, false, Seeds::Run(6));
    let runs = honest(&mut Meter::new(t.n), &keys::deal(&t, &[4; 64]), &plan, inputs, Seeds::Run(6));
    assert!(common::holds(&t, &runs, &wires));
}
