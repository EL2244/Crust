//! Wide wires: values in coordinates, plain packed wires, and the test of form in the whole ring.
mod common;
#[path = "common/traces.rs"]
mod traces;

use common::{Inputs, Play, batch, honest, share, slots, values};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::base::{Base, Bit, Data, Huge, Planes, Ring, Small, Wide};
use large_engine::keys;
use large_engine::points::{self, Terms};
use large_engine::program::{Form, Plan, Program, Shape, Star, To, Wire};
use large_engine::rule;
use traces::traces;

fn product(a: Wire, b: Wire) -> Form {
    Form { products: vec![(a, b)], ..Form::default() }
}

/// Nonces keep u under masks modulo 2^64 alone, and kits keep the rest.
fn program(t: &Terms, kits: bool) -> (Plan, Vec<Wire>, Vec<Inputs>) {
    let mut p = Program::new(t);
    let mut none: Vec<Inputs> = (0..t.n).map(|_| (vec![], vec![])).collect();
    let out = if kits {
        let (x, gamma) = (p.source(Ring::Wide, Shape::Lanes, 3), p.given(Ring::Wide, Shape::OnePlain, 16));
        let rho = p.keep_values(product(x, x), To::Coordinates(1));
        let level = p.keep_values(Form { linear: Some(gamma), ..Form::default() }, To::Level);
        let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 128));
        let star = Form { star: Some(Star { x: a, s: b, period: 128, runs: 1 }), ..Form::default() };
        let bits = p.keep_values(star.clone(), To::Packed);
        let points = share::<Wide>(t, &[(1..17).map(|i| u64::MAX / i).collect()], 3);
        none.iter_mut().zip(points).for_each(|(x, y)| x.0.push(y));
        vec![x, rho, level, bits, p.keep_values(star, To::Plain), p.source(Ring::Huge, Shape::Whole, 5)]
    } else {
        let x = p.source(Ring::Small, Shape::Lanes, 264);
        vec![x, p.keep_values(product(x, x), To::Coordinates(8))]
    };
    (p.finish().unwrap(), out, none)
}

#[test]
fn values_go_to_coordinates_and_slots() {
    for (t, groups) in [(Terms::most(7, 2), false), (Terms::most(13, 4), true), (Terms::most(25, 8), false)] {
        let keys = if groups { keys::deal_groups(&t, &[1; 64]) } else { keys::deal(&t, &[1; 64]) };
        let (plan, w, inputs) = program(&t, false);
        let runs = honest(&mut Meter::new(t.n), &keys, &plan, inputs, Seeds::Run(1));
        let (x, u) = (values::<Small>(&t, &runs, w[0], false), traces::<Wide>(&t, &runs, w[1]));
        for (v, i) in (0..4 * t.slots * 264).map(|k| (k / 264, k % 264)) {
            assert_eq!(u(v / 4, i % 8, (v % 4 * 264 + i) / 8) % (1 << 17), x[v][i] * x[v][i] % (1 << 17));
        }
        assert!((0..8).any(|i| u(0, i, 0) >> 17 != 0));
        let (plan, w, inputs) = program(&t, true);
        let runs = honest(&mut Meter::new(t.n), &keys, &plan, inputs, Seeds::Run(2));
        let (x, rho) = (values::<Wide>(&t, &runs, w[0], false), traces::<Huge>(&t, &runs, w[1]));
        assert!(
            (0..12 * t.slots)
                .all(|k| rho(k / 12, 0, k % 12) == x[k / 3][k % 3].wrapping_mul(x[k / 3][k % 3]))
        );
        let gamma = traces::<Huge>(&t, &runs, w[2]);
        assert!(
            (0..16 * t.slots).all(|k| gamma(k / 16, k % 8, k % 16 / 8) == u64::MAX / (k as u64 % 16 + 1))
        );
        let (packed, single) = (slots::<Bit>(&t, &runs, w[3], false), values::<Bit>(&t, &runs, w[4], true));
        for (v, i) in (0..4 * t.slots * 128).map(|k| (k / 128, k % 128)) {
            let at = |c| Bit::get(packed.plane(8 * (v / 4) + c), v % 4 * 128 + i);
            assert!(at(0) == single[0][128 * v + i] && (1..8).all(|c| at(c) == 0));
        }
        let _ = traces::<Huge>(&t, &runs, w[5]);
    }
}

/// Whether all pass on a program with one place, when the coordinator adds this to a slot of the new wires or flips the
/// top digit of a slice.
fn passes(to: To, (plane, by): (usize, u128), without: u64) -> bool {
    let t = Terms::most(7, 2);
    let (keys, mut p) = (keys::deal(&t, &[1; 64]), Program::new(&t));
    let ring = [(To::Coordinates(8), Ring::Small), (To::Packed, Ring::Bit)]
        .iter()
        .find(|x| x.0 == to)
        .map_or(Ring::Wide, |x| x.1);
    let x = p.source(ring, if to == To::Level { Shape::OnePlain } else { Shape::Lanes }, 16);
    p.keep_values(Form { linear: Some(x), ..Form::default() }, to);
    let lie = move |_, _, x: &mut Data| match x {
        Data::Wide(x) => Wide::put(x.plane_mut(plane), 0, by as u64),
        Data::Huge(x) => x.plane_mut(plane)[0] += by,
        Data::Bit(x) => Bit::put(x.plane_mut(plane), 0, by as u64),
        _ => {}
    };
    let top = if ring == Ring::Small { 7 } else { 12 };
    let bend = move |r, replies: &mut Vec<Vec<u8>>| {
        if let Some(b) = replies.iter_mut().find(|b| r == 2 && by == 0 && b.len() > 32) {
            b[32 + top] ^= 128;
        }
    };
    let play = Play { without, lie: Some(Box::new(lie)), bend: Some(Box::new(bend)) };
    let none = (0..t.n).map(|_| (vec![], vec![])).collect();
    let ends = batch(&mut Meter::new(t.n), &keys, &p.finish().unwrap(), none, Seeds::Run(3), play);
    ends.is_ok_and(|x| x.iter().all(Result::is_ok))
}

#[test]
fn low_digits_have_rows_and_high_digits_fit() {
    for (to, m) in [(To::Coordinates(8), 17), (To::Coordinates(1), 64), (To::Level, 64)] {
        let low = (5, 1 << (m - 1));
        assert!(!passes(to, low, 0) && passes(to, low, rule::KEPT_ROWS) && passes(to, (5, 1 << m), 0));
        assert!(!passes(to, (0, 0), 0) && passes(to, (0, 0), rule::FORM));
    }
    assert!(!passes(To::Packed, (1, 1), 0) && passes(To::Packed, (1, 1), rule::KEPT_ROWS));
}

#[test]
fn no_place_computes_in_the_widest_ring() {
    let refused = |build: &dyn Fn(&mut Program, Wire) -> Wire| {
        let mut p = Program::new(&Terms::most(7, 2));
        let x = p.source(Ring::Wide, Shape::Lanes, 8);
        p.keep(product(x, x));
        build(&mut p, x);
        p.finish().is_err()
    };
    assert!(!refused(&|p, _| p.source(Ring::Huge, Shape::Whole, 1)));
    assert!(refused(&|p, _| p.source(Ring::Huge, Shape::Lanes, 1)));
    assert!(refused(&|p, _| p.source(Ring::Wide, Shape::Level, 1)) && refused(&|p, x| p.cast(x)));
    assert!(refused(&|p, _| p.given(Ring::Huge, Shape::Whole, 1)));
    assert!(refused(&|p, _| p.chosen(Ring::Huge, Shape::Lanes, 1, 1)));
    assert!(refused(&|p, x| p.keep_values(product(x, x), To::Coordinates(4))));
    assert!(refused(&|p, x| p.keep_values(Form { linear: Some(x), ..Form::default() }, To::Level)));
    let huge = |p: &mut Program, _| {
        let h = p.source(Ring::Huge, Shape::Whole, 8);
        p.keep(product(h, h))
    };
    assert!(refused(&huge));
}

/// The coordinator adds a polynomial that vanishes in slot 0 and at the holders with no slice.
#[test]
fn equal_slots_have_rows_on_the_image() {
    let t = Terms::most(7, 2);
    let play = |shift: u32, without| {
        let (keys, mut p) = (keys::deal(&t, &[1; 64]), Program::new(&t));
        let x = p.source(Ring::Wide, Shape::OnePlain, 8);
        p.keep_values(Form { linear: Some(x), ..Form::default() }, To::Level);
        let bend = move |r, replies: &mut Vec<Vec<u8>>| {
            let free: Vec<_> = (0..t.n).filter(|j| replies[*j].len() == 32).collect();
            for j in (0..t.n).filter(|j| r == 2 && !free.contains(j)) {
                let gap = |l: &usize| points::sub::<Wide>(&t.point::<Wide>(j), &t.point::<Wide>(*l));
                let by = free.iter().fold(t.point::<Wide>(j), |y, l| points::mul::<Wide>(&y, &gap(l)));
                let mut x = Planes::<Huge>::decode(&replies[j][32..], 8, 1, 104).unwrap();
                (0..8).for_each(|c| x.data[c] = x.data[c].wrapping_add((by[c] as i64 as u128) << shift));
                replies[j].truncate(32);
                x.encode(&mut replies[j], 104);
            }
        };
        let play = Play { without, lie: None, bend: Some(Box::new(bend)) };
        let none = (0..t.n).map(|_| (vec![], vec![])).collect();
        let ends = batch(&mut Meter::new(t.n), &keys, &p.finish().unwrap(), none, Seeds::Run(4), play);
        ends.is_ok_and(|x| x.iter().all(Result::is_ok))
    };
    assert!(!play(63, 0) && play(63, rule::DOMAIN) && play(64, 0));
}

#[test]
fn wide_wires_run_on_one_slot_by_values() {
    let (t, keys) = (Terms::most(7, 2), keys::deal(&Terms::most(7, 2), &[1; 64]));
    let part = t.among(&[0, 2, 3, 5, 6], 1);
    let these: Vec<_> = [0, 2, 3, 5, 6].map(|j| keys[j].among(&part).unwrap()).into();
    let mut p = Program::new(&part);
    p.by_values();
    let x = p.source(Ring::Wide, Shape::Lanes, 8);
    let w = p.keep_values(product(x, x), To::Coordinates(8));
    let none = (0..5).map(|_| (vec![], vec![])).collect();
    let runs = honest(&mut Meter::new(5), &these, &p.finish().unwrap(), none, Seeds::Run(5));
    let (x, y) = (values::<Wide>(&part, &runs, x, false), traces::<Huge>(&part, &runs, w));
    assert!((0..32).all(|k| y(0, k % 8, k / 8) == x[k / 8][k % 8].wrapping_mul(x[k / 8][k % 8])));
}

/// The top digit of a slice of Deal, on a drawn wire.
#[test]
fn drawn_wide_wires_fit() {
    let t = Terms::most(7, 2);
    let play = |without| {
        let (keys, mut p) = (keys::deal(&t, &[1; 64]), Program::new(&t));
        p.source(Ring::Huge, Shape::Whole, 70);
        let x = p.source(Ring::Bit, Shape::Lanes, 1);
        p.keep(product(x, x));
        let bend = |r, replies: &mut Vec<Vec<u8>>| {
            if r == 1 {
                replies[3][32 + 12] ^= 128;
            }
        };
        let play = Play { without, lie: None, bend: Some(Box::new(bend)) };
        let none = (0..t.n).map(|_| (vec![], vec![])).collect();
        let ends = batch(&mut Meter::new(t.n), &keys, &p.finish().unwrap(), none, Seeds::Run(6), play);
        ends.is_ok_and(|x| x.iter().all(Result::is_ok))
    };
    assert!(!play(0) && play(rule::FORM));
}
