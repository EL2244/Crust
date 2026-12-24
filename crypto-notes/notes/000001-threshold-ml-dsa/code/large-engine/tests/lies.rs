//! False sums, roots, points and replies of the check end with no pass.
mod common;

use common::{Play, batch, planes, values};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::base::{Base, Data, Planes, Q, Ring, mask, odd_inverse};
use large_engine::points::Terms;
use large_engine::program::{Form, Plan, Program, Shape, Star, To, Wire};
use large_engine::{keys, rule};
use std::sync::{Arc, Mutex};

fn product(a: Wire, b: Wire) -> Form {
    Form { products: vec![(a, b)], ..Form::default() }
}

fn program(t: &Terms) -> Plan {
    let mut p = Program::new(t);
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 8));
    let gate = p.keep(product(a, b));
    let (small, wide) = (p.lift(Ring::Small, 17, Some(product(gate, b)), 8), p.lift(Ring::Wide, 64, None, 8));
    let (small, wide) = (small.factors().unwrap(), wide.factors().unwrap());
    p.keep(product(small.0, small.1));
    p.keep_values(product(wide.0, wide.1), To::Slots);
    let [x, s] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 128));
    p.keep_values(Form { star: Some(Star { x, s, period: 128, runs: 1 }), ..Form::default() }, To::Plain);
    let q = p.source(Ring::Q, Shape::Lanes, 12);
    p.keep(product(q, q));
    p.finish().unwrap()
}

/// The holders that pass.
fn passes(t: &Terms, plan: &Plan, play: Play) -> usize {
    let inputs = (0..t.n).map(|_| (Vec::new(), Vec::new())).collect();
    let ends = batch(&mut Meter::new(t.n), &keys::deal(t, &[4; 64]), plan, inputs, Seeds::Run(4), play);
    ends.map_or(0, |x| x.iter().flatten().count())
}

/// The holders that pass under a lie on the values of each class.
fn under(
    t: &Terms,
    plan: &Plan,
    without: u64,
    lie: impl FnMut(usize, usize, &mut Data) + Send + 'static,
) -> usize {
    passes(t, plan, Play { without, lie: Some(Box::new(lie)), bend: None })
}

/// Adds the lowest or the highest digit to the first lane of the first value, or to the last lane of the last one.
fn add(x: &mut Data, last: bool, top: bool) {
    fn to<B: Base>(x: &mut Planes<B>, last: usize, by: u64) {
        let (plane, lane) = ((x.planes - 1) * last, (x.count - 1) * last);
        B::put(x.plane_mut(plane), lane, by);
    }
    match x {
        Data::Bit(x) => to(x, last as usize, 1),
        Data::Small(x) => to(x, last as usize, 1 << (16 * top as usize)),
        Data::Wide(x) => to(x, last as usize, 1 << (63 * top as usize)),
        Data::Q(x) => to(x, last as usize, 1 << (22 * top as usize)),
        _ => {}
    }
}

#[test]
fn a_false_sum_needs_its_row() {
    let t = Terms::most(7, 2);
    let (plan, seen) = (program(&t), Arc::new(Mutex::new(Vec::new())));
    let note = seen.clone();
    let lift = |x: &Data| {
        matches!(x, Data::Small(x) if x.count == 16) || matches!(x, Data::Wide(x) if x.planes == 8)
    };
    let honest =
        under(&t, &plan, 0, move |r, k, x| note.lock().unwrap().extend((!lift(x)).then_some((r, k))));
    assert!(honest == t.n && seen.lock().unwrap().len() == 5);
    for (at, high) in seen.lock().unwrap().iter().flat_map(|x| [(*x, false), (*x, true)]) {
        let play = |without| {
            under(&t, &plan, without, move |r, k, x| {
                if (r, k) == at {
                    add(x, high, high)
                }
            })
        };
        assert_eq!((play(0), play(rule::KEPT_ROWS)), (0, t.n), "{at:?} {high}");
    }
}

/// A root off by its top digit and the other root, each with its own iota, and an iota off by its top digit.
#[test]
fn each_row_of_a_lift_is_needed() {
    fn lie<B: Base>(x: &mut Planes<B>, m: usize, kind: usize) {
        let (root, iota) = (B::get(x.plane(1), 2), B::get(x.plane(1), 6));
        let other = [root ^ 1 << (m - 1), !root & mask(m), root][kind];
        let inverse = if kind < 2 { odd_inverse(!other.wrapping_mul(2)) } else { iota ^ 1 << (m - 1) };
        B::put(x.plane_mut(1), 2, other.wrapping_sub(root));
        B::put(x.plane_mut(1), 6, inverse.wrapping_sub(iota));
    }
    let t = Terms::most(5, 1);
    for (ring, m, form) in [(Ring::Small, 9, true), (Ring::Small, 17, false), (Ring::Wide, 40, true)] {
        let mut p = Program::new(&t);
        let a = p.source(Ring::Bit, Shape::Lanes, 4);
        p.lift(ring, m, form.then(|| product(a, a)), 4);
        let plan = p.finish().unwrap();
        for (kind, rule) in [rule::ROOT_ROW, rule::KEPT_ROWS, rule::IOTA_ROW].into_iter().enumerate() {
            let play = |without| {
                under(&t, &plan, without, move |_, _, x| match x {
                    Data::Small(x) => lie(x, m, kind),
                    Data::Wide(x) => lie(x, m, kind),
                    _ => {}
                })
            };
            assert_eq!((play(0), play(rule)), (0, t.n), "{m} {kind}");
        }
    }
}

/// With 33 groups of 256 lanes, products stay in groups for two levels.
#[test]
fn the_last_lane_of_a_long_vector_is_checked() {
    let t = Terms::most(5, 1);
    for ring in [Ring::Bit, Ring::Small] {
        let mut p = Program::new(&t);
        let a = p.source(ring, Shape::Lanes, 33 * 256);
        p.keep(product(a, a));
        let plan = p.finish().unwrap();
        let play = |without| under(&t, &plan, without, |_, _, x| add(x, true, true));
        assert_eq!((under(&t, &plan, 0, |_, _, _| ()), play(0), play(rule::KEPT_ROWS)), (t.n, 0, t.n));
    }
}

/// The functionality grants this shift.
#[test]
fn the_coordinator_can_shift_a_chosen_wire() {
    let (t, zeros) = (Terms::most(7, 2), vec![vec![0; 3]]);
    let mut p = Program::new(&t);
    let x = p.chosen(Ring::Q, Shape::Equal, 3, 1);
    p.keep(product(x, x));
    let (plan, keys) = (p.finish().unwrap(), keys::deal(&t, &[4; 64]));
    for by in [0, 1] {
        let inputs = (0..t.n).map(|_| (Vec::new(), vec![planes::<Q>(&zeros)])).collect();
        let lie = Box::new(move |r, _, x: &mut Data| {
            if r == by {
                add(x, false, false)
            }
        });
        let play = Play { lie: Some(lie), ..Play::default() };
        let ends = batch(&mut Meter::new(t.n), &keys, &plan, inputs, Seeds::Run(4), play).unwrap();
        let runs: Vec<_> = ends.into_iter().map(Result::unwrap).collect();
        assert_eq!(values::<Q>(&t, &runs, x, false)[1], [by as u64, 0, 0]);
    }
}

#[test]
fn a_changed_reply_ends_the_batch() {
    let t = Terms::most(7, 2);
    let plan = program(&t);
    for (round, part, all) in (0..plan.rounds() * 6).map(|i| (1 + i / 6, i % 3, i % 6 < 3)) {
        let changed = Arc::new(Mutex::new(0));
        let count = changed.clone();
        let bend = move |r: usize, replies: &mut Vec<Vec<u8>>| {
            for x in
                replies.iter_mut().rev().take(if all { 7 } else { 1 }).filter(|x| r == round && !x.is_empty())
            {
                let at = (x.len() - 1) * part / 2;
                x[at] ^= 1;
                *count.lock().unwrap() += 1;
            }
        };
        let passed = passes(&t, &plan, Play { bend: Some(Box::new(bend)), ..Play::default() });
        let changed = *changed.lock().unwrap();
        let most = if round == plan.rounds() || changed == 0 { t.n - changed } else { 0 };
        assert_eq!(passed, most, "{round} {part} {all}");
    }
}

/// The coin of the first ring alone stands on a node.
#[test]
fn a_coin_on_a_node_stops_the_batch() {
    let t = Terms::most(5, 1);
    let play = |without| {
        let (keys, play) = (keys::deal(&t, &[4; 64]), Play { without, ..Play::default() });
        batch(&mut Meter::new(t.n), &keys, &program(&t), vec![(vec![], vec![]); t.n], Seeds::Run(4), play)
            .err()
    };
    assert_eq!((play(0), play(rule::ON_NODE)), (None, Some(large_engine::Abort::Test)));
}
