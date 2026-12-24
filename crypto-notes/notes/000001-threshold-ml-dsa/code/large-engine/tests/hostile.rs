//! Altered messages cause no panic, and no pass on false outputs.
mod common;
#[path = "common/traces.rs"]
mod traces;

use common::{Inputs, Play, batch, grouped, holds, honest, mixed, set_up, slots, values};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::Abort;
use large_engine::base::{Base, Bit, Huge, Ring, Small, Wide, mask};
use large_engine::keys::Keys;
use large_engine::points::Terms;
use large_engine::program::{Form, Plan, Program, Shape, To, Wire};
use large_engine::run::Run;
use traces::traces;

#[global_allocator]
static WATCH: harness::hostile::Watch = harness::hostile::Watch;

const SEEDS: Seeds = Seeds::Fixed("hostile");

/// Both ends of each pair hold one key, under one name, and three holders each key of three.
fn agree(keys: Vec<Keys>) {
    let layers: Vec<_> = keys.iter().map(|k| k.layer(&[1; 64])).collect();
    assert!((0..25).all(|i| layers[i / 5][i % 5] == layers[i % 5][i / 5]));
    let stored: Vec<_> = keys.iter().map(Keys::encode).collect();
    let groups: Vec<_> = stored.iter().flat_map(|b| b[132 + 32 * 5..b.len() - 64].chunks(32)).collect();
    assert!(groups.iter().all(|x| groups.iter().filter(|y| y == &x).count() == 3));
}

#[test]
fn the_set_up_refuses_or_bears_each_change() {
    let t = Terms::most(5, 1);
    harness::hostile::campaign(|| Meter::new(t.n), |m, seeds| set_up(m, &t, seeds).map(agree)).assert_clean();
}

#[test]
fn the_set_up_of_groups_refuses_or_bears_each_change() {
    let keys = set_up(&mut Meter::new(5), &Terms::most(5, 1), SEEDS).unwrap();
    harness::hostile::campaign(|| Meter::new(5), |m, seeds| grouped(m, &keys, seeds).map(agree))
        .assert_clean();
}

#[test]
fn a_batch_refuses_or_bears_each_change() {
    changed(Terms::most(5, 1), false);
    changed(Terms::new(6, 1, 2), true);
}

/// The digits of wide wires that hold values are true. The coordinator may shift the others.
#[test]
fn a_batch_with_wide_wires_refuses_or_bears_each_change() {
    let t = Terms::most(5, 1);
    let (keys, mut p) = (set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap(), Program::new(&t));
    let all = [
        (Ring::Small, Shape::Lanes, To::Coordinates(8)),
        (Ring::Wide, Shape::Lanes, To::Coordinates(1)),
        (Ring::Bit, Shape::Lanes, To::Packed),
        (Ring::Wide, Shape::OnePlain, To::Level),
    ];
    let [small, wide, bit, level] = all.map(|(ring, shape, to)| {
        let x = p.source(ring, shape, 8);
        (x, p.keep_values(Form { linear: Some(x), ..Form::default() }, to))
    });
    let huge = p.source(Ring::Huge, Shape::Whole, 3);
    bears(&keys, &p.finish().unwrap(), &vec![(vec![], vec![]); t.n], |runs| {
        let (x, u) = (values::<Small>(&t, runs, small.0, false), traces::<Wide>(&t, runs, small.1));
        let (y, rho) = (values::<Wide>(&t, runs, wide.0, false), traces::<Huge>(&t, runs, wide.1));
        let (b, packed) = (values::<Bit>(&t, runs, bit.0, false), slots::<Bit>(&t, runs, bit.1, false));
        let (z, gamma) = (values::<Wide>(&t, runs, level.0, true), traces::<Huge>(&t, runs, level.1));
        drop(traces::<Huge>(&t, runs, huge));
        (0..32 * t.slots).map(|k| (k / 8, k % 8)).all(|(v, i)| {
            let at = |c| Bit::get(packed.plane(8 * (v / 4) + c), v % 4 * 8 + i);
            u(v / 4, i, v % 4) & mask(17) == x[v][i]
                && rho(v / 4, 0, v % 4 * 8 + i) == y[v][i]
                && (0..8).all(|c| at(c) == if c == 0 { b[v][i] } else { 0 })
                && gamma(v / 4, i, 0) == z[0][i]
        })
    });
}

/// Five of six holders load a wire that all hold, and send a gate, a lift and products by values.
#[test]
fn a_batch_on_a_part_refuses_or_bears_each_change() {
    let (all, members) = (Terms::new(6, 1, 2), [0, 2, 3, 4, 5]);
    let keys = grouped(&mut Meter::new(6), &set_up(&mut Meter::new(6), &all, SEEDS).unwrap(), SEEDS).unwrap();
    let mut p = Program::new(&all);
    let (x, a) = (p.source(Ring::Small, Shape::OneLanes, 2), p.source(Ring::Bit, Shape::Lanes, 1));
    p.keep(product(a, a));
    let runs = honest(&mut Meter::new(6), &keys, &p.finish().unwrap(), vec![(vec![], vec![]); 6], SEEDS);
    let (held, inputs) = (
        values::<Small>(&all, &runs, x, true).concat(),
        members.map(|j| (vec![runs[j].output(x).unwrap().clone()], vec![])),
    );
    for slots in [1, 2] {
        let t = all.among(&members, slots);
        let mut p = Program::new(&t);
        p.by_values();
        if slots == 2 {
            p.on_groups();
        }
        let given = p.given(Ring::Small, Shape::OneLanes, 2);
        let key = p.keep_values(Form { linear: Some(given), ..Form::default() }, To::Load);
        let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 8));
        let gate = p.keep(product(a, b));
        let lift = p.lift(Ring::Small, 17, Some(product(gate, a)), 8).factors().unwrap();
        let bit = p.keep(product(lift.0, lift.1));
        let rows = p.keep_values(product(bit, key), To::Rows);
        bears(&members.map(|j| keys[j].among(&t).unwrap()), &p.finish().unwrap(), &inputs, |runs| {
            let [a, b, gate] = [a, b, gate].map(|w| values::<Bit>(&t, runs, w, false));
            let [key, bit] = [key, bit].map(|w| values::<Small>(&t, runs, w, false));
            let rows = values::<Small>(&t, runs, rows, true);
            (0..32 * slots).map(|k| (k / 8, k % 8)).all(|(v, i)| {
                let (gate, key) = (gate[v][i], key[v][i]);
                (gate, bit[v][i], key) == (a[v][i] & b[v][i], gate, held[i])
                    && rows[i % 4][2 * v + i / 4] == gate * key
            })
        });
    }
}

fn product(a: Wire, b: Wire) -> Form {
    Form { products: vec![(a, b)], ..Form::default() }
}

/// A campaign on one plan, whose outputs are true where all holders pass.
fn bears(keys: &[Keys], plan: &Plan, inputs: &[Inputs], holds: impl Fn(&[Run]) -> bool + Sync) {
    let play = |m: &mut Meter, seeds| {
        let ends = batch(m, keys, plan, inputs.to_vec(), seeds, Play::default())?;
        assert!(holds(&ends.into_iter().collect::<Result<Vec<_>, _>>()?));
        Ok::<_, Abort>(())
    };
    harness::hostile::campaign(|| Meter::new(keys.len()), play).assert_clean();
}

fn changed(t: Terms, groups: bool) {
    let keys = set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap();
    let keys = grouped(&mut Meter::new(t.n), &keys, SEEDS).unwrap();
    let play = |m: &mut Meter, seeds| {
        let (plan, inputs, wires) = mixed(&t, groups, seeds);
        let runs = batch(m, &keys, &plan, inputs, seeds, Play::default())?
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        assert!(holds(&t, &runs, &wires));
        Ok::<_, Abort>(())
    };
    harness::hostile::campaign(|| Meter::new(t.n), play).assert_clean();
}
