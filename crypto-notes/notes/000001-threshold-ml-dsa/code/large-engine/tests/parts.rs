//! Batches among some of the holders, on fewer slots, and loads of single wires.
mod common;

use common::{Play, batch, honest, values};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::base::{Base, Bit, Data, Q, Ring, Small, Wide};
use large_engine::keys::{self, Keys};
use large_engine::points::Terms;
use large_engine::program::{Form, Plan, Program, Shape, Star, To, Wire};
use large_engine::{groups, rule, setup};

const T: Terms = Terms::new(10, 2, 3);

fn product(a: Wire, b: Wire) -> Form {
    Form { products: vec![(a, b)], ..Form::default() }
}

/// Single wires from a batch of all holders, with their values.
fn stored(keys: &[Keys]) -> (Vec<Vec<Data>>, [Vec<Vec<u64>>; 2]) {
    let mut p = Program::new(&T);
    let (x, q) = (p.source(Ring::Small, Shape::OneLanes, 70), p.source(Ring::Q, Shape::OnePlain, 30));
    let a = p.source(Ring::Bit, Shape::Lanes, 1);
    p.keep(product(a, a));
    let none = (0..T.n).map(|_| (vec![], vec![])).collect();
    let runs = honest(&mut Meter::new(T.n), keys, &p.finish().unwrap(), none, Seeds::Run(1));
    let points = runs.iter().map(|r| [x, q].map(|w| r.output(w).unwrap().clone()).to_vec()).collect();
    (points, [values::<Small>(&T, &runs, x, true), values::<Q>(&T, &runs, q, true)])
}

fn program(t: &Terms, groups: bool) -> (Plan, [Wire; 9]) {
    let mut p = Program::new(t);
    if t.slots < 3 {
        p.by_values();
    }
    if groups {
        p.on_groups();
    }
    let (x, q) = (p.given(Ring::Small, Shape::OneLanes, 70), p.given(Ring::Q, Shape::OnePlain, 30));
    let [key, long] = [x, q].map(|w| p.keep_values(Form { linear: Some(w), ..Form::default() }, To::Load));
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 280));
    let gate = p.keep(product(a, b));
    let lift = p.lift(Ring::Small, 17, Some(product(gate, a)), 280).factors().unwrap();
    let bit = p.keep(product(lift.0, lift.1));
    let rows = p.keep_values(product(bit, key), To::Rows);
    let wide = p.lift(Ring::Wide, 9, None, 3);
    let top = p.weighed(wide, 1 << 55);
    let slots = p.keep_values(product(top.0, top.1), To::Slots);
    let square = p.keep(product(long, long));
    p.source(Ring::Q, Shape::Low(1), 12);
    (p.finish().unwrap(), [key, long, a, b, gate, rows, wide.bit, slots, square])
}

#[test]
fn parts_of_a_list_load_and_compute() {
    for groups in [false, true] {
        let keys = if groups { keys::deal_groups(&T, &[1; 64]) } else { keys::deal(&T, &[1; 64]) };
        let (points, [x, q]) = stored(&keys);
        let sets: [(&[usize], _); 4] = [
            (&[0, 2, 3, 5, 6, 8, 9], 2),
            (&[1, 2, 4, 7, 9], 1),
            (&[0, 1, 2, 3, 4, 5, 6, 7, 9], 3),
            (&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 1),
        ];
        for (members, slots) in sets {
            let t = T.among(members, slots);
            let (plan, w) = program(&t, groups);
            let these: Vec<_> = members.iter().map(|j| keys[*j].among(&t).unwrap()).collect();
            let inputs = || members.iter().map(|j| (points[*j].clone(), vec![])).collect();
            let runs = honest(&mut Meter::new(t.n), &these, &plan, inputs(), Seeds::Run(2));
            let (key, long) = (values::<Small>(&t, &runs, w[0], false), values::<Q>(&t, &runs, w[1], false));
            assert!(key.iter().all(|v| *v == x.concat()) && long.iter().all(|v| *v == q[0]));
            let [a, b, gate, bit] = [2, 3, 4, 6].map(|i| values::<Bit>(&t, &runs, w[i], false));
            let (rows, wide) =
                (values::<Small>(&t, &runs, w[5], true), values::<Wide>(&t, &runs, w[7], true));
            for (v, i) in (0..4 * slots * 280).map(|k| (k / 280, k % 280)) {
                assert!(
                    gate[v][i] == a[v][i] & b[v][i] && rows[i % 4][70 * v + i / 4] == gate[v][i] * key[0][i]
                );
            }
            assert!((0..12 * slots).all(|k| wide[k / 3 % 4][k / 12 * 3 + k % 3] == bit[k / 3][k % 3] << 55));
            assert!(
                values::<Q>(&t, &runs, w[8], false)[0].iter().zip(&q[0]).all(|(y, z)| *y == Q::mul(*z, *z))
            );
            for (class, without) in [(1, 0), (2, 0), (1, rule::KEPT_ROWS), (2, rule::KEPT_ROWS)] {
                let lie = move |round, k, x: &mut Data| match x {
                    Data::Small(x) if (round, class) == (2, 1) && x.count == 280 => x.data[k] ^= 1,
                    Data::Q(x) if (round, class) == (2, 2) => Q::put(&mut x.data, 0, 1),
                    _ => {}
                };
                let play = Play { without, lie: Some(Box::new(lie)), ..Play::default() };
                let ends = batch(&mut Meter::new(t.n), &these, &plan, inputs(), Seeds::Run(2), play);
                assert_eq!(ends.is_ok_and(|x| x.iter().all(Result::is_ok)), without != 0);
            }
        }
    }
}

#[test]
fn parts_are_rising_lists_of_holders() {
    let keys = keys::deal(&T, &[1; 64]);
    for (members, slots) in
        [(&[0, 2, 1, 3, 4][..], 1), (&[0, 1, 2, 3, 10], 1), (&[0, 1, 2, 3], 1), (&[0, 1, 2, 3, 4], 2)]
    {
        assert!(!T.among(members, slots).valid() && keys[0].among(&T.among(members, slots)).is_none());
    }
    let t = T.among(&[0, 1, 2, 3, 4], 1);
    assert!(
        keys[5].among(&t).is_none()
            && keys[0].among(&Terms::new(11, 2, 3).among(&[0, 1, 2, 3, 10], 1)).is_none()
    );
    let mut p = Program::new(&t);
    let x = p.chosen(Ring::Q, Shape::Equal, 1, 1);
    p.keep(product(x, x));
    assert!(p.finish().is_err() && T.among(&(0..10).collect::<Vec<_>>(), 3) == T);
}

#[test]
fn parts_and_loads_keep_their_bounds() {
    let (all, spare, t): (Vec<_>, _, _) =
        ((0..12).collect(), Terms::new(12, 2, 2), T.among(&[0, 1, 2, 3, 4, 5, 6], 2));
    assert!(
        spare.among(&all, 1).valid()
            && !spare.among(&all, 3).valid()
            && !t.among(&[0, 1, 2, 3, 4], 1).valid()
    );
    // A fault at the first member is not forgotten.
    let mut turned = T.among(&[2, 1, 3, 4, 5], 1);
    turned.f = T.f;
    assert!(!turned.valid() && !T.among(&[256, 1, 2, 3, 4], 1).valid());
    let mut raised = T.among(&[1, 2, 3, 4, 5], 1);
    raised.n = 7;
    assert!(!raised.valid() && !Terms::new(300, 2, 3).among(&(0..300).collect::<Vec<_>>(), 1).valid());
    let kems: Vec<_> = (0..7).map(|j| setup::kem_key(&[j + 1; 64])).collect();
    let start = |t: &Terms| setup::Setup::new(t, 0, &kems, &[1; 64], &[9; 64]).is_ok();
    let keys = keys::deal(&T, &[1; 64]).swap_remove(0);
    let group = |k: &Keys| groups::Setup::new(k, &[1; 64]).is_ok();
    assert!(start(&Terms::new(7, 2, 2)) && !start(&t) && group(&keys) && !group(&keys.among(&t).unwrap()));
    let (third, far) = (keys::deal(&T, &[1; 64]).swap_remove(4), T.among(&[1, 2, 4, 7, 9], 1));
    let (part, salt) =
        (third.among(&far).unwrap(), |k: &Keys| keys::Salt::draw(k, &[1; 64], &[2; 64]).bytes());
    assert!(part.layer(&[2; 64])[3] == third.layer(&[2; 64])[7] && salt(&part) == salt(&third));
    let load = |shape, square: bool, late: bool| {
        let mut p = Program::new(&t);
        let x = p.given(Ring::Small, shape, 1);
        let products = if square { vec![(x, x)] } else { vec![] };
        p.keep_values(Form { products, linear: Some(x), star: None }, To::Load);
        if late {
            p.by_values();
        }
        p.finish().is_ok()
    };
    assert!(load(Shape::OneLanes, false, false) && !load(Shape::Lanes, false, false));
    assert!(!load(Shape::OneLanes, true, false) && !load(Shape::OneLanes, false, true));
    let other = |ring, shape, star: bool| {
        let mut p = Program::new(&t);
        let x = p.given(ring, shape, 128);
        let star = star.then_some(Star { x, s: x, period: 128, runs: 1 });
        p.keep_values(Form { products: vec![], linear: Some(x), star }, To::Load);
        p.finish().is_ok()
    };
    assert!(other(Ring::Q, Shape::OnePlain, false) && !other(Ring::Q, Shape::OneWhole, false));
    assert!(!other(Ring::Small, Shape::OneLanes, true));
}

#[test]
fn false_gates_and_lifts_by_values_fail() {
    let t = T.among(&[1, 2, 4, 7, 9], 1);
    let keys: Vec<_> = keys::deal(&T, &[1; 64]).iter().filter_map(|k| k.among(&t)).collect();
    let mut p = Program::new(&t);
    p.by_values();
    let a = p.source(Ring::Bit, Shape::Lanes, 3);
    p.keep(product(a, a));
    p.lift(Ring::Small, 9, Some(product(a, a)), 3);
    let plan = p.finish().unwrap();
    for (class, without) in [(0, 0), (0, rule::KEPT_ROWS), (1, 0), (1, rule::IOTA_ROW)] {
        let lie = move |_, k, x: &mut Data| match x {
            Data::Bit(x) if (k, class) == (0, 0) => x.data[0] ^= 1,
            Data::Small(x) if class == 1 => x.data[3] ^= 2,
            _ => {}
        };
        let play = Play { without, lie: Some(Box::new(lie)), ..Play::default() };
        let none = (0..t.n).map(|_| (vec![], vec![])).collect();
        let ends = batch(&mut Meter::new(t.n), &keys, &plan, none, Seeds::Run(2), play);
        assert_eq!(ends.is_ok_and(|x| x.iter().all(Result::is_ok)), without != 0);
    }
}

/// A slice for other slots than slot 0 moves a loaded wire off its domain.
#[test]
fn a_load_has_equal_slots() {
    let t = T.among(&[0, 2, 3, 5, 6, 8, 9], 2);
    let keys: Vec<_> = keys::deal(&T, &[1; 64]).iter().filter_map(|k| k.among(&t)).collect();
    let mut p = Program::new(&t);
    let x = p.source(Ring::Q, Shape::OnePlain, 1);
    p.keep_values(Form { linear: Some(x), ..Form::default() }, To::Load);
    let plan = p.finish().unwrap();
    for without in [0, rule::DOMAIN] {
        let bend = move |r, replies: &mut Vec<Vec<u8>>| {
            let free: Vec<_> = (0..t.n).filter(|j| replies[*j].len() == 32).collect();
            for j in (0..t.n).filter(|j| r == 2 && !free.contains(j)) {
                let at = |l: usize| t.point::<Q>(l)[0];
                let by = free.iter().fold(at(j), |y, l| Q::mul(y, Q::add(at(j), Q::neg(at(*l)))));
                let old = u32::from_le_bytes([replies[j][32], replies[j][33], replies[j][34], 0]);
                replies[j][32..].copy_from_slice(&Q::add(old as u64, by).to_le_bytes()[..3]);
            }
        };
        let play = Play { without, bend: Some(Box::new(bend)), ..Play::default() };
        let none = (0..t.n).map(|_| (vec![], vec![])).collect();
        let ends = batch(&mut Meter::new(t.n), &keys, &plan, none, Seeds::Run(2), play);
        assert_eq!(ends.is_ok_and(|x| x.iter().all(Result::is_ok)), without != 0);
    }
}
