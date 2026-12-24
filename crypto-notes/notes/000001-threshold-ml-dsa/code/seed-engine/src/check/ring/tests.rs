//! Simulated parties hold points of values that a test deals, and run the check in the ring with true levels.
use crate::check::Claim;
use crate::gr;
use crate::hash;
use crate::keys::{Long, Terms};
use crate::lam::{self, Lam};
use crate::program::{Form, Parties, Plan, Program, Ring, Wire};
use crate::rule;
use crate::store::{Data, Store};
use mldsa::keccak::Stream;

fn random(count: usize, n: usize, s: &mut Stream) -> Vec<u64> {
    (0..count.div_ceil(256)).flat_map(|_| Lam::draw(s, n).0).take(count).collect()
}

/// The planes of points of all holders, on random polynomials of degree f with these values at a slot.
fn share(t: &Terms, slot: usize, values: &[u64], s: &mut Stream) -> Vec<Vec<u64>> {
    let (e, count) = (t.small(), values.len());
    let rest: Vec<Vec<u64>> = (0..t.f).map(|_| random(e.m * count, 41, s)).collect();
    let point = |j: usize| {
        let (mut out, mut power) = ([values, &vec![0; (e.m - 1) * count]].concat(), gr::ONE);
        for r in &rest {
            power = gr::mul(e, &power, &gr::sub(&gr::lift(j as u8 + 1), &gr::lift(t.slot(slot))));
            gr::add_scaled(e, &mut out, r, &power, 41);
        }
        out
    };
    (0..t.n).map(point).collect()
}

fn share_whole(t: &Terms, values: &[Lam], n: usize, s: &mut Stream) -> Vec<Data> {
    let (z, flat) = (Lam::powers(t.small(), n), values.iter().flat_map(|x| x.0).collect::<Vec<_>>());
    let pack = |p: Vec<u64>| (0..values.len()).map(|i| Lam::pack(&z, &p, flat.len(), 256 * i, n)).collect();
    share(t, 0, &flat, s).into_iter().map(|p| Data::L(pack(p))).collect()
}

/// The values at a slot of entry i of the points of all holders.
fn join(t: &Terms, points: &[Data], i: usize, slot: usize, n: usize) -> Lam {
    let (e, z) = (t.small(), Lam::powers(t.small(), n));
    let weight = |j: usize| Lam::embed(&z, &gr::lagrange(e, (1 << t.n) - 1, j, t.slot(slot)), n);
    (0..t.n).fold(Lam::ZERO, |sum, j| sum.plus(&weight(j).times(&points[j].l()[i], n), n))
}

/// A line in each slot: its modulus, its lanes, and whether it has a square, a product or a star.
#[derive(Clone, Copy, PartialEq)]
enum Shape {
    Plain,
    Square,
    Kept,
    Star,
}

struct World {
    terms: Terms,
    plan: Plan,
    stores: Vec<Store>,
    s: Stream,
}

/// Lane wrong.2 of line wrong.1 in slot wrong.0 is off by wrong.3. Among three holders a long line of bits gives the ring
/// more levels.
fn world(
    t: (usize, usize, usize),
    lines: &[(usize, usize, Shape)],
    wrong: &[(usize, usize, usize, u64)],
) -> World {
    let terms = Terms { n: t.0, f: t.1, holders: [0; 64], long: Long::Aes, slots: t.2 };
    let (all, folds) = ((1 << t.0) - 1, t.0 <= 3 * t.1);
    let mut p = Program::new(&terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds });
    let mut s = hash::oracle("seed-engine/test", &[&[t.0 as u8]]);
    let (mut wires, mut publics) = (Vec::<(Wire, usize, Vec<u64>)>::new(), Vec::new());
    if t == (3, 1, 1) {
        let bits = p.given(Ring::Bit, 1 << 22, 0, 0);
        p.open(Form::product(bits, bits, None), all, 0);
    }
    for slot in 0..t.2 {
        p.turn_to(slot);
        for (at, &(n, count, shape)) in lines.iter().enumerate() {
            let mut given = |count: usize| {
                wires.push((p.given(Ring::Z(n), count, 0, 0), slot, random(count, n, &mut s)));
                wires.last().cloned().unwrap()
            };
            let (a, b) = (given(count), given(count));
            let (mut form, mut value) = (Form::linear(a.0), a.2.clone());
            if shape == Shape::Star {
                let (x, key, e) = (given(5 * count), given(1280), terms.small());
                let pad = |v: &[u64]| [v, &vec![0; (e.m - 1) * v.len()]].concat();
                let u = lam::star(e, &pad(&x.2), &pad(&key.2), n);
                (0..count).for_each(|i| value[i] = value[i].wrapping_add(u[i]));
                form.star = Some((x.0, key.0));
            } else if shape != Shape::Plain {
                let b = if shape == Shape::Square { &a } else { &b };
                (0..count).for_each(|i| value[i] = value[i].wrapping_add(a.2[i].wrapping_mul(b.2[i])));
                form.products.push((a.0, b.0));
            }
            for w in wrong.iter().filter(|w| (w.0, w.1) == (slot, at)) {
                value[w.2] = value[w.2].wrapping_add(w.3);
            }
            value.iter_mut().for_each(|x| *x &= gr::mask(n));
            if shape == Shape::Kept {
                wires.push((p.keep(form, all, 0), slot, value));
            } else {
                publics.push((p.open(form, all, 0), value));
            }
        }
    }
    let plan = p.finish().unwrap();
    let empty = |n: usize| (0..n).map(|_| Data::None).collect::<Vec<_>>();
    let (points, shown) = (plan.nodes.len(), plan.publics.len());
    let store = |_| Store {
        points: empty(points),
        values: Vec::new(),
        publics: empty(shown),
        handed: Vec::new(),
        stars: Vec::new(),
    };
    let mut stores: Vec<Store> = (0..t.0).map(store).collect();
    for (w, slot, value) in &wires {
        let points = share(&terms, *slot, value, &mut s);
        stores.iter_mut().zip(points).for_each(|(st, p)| st.points[w.0] = Data::Wide(p));
    }
    if let (Some((mask, _)), Ring::L(n)) = (plan.folds.last().unwrap().last, plan.folds.last().unwrap().ring)
    {
        let points = share_whole(&terms, &[Lam::draw(&mut s, n)], n, &mut s);
        stores.iter_mut().zip(points).for_each(|(st, p)| st.points[mask.0] = p);
    }
    for (public, value) in &publics {
        stores.iter_mut().for_each(|st| st.publics[public.0] = Data::Wide(value.clone()));
    }
    World { terms, plan, stores, s }
}

/// Whether all tested wires are zero. lie names a level and a value that is kept off by the top bit.
fn check(mut w: World, without: u64, lie: Option<(usize, usize)>) -> bool {
    let (plan, t, folds) = (&w.plan, &w.terms, w.plan.folds.last().unwrap());
    let Ring::L(n) = folds.ring else { panic!() };
    let coins = |round: usize| hash::oracle("seed-engine/test-coins", &[&round.to_le_bytes()]);
    let mut claims: Vec<Claim> =
        (0..t.n).map(|j| Claim::batch(plan, folds, &w.stores[j], &mut coins(0), without)).collect();
    for level in 0..folds.blocks.len() {
        let points: Vec<Data> =
            (0..t.n).map(|j| claims[j].values(plan, folds, &w.stores[j], level)).collect();
        let mut value: Vec<Lam> = (0..points[0].l().len()).map(|i| join(t, &points, i, 0, n)).collect();
        if let Some((_, at)) = lie.filter(|l| l.0 == level) {
            value[at].0[9] ^= 1 << (n - 1);
        }
        let kept = plan.steps[folds.levels[level].0].out.unwrap();
        for (j, point) in share_whole(t, &value, n, &mut w.s).into_iter().enumerate() {
            w.stores[j].points[kept.0] = point;
            assert!(claims[j].fold(plan, folds, &w.stores[j], level, &mut coins(level + 1)));
        }
    }
    if let Some((_, place)) = folds.last {
        let x = join(t, &claims.iter().map(|c| c.left()).collect::<Vec<_>>(), 0, 0, n);
        let public = plan.steps[place.0].public.unwrap();
        w.stores.iter_mut().for_each(|st| st.publics[public.0] = Data::L(vec![x]));
    }
    let points: Vec<Data> = (0..t.n).map(|j| claims[j].tested(plan, folds, &w.stores[j])).collect();
    assert_eq!(points[0].l().len(), folds.tested + folds.further.len());
    if folds.last.is_some() {
        return join(t, &points, 0, 0, n) == Lam::ZERO && join(t, &points, 1, 0, n) == Lam::ZERO;
    }
    (0..t.slots).fold(Lam::ZERO, |sum, s| sum.plus(&join(t, &points, s, s, n), n)) == Lam::ZERO
}

const NARROW: [(usize, usize, Shape); 5] = [
    (17, 300, Shape::Square),
    (13, 1400, Shape::Square),
    (1, 20, Shape::Kept),
    (17, 512, Shape::Star),
    (16, 70, Shape::Plain),
];
const WIDE: [(usize, usize, Shape); 4] =
    [(41, 30, Shape::Square), (18, 300, Shape::Kept), (2, 5, Shape::Square), (41, 30, Shape::Plain)];

#[test]
fn true_rows_pass_and_one_false_row_fails_in_each_line() {
    for t in [(3, 1, 1), (5, 2, 1), (4, 1, 1), (4, 1, 2), (7, 2, 3), (16, 1, 2)] {
        for lines in [&NARROW[..], &WIDE[..]] {
            assert!(check(world(t, lines, &[]), 0, None));
            for (at, &(n, count, _)) in lines.iter().enumerate() {
                let (slot, lane) = (at % t.2, [0, count - 1, count / 2][(at + t.0) % 3]);
                assert!(!check(world(t, lines, &[(slot, at, lane, 1 << (n - 1))]), 0, None), "line {at}");
            }
        }
    }
}

#[test]
fn short_vectors_and_stars_alone_fold() {
    for lines in
        [[(17, 1, Shape::Square)], [(41, 1, Shape::Kept)], [(17, 256, Shape::Star)], [(9, 3, Shape::Plain)]]
    {
        assert!(check(world((3, 1, 1), &lines, &[]), 0, None));
        assert!(!check(world((3, 1, 1), &lines, &[(0, 0, 0, 1)]), 0, None));
    }
}

#[test]
fn a_false_value_of_a_level_fails() {
    let blocks = world((3, 1, 1), &WIDE, &[]).plan.folds[1].blocks.clone();
    assert_eq!(blocks, [8, 3, 3, 2, 2, 2, 2, 2]);
    for level in 0..blocks.len() {
        for at in [0, 2 * blocks[level] - 3] {
            assert!(!check(world((3, 1, 1), &WIDE, &[]), 0, Some((level, at))));
        }
    }
}

#[test]
fn rules_that_are_left_out_let_their_rows_pass() {
    for t in [(3, 1, 1), (4, 1, 2)] {
        assert!(check(world(t, &WIDE, &[(0, 0, 7, 5)]), rule::OPEN_ROWS, None));
        assert!(check(world(t, &WIDE, &[(0, 1, 7, 5)]), rule::KEPT_ROWS, None));
        // Two false rows at one lane of two groups cancel under equal weights.
        let wrong = [(0, 0, 3, 1), (0, 3, 3, u64::MAX)];
        assert!(check(world(t, &WIDE, &wrong), rule::ROW_WEIGHTS, None));
        assert!(!check(world(t, &WIDE, &wrong), 0, None));
    }
}

#[test]
fn a_coin_at_a_node_modulo_two_stops_the_fold() {
    let w = world((3, 1, 1), &WIDE, &[]);
    let (plan, store, mut s) = (&w.plan, &w.stores[0], hash::oracle("seed-engine/test-coins", &[]));
    for m in [0, 7, 14, 15, 16] {
        let (mut side, mut coin) =
            (super::Side::<u64>::batch(plan, &plan.folds[1], store, &mut s, 0), Lam::ZERO);
        (0..256).for_each(|i| coin.0[i] = 2 * i as u64 + if i < 5 { m >> i & 1 } else { 0 });
        assert_eq!(side.fold(store, &[Lam::ZERO; 14], &coin), m > 14);
    }
}
