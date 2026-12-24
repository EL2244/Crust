//! Dots: honest batches against the values in the clear, false replies, and shapes that are refused.
mod common;

use common::dots::{Dots, SHAPES, WIDE, dot, parties};
use common::moves::{NOBODY, SEEDS, change, pair};
use common::{Turn, dealt, honest, terms};
use harness::Meter;
use seed_engine::keys::Terms;
use seed_engine::program::{Dot, Family, Program, Ring, Wire};
use seed_engine::run::Run;
use seed_engine::{Set, fp, rule};

/// Settings with each field of points, with folds, without them and on slots.
fn settings() -> Vec<(Terms, bool)> {
    let spare = |n, f| Terms { slots: f + 1, ..terms(n, f) };
    let plain = [(3, 1, true), (5, 2, true), (16, 1, true), (4, 1, false), (17, 1, false)];
    let plain = plain.map(|(n, f, folds)| (terms(n, f), folds));
    plain.into_iter().chain([spare(4, 1), spare(7, 2), spare(15, 1)].map(|t| (t, false))).collect()
}

const RINGS: [Ring; 2] = [Ring::Bit, Ring::Short];

/// The small settings in both rings, and one with the largest field on bits.
fn cases() -> Vec<(Terms, bool, Ring)> {
    let small = settings().into_iter().filter(|s| s.0.n < 8).flat_map(|s| RINGS.map(|r| (s.0, s.1, r)));
    small.chain([(terms(16, 1), true, Ring::Bit)]).collect()
}

#[test]
fn honest_batches_give_the_values_in_the_clear() {
    for ((t, folds), ring) in settings().into_iter().flat_map(|s| RINGS.map(|r| (s, r))) {
        let shapes = [&SHAPES[..], if ring == Ring::Bit { &WIDE[..] } else { &[] }].concat();
        for plain in [0, 300, if ring == Ring::Bit { 140_000 } else { 3000 }] {
            let p = Dots::new(&t, ring, folds, &shapes, plain);
            let end = honest(&mut Meter::new(t.n), &dealt(&t, SEEDS), &p, SEEDS, 0).unwrap();
            assert_eq!(p.wrong(&end), (0, 0));
        }
        for shape in &shapes {
            let p = Dots::new(&t, ring, folds, &[*shape], 0);
            assert_eq!(
                p.wrong(&honest(&mut Meter::new(t.n), &dealt(&t, SEEDS), &p, SEEDS, 1).unwrap()),
                (0, 0)
            );
        }
    }
}

/// Flips these two lanes of a reply of bits. Modulo p it adds one to the first and takes one from the second.
fn bump(ring: Ring, count: usize, lanes: [usize; 2]) -> impl Fn(&mut [u8]) {
    move |b| {
        if ring == Ring::Bit {
            return lanes.iter().for_each(|l| b[l / 8] ^= 1 << (l % 8));
        }
        let (mut values, mut out) = (fp::take(b, count).unwrap(), Vec::new());
        values[lanes[0]] = fp::add(values[lanes[0]], 1);
        values[lanes[1]] = fp::sub(values[lanes[1]], 1);
        seed_engine::wire::put_values(&mut out, &values, 10);
        b.copy_from_slice(&out);
    }
}

#[test]
fn false_replies_are_refused() {
    for (t, folds, ring) in cases() {
        for i in 0..SHAPES.len() {
            let p = Dots::new(&t, ring, folds, &[SHAPES[8], SHAPES[i]][i % 2..], 100);
            let part = p.parts.last().unwrap();
            // Two lanes of one group where it has two, or of two groups.
            let (d, count) = (part.dot, p.plan.count(part.kept));
            let swapped = d.cols < d.rows && d.rows <= if ring == Ring::Bit { 256 } else { 26 };
            let lanes = match (swapped, d.cols) {
                (true, _) => [d.cols * d.outer, (d.rows - 1) * d.cols * d.outer],
                (_, 1) => [0, count - 1],
                _ => [0, (d.cols - 1) * d.outer],
            };
            let lie = || change(&p, p.plan.place_of(part.kept), None, bump(ring, count, lanes));
            let end = pair(&t, &p, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
            assert_eq!(p.wrong(&end), (2, 0));
            let lie = || change(&p, p.plan.place_of_public(part.shown), None, bump(ring, count, lanes));
            let end = pair(&t, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()));
            assert_eq!(p.wrong(&end), (0, 2));
        }
    }
}

/// Two false lanes along the basis, both past its first word.
#[test]
fn false_replies_in_far_columns_are_refused() {
    for (t, folds, _) in cases().into_iter().filter(|c| c.2 == Ring::Bit) {
        for (shape, far) in [(0, [64, 95]), (2, [64, 128]), (2, [192, 199]), (3, [128, 255])] {
            let p = Dots::new(&t, Ring::Bit, folds, &WIDE[shape..shape + 1], 0);
            let (part, d) = (&p.parts[0], p.parts[0].dot);
            let lanes = far.map(|i| i * d.outer * if d.cols < d.rows && d.rows <= 256 { d.cols } else { 1 });
            let lie = || change(&p, p.plan.place_of(part.kept), None, bump(Ring::Bit, 0, lanes));
            assert_eq!(
                p.wrong(&pair(&t, &p, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()))),
                (2, 0)
            );
        }
    }
}

/// Sizes at which the sums modulo p must be reduced on the way.
#[test]
fn long_sums_modulo_p_stay_in_their_words() {
    let long = [
        ([1, 1, 2, 20000], [20000, 20001], [[0, 0, 1], [0, 1, 1]]),
        ([1, 20000, 1, 2], [20001, 2], [[0, 1, 1], [0, 0, 1]]),
    ];
    let (t, p) = (terms(3, 1), Dots::new(&terms(3, 1), Ring::Short, true, &long, 200_000));
    assert_eq!(p.wrong(&honest(&mut Meter::new(3), &dealt(&t, SEEDS), &p, SEEDS, 0).unwrap()), (0, 0));
}

#[test]
fn errors_in_two_groups_cancel_without_weights() {
    for (t, folds, ring) in cases() {
        let p = Dots::new(&t, ring, folds, &SHAPES[..5], 0);
        for part in &p.parts {
            let (count, d) = (p.plan.count(part.kept), part.dot);
            let next = if d.cols < d.rows { d.outer } else { d.cols * d.outer };
            for other in [next, d.outer - 1].into_iter().filter(|&l| l > 0) {
                let lie = || change(&p, p.plan.place_of(part.kept), None, bump(ring, count, [0, other]));
                let end = pair(&t, &p, rule::ROW_WEIGHTS, 1, &NOBODY, None, &|| Box::new(lie()));
                assert_eq!(p.wrong(&end), (2, 0));
            }
        }
    }
}

#[test]
fn a_cheater_that_shifts_its_point_is_refused() {
    let t = terms(5, 2);
    let p = Dots::new(&t, Ring::Bit, true, &SHAPES[1..2], 0);
    let (left, round) = (p.parts[0].dot.left.wire, p.plan.round(p.plan.place_of(p.parts[0].kept)));
    let shift = |me: usize, run: &mut Run| {
        if let (seed_engine::lab::Data::Words(x), true) = (run.points_mut(left), me == 4) {
            x[0] ^= 1;
        }
    };
    // The shift stands while the dot is sent, and is taken back before the check.
    let twice = move |me: usize, run: &mut Run| {
        if run.done() + 1 == round || run.done() == round {
            shift(me, run);
        }
    };
    let rules = rule::KEPT_ROWS | rule::OPEN_ROWS;
    let end = pair(&t, &p, rules, 4, &twice, None, &|| Box::new(|_: Turn| {}));
    assert!(p.wrong(&end).0 > 0);
}

#[test]
fn bad_shapes_are_refused() {
    let t = Terms { slots: 2, ..terms(4, 1) };
    let build = |change: &dyn Fn(&mut Program, &mut Dot, &mut Wire, &mut Set)| {
        let mut p = Program::new(&t, parties(&t, false));
        let [x, y, mut z] = [60, 90, 120].map(|count| p.source(Family::All, Ring::Bit, count));
        let (mut d, mut panel) = (dot(&([10, 3, 4, 2], [0; 2], [[0, 2, 1], [0, 2, 1]]), x, y), 15);
        change(&mut p, &mut d, &mut z, &mut panel);
        p.open_dot(d, Some(z), panel, 0);
        p.finish().is_ok()
    };
    assert!(build(&|_, _, _, _| {}) && build(&|_, _, _, panel| *panel = 7));
    assert!(!build(&|_, _, _, panel| *panel = 3));
    assert!(!build(&|_, d, _, _| d.inner = 0) && !build(&|_, d, _, _| d.rows = 0));
    assert!(!build(&|_, d, _, _| d.outer = 0) && !build(&|_, d, _, _| d.cols = 0));
    assert!(!build(&|_, d, _, _| d.rows = 2) && !build(&|_, d, _, _| d.inner = usize::MAX));
    assert!(!build(&|_, d, _, _| d.left.row = isize::MAX) && build(&|_, d, _, _| d.left.row = -1000));
    for (size, fits) in [(1 << 20, true), (-1 << 20, true), ((1 << 20) + 1, false), (isize::MIN, false)] {
        let all = [build(&|_, d, _, _| d.left.start = size), build(&|_, d, _, _| d.right.row = size)];
        assert_eq!((all, build(&|_, d, _, _| d.left.step = size)), ([fits; 2], fits));
    }
    assert!(build(&|_, d, _, _| d.inner = 1 << 20) && !build(&|_, d, _, _| d.inner = (1 << 20) + 1));
    assert!(!build(&|p, d, _, _| d.left.wire = p.source(Family::All, Ring::Bit, 61)));
    assert!(!build(&|p, d, _, _| d.right.wire = p.source(Family::All, Ring::Bit, 91)));
    assert!(!build(&|p, d, _, _| d.right.wire = p.source(Family::All, Ring::Residue, 90)));
    assert!(!build(&|p, _, z, _| *z = p.source(Family::All, Ring::Residue, 120)));
    let wide = |cols: usize| {
        move |p: &mut Program, d: &mut Dot, z: &mut Wire, _: &mut Set| {
            (d.cols, *z) = (cols, p.source(Family::All, Ring::Bit, 30 * cols));
        }
    };
    assert!(build(&wide(256)) && !build(&wide(257)));
    let residues = |p: &mut Program, d: &mut Dot, z: &mut Wire, _: &mut Set| {
        [d.left.wire, d.right.wire, *z] =
            [60, 90, 120].map(|count| p.source(Family::All, Ring::Residue, count));
    };
    assert!(!build(&residues));
    let short = |cols: usize| {
        move |p: &mut Program, d: &mut Dot, z: &mut Wire, _: &mut Set| {
            [d.left.wire, d.right.wire, *z] =
                [60, 90, 30 * cols].map(|n| p.source(Family::All, Ring::Short, n));
            d.cols = cols;
        }
    };
    assert!(build(&short(26)) && !build(&short(27)));
    let moved = |p: &mut Program, d: &mut Dot, _: &mut Wire, _: &mut Set| {
        p.turn_to(1);
        d.right.wire = p.source(Family::All, Ring::Bit, 90);
        p.turn_to(0);
    };
    assert!(!build(&moved) && !build(&|p, _, _, _| p.turn_to(1)));
}
