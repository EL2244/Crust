//! The check on sharings that are made in the clear.
use super::Prover;
use super::ring::{self, Check};
use crate::base::{Base, Bit, Data, Held, Matrix, Planes, Q, Ring, Small, Wide, mask, odd_inverse};
use crate::hash;
use crate::points::{self, Terms};
use crate::program::{Form, Kind, Op, Plan, Program, Shape, Star, To, Wire};
use crate::rule;
use mldsa::keccak::Stream;

macro_rules! by {
    ($ring:expr, $f:ident($($a:expr),*)) => {
        match $ring {
            Ring::Bit => $f::<Bit>($($a),*),
            Ring::Small => $f::<Small>($($a),*),
            Ring::Wide | Ring::Huge => $f::<Wide>($($a),*),
            Ring::Q => $f::<Q>($($a),*),
        }
    };
}

fn random<B: Base>(s: &mut Stream, planes: usize, count: usize) -> Planes<B> {
    let mut out = Planes::new(planes, count);
    (0..planes).for_each(|c| B::draw(s, out.plane_mut(c), count, B::RING.bits()));
    out
}

fn stack<B: Base>(parts: &[&Planes<B>]) -> Planes<B> {
    let data = parts.iter().flat_map(|p| p.data.clone()).collect();
    Planes { planes: parts.iter().map(|p| p.planes).sum(), count: parts[0].count, data }
}

/// All points of wires with these slots.
fn share<B: Held>(t: &Terms, slots: &Planes<B>, s: &mut Stream) -> Vec<Data> {
    let w = B::RING.planes();
    let mut nodes: Vec<_> = (0..slots.planes / w).map(|i| t.slot::<B>(i)).collect();
    nodes.extend((0..t.f).map(|j| t.point::<B>(j)));
    let at: Vec<_> = (0..t.n).map(|j| t.point::<B>(j)).collect();
    let m = points::expand::<B>(&points::lagrange::<B>(&nodes, &at), nodes.len());
    let all = m.times(&stack(&[slots, &random(s, t.f * w, slots.count)]));
    let each = w * all.words();
    (0..t.n)
        .map(|j| {
            B::hold(Planes { planes: w, count: slots.count, data: all.data[j * each..][..each].to_vec() })
        })
        .collect()
}

/// The values at some elements, from the points of the first holders.
fn read<B: Held>(t: &Terms, x: &[&Data], at: &[points::Element]) -> Planes<B> {
    let nodes: Vec<_> = (0..x.len()).map(|j| t.point::<B>(j)).collect();
    let m = points::expand::<B>(&points::lagrange::<B>(&nodes, at), nodes.len());
    m.times(&stack(&x.iter().map(|x| B::view(x).unwrap()).collect::<Vec<_>>()))
}

fn slots<B: Held>(t: &Terms, x: &[&Data]) -> Planes<B> {
    read(t, x, &(0..t.slots).map(|i| t.slot::<B>(i)).collect::<Vec<_>>())
}

/// in, or out, on k slots.
fn lanes<B: Base>(k: usize, out: bool) -> Matrix {
    let (w, l) = (B::RING.planes(), B::RING.lanes());
    let mut m = if out { Matrix::new(k * l, k * w) } else { Matrix::new(k * w, k * l) };
    for (s, b, c) in (0..k * l * w).map(|i| (i / (l * w), i / w % l, i % w)) {
        if out {
            m.at[(s * l + b) * k * w + s * w + c] = points::lane_out::<B>(b)[c];
        } else {
            m.at[(s * w + c) * k * l + s * l + b] = points::lane_in::<B>(b)[c];
        }
    }
    m
}

/// Slots that hold one value for each wire.
fn plain<B: Base>(k: usize, x: &Planes<B>) -> Planes<B> {
    let mut out = Planes::new(k * B::RING.planes(), x.count);
    (0..k).for_each(|s| out.plane_mut(s * B::RING.planes()).copy_from_slice(&x.data));
    out
}

fn drawn<B: Held>(t: &Terms, shape: Shape, count: usize, s: &mut Stream) -> Vec<Data> {
    let (w, k) = (B::RING.planes(), if shape.single() { 1 } else { t.slots });
    let mut x = random::<B>(s, k * w, count);
    match shape {
        Shape::Lanes | Shape::OneLanes => x = lanes::<B>(k, false).times(&lanes::<B>(k, true).times(&x)),
        Shape::Equal | Shape::OnePlain => x = plain(k, &random(s, 1, count)),
        Shape::Plain => {
            (0..k * w).filter(|c| c % w != 0).for_each(|c| x.plane_mut(c).fill(Default::default()))
        }
        Shape::Low(low) => (low..k).for_each(|i| x.plane_mut(i).fill(Default::default())),
        Shape::OneTrace => {
            let (tr, mut sum) = (points::traces::<B>(), Planes::<B>::new(1, count));
            let unit = (0..8).find(|c| B::unit(tr[*c])).unwrap();
            (0..8).for_each(|c| B::add_scaled(&mut sum.data, x.plane(c), tr[c]));
            B::add_scaled(x.plane_mut(unit), &sum.data, B::neg(B::inverse(tr[unit])));
        }
        _ => {}
    }
    share(t, &x, s)
}

fn form<B: Held>(form: &Form, count: usize, p: &[Data]) -> Data {
    let (mut out, at) = (Planes::<B>::new(B::RING.planes(), count), |w: Wire| B::view(&p[w.0]).unwrap());
    form.products.iter().for_each(|(x, y)| points::add_product(&mut out, at(*x), at(*y)));
    form.linear.iter().for_each(|w| out.add_scaled(at(*w), 1));
    if let Some(Star { x, s, period, runs }) = form.star {
        for (g, i) in (0..count * runs).map(|e| (e / (period * runs), e % (period * runs))) {
            let (mut left, mut right) = (Planes::<B>::new(8, count), Planes::<B>::new(8, count));
            let (from, lane) = (g * period * runs, i % period);
            for (c, k) in (0..8 * period).map(|e| (e / period, e % period)) {
                let v = B::get(at(x).plane(c), from + i - lane + (lane + k) % period);
                B::put(left.plane_mut(c), g * period + k, if lane + k < period { v } else { B::neg(v) });
                let y = B::get(at(s).plane(c), if at(s).count == period * runs { i } else { from + i });
                B::put(right.plane_mut(c), g * period + k, y);
            }
            points::add_product(&mut out, &left, &right);
        }
    }
    B::hold(out)
}

fn values<B: Held>(t: &Terms, f: &Form, count: usize, all: &[Vec<Data>]) -> Planes<B> {
    let each: Vec<_> = all.iter().map(|p| form::<B>(f, count, p)).collect();
    lanes::<B>(t.slots, true).times(&slots(t, &each.iter().collect::<Vec<_>>()))
}

fn kept<B: Held>(plan: &Plan, at: usize, all: &[Vec<Data>], s: &mut Stream) -> Vec<Data> {
    let (t, step) = (&plan.terms, &plan.steps[at]);
    let (v, n) = (values::<B>(t, &step.form, step.count, all), step.count);
    let Kind::Values(to, _) = step.kind else { return share(t, &lanes::<B>(t.slots, false).times(&v), s) };
    let wires = plan.nodes[step.out.0].count;
    let mut x = Planes::<B>::new(if matches!(to, To::Rows | To::Slots) { 4 } else { 1 }, wires);
    for (a, i) in (0..v.planes * n).map(|e| (e / n, e % n)) {
        let value = B::get(v.plane(a), i);
        match to {
            To::Rows => B::put(x.plane_mut(i % 4), (a * n + i) / 4, value),
            To::Slots => B::put(x.plane_mut(a % 4), a / 4 * n + i, value),
            To::Same(_) => B::put(&mut x.data, i, if a == 0 { value } else { 0 }),
            _ => B::put(&mut x.data, a * n + i, value),
        }
    }
    let k = if plan.nodes[step.out.0].shape.single() { 1 } else { t.slots };
    share(t, &if x.planes == 4 { lanes::<B>(1, false).times(&x) } else { plain(k, &x) }, s)
}

/// The root, or iota.
fn lift<B: Held>(plan: &Plan, at: usize, all: &[Vec<Data>], iota: bool, s: &mut Stream) -> Vec<Data> {
    let (t, step) = (&plan.terms, &plan.steps[at]);
    let Kind::Lift { m, rho, formed, .. } = step.kind else { panic!() };
    let rho = values::<B>(t, &Form { linear: Some(rho), ..Form::default() }, step.count, all);
    let bits = formed.then(|| values::<Bit>(t, &step.form, step.count, all));
    let mut out = Planes::<B>::new(rho.planes, step.count);
    for (a, i) in (0..rho.planes * step.count).map(|e| (e / step.count, e % step.count)) {
        let r = B::get(rho.plane(a), i);
        let e = bits.as_ref().map_or(0, |b| Bit::get(b.plane(a), i) ^ (r & 1));
        let root = if r & 1 == e { r } else { !r } & mask(m);
        B::put(out.plane_mut(a), i, if iota { odd_inverse(!(root.wrapping_mul(2))) } else { root });
    }
    share(t, &lanes::<B>(t.slots, false).times(&out), s)
}

fn local<B: Held>(plan: &Plan, i: usize, p: &[Data]) -> Data {
    let (node, at) = (&plan.nodes[i], |w: &Wire| B::view(&p[w.0]).unwrap());
    let mut out = Planes::<B>::new(B::RING.planes(), node.count);
    match &node.op {
        Op::Sum(parts, constant) => {
            parts.iter().for_each(|(w, a)| out.add_scaled(at(w), B::of(*a)));
            (0..node.count).for_each(|k| B::put(out.plane_mut(0), k, *constant));
        }
        Op::Part(w, from) => out = at(w).part(*from, node.count),
        Op::Join(parts) => {
            let mut to = 0;
            for w in parts {
                (0..out.planes)
                    .for_each(|c| B::add_lanes(out.plane_mut(c), to, at(w).plane(c), 0, at(w).count));
                to += at(w).count;
            }
        }
        Op::Parity(w) => {
            for (c, k) in (0..8 * node.count).map(|e| (e / node.count, e % node.count)) {
                let x = match &p[w.0] {
                    Data::Small(x) => Small::get(x.plane(c), k),
                    x => Wide::get(Wide::view(x).unwrap().plane(c), k),
                };
                B::put(out.plane_mut(c), k, x);
            }
        }
        _ => panic!(),
    }
    B::hold(out)
}

/// A lie adds an element times a power of the holder's point to the last lane of a node at some holders.
#[derive(Clone, Copy)]
struct Lie(usize, points::Element, usize, usize);

fn raised<B: Held>(t: &Terms, j: usize, a: &points::Element, power: usize) -> points::Element {
    (0..power).fold(*a, |x, _| points::mul::<B>(&x, &t.point::<B>(j)))
}

fn add<B: Held>(x: &mut Data, a: &points::Element) {
    let mut y = B::view(x).unwrap().clone();
    let last = y.count - 1;
    (0..y.planes.min(8)).for_each(|c| B::put(y.plane_mut(c), last, B::of(a[c])));
    *x = B::hold(y);
}

fn evaluate(plan: &Plan, lie: Option<Lie>, seed: u8) -> Vec<Vec<Data>> {
    let (t, mut s) = (&plan.terms, hash::oracle("large-engine/test", &[&[seed]]));
    let mut all = vec![Vec::new(); t.n];
    for (i, node) in plan.nodes.iter().enumerate() {
        let mut made = match node.op {
            Op::Drawn(_) | Op::Given | Op::Chosen(_) => {
                by!(node.ring, drawn(t, node.shape, node.count, &mut s))
            }
            Op::Kept(at) => by!(node.ring, kept(plan, at, &all, &mut s)),
            Op::Root(at) => by!(node.ring, lift(plan, at, &all, false, &mut s)),
            Op::Iota(at) => by!(node.ring, lift(plan, at, &all, true, &mut s)),
            _ => all.iter().map(|p| by!(node.ring, local(plan, i, p))).collect(),
        };
        if let Some(Lie(_, a, holders, power)) = lie.filter(|l| l.0 == i) {
            for (j, x) in made.iter_mut().enumerate().rev().take(holders) {
                by!(node.ring, add(x, &by!(node.ring, raised(t, j, &a, power))));
            }
        }
        all.iter_mut().zip(made).for_each(|(p, x)| p.push(x));
    }
    all
}

fn total<B: Held>(x: &[&Data]) -> Data {
    let mut out = B::view(x[0]).unwrap().clone();
    x[1..].iter().for_each(|y| out.add_scaled(B::view(y).unwrap(), 1));
    B::hold(out)
}

fn bytes<B: Held>(x: &Planes<B>) -> Vec<u8> {
    let mut out = Vec::new();
    x.encode(&mut out, B::RING.bits());
    out
}

fn fits<B: Held>(t: &Terms, x: &[&Data]) -> bool {
    let d = t.degree() + 1;
    let rest = read::<B>(t, &x[..d], &(d..t.n).map(|j| t.point::<B>(j)).collect::<Vec<_>>());
    bytes(&rest) == bytes(&stack(&x[d..].iter().map(|y| B::view(y).unwrap()).collect::<Vec<_>>()))
}

fn held<B: Held>(t: &Terms, x: &[&Data], all: bool) -> Data {
    B::hold(if all { slots(t, x) } else { read(t, x, &[t.slot::<B>(0)]) })
}

/// Whether the test of form and the last test pass. shift changes the sums of a level, of Open (8) or of Blind (9).
fn play(plan: &Plan, lie: Option<Lie>, shift: Option<(usize, usize)>, without: u64) -> (bool, bool) {
    seeded(plan, lie, shift, without, 0).0
}

/// The same on other secrets, with the slots of Y and the error that the last list shows.
type Shown = ((bool, bool), Vec<Data>, Vec<Vec<u8>>);
fn seeded(plan: &Plan, lie: Option<Lie>, shift: Option<(usize, usize)>, without: u64, seed: u8) -> Shown {
    let (t, all) = (&plan.terms, evaluate(plan, lie, seed));
    let g = |r: usize| hash::digest("large-engine/test", &[&[r as u8]]);
    let mut provers: Vec<_> = (0..t.n).map(|j| Prover::new(plan, &all[j], j, &g(0), without)).collect();
    let column = |sent: &[Vec<Data>], i: usize| sent.iter().map(|x| x[i].clone()).collect::<Vec<_>>();
    let bend = |x: &mut Vec<Data>, rings: &[Ring], r: usize| {
        if let Some((_, i)) = shift.filter(|s| s.0 == r && s.1 < x.len()) {
            by!(rings[i], add(&mut x[i], &points::constant(1)));
        }
    };
    for l in 0..plan.levels() {
        let rings: Vec<_> =
            plan.tests.iter().filter(|x| x.rows.as_ref().unwrap().blocks.len() > l).map(|x| x.ring).collect();
        let sent: Vec<_> = provers.iter_mut().zip(&all).map(|(p, x)| p.level(plan, x, l)).collect();
        let mut sums = (0..rings.len())
            .map(|i| by!(rings[i], total(&column(&sent, i).iter().collect::<Vec<_>>())))
            .collect();
        bend(&mut sums, &rings, l);
        provers.iter_mut().zip(&all).for_each(|(p, x)| p.take_level(plan, x, l, &sums, &g(l + 1)).unwrap());
    }
    let rings: Vec<_> = plan.tests.iter().map(|x| x.ring).collect();
    let each = |sent: &[Vec<Data>], f: &dyn Fn(Ring, &[&Data]) -> Data| -> Vec<Data> {
        (0..rings.len()).map(|i| f(rings[i], &column(sent, i).iter().collect::<Vec<_>>())).collect()
    };
    let sent: Vec<_> = provers.iter_mut().zip(&all).map(|(p, x)| p.form(plan, x, &g(20))).collect();
    let form = (0..rings.len()).all(|i| by!(rings[i], fits(t, &column(&sent, i).iter().collect::<Vec<_>>())));
    let sent: Vec<_> = provers.iter().map(|p| p.open(plan)).collect();
    let mut shown = each(&sent, &|r, x| by!(r, held(t, x, true)));
    bend(&mut shown, &rings, 8);
    let sent: Vec<_> = provers.iter_mut().zip(&all).map(|(p, x)| p.blind(plan, x, &shown)).collect();
    let mut e = each(&sent, &|r, x| by!(r, total(x)));
    bend(&mut e, &rings, 9);
    let last =
        |p: &Vec<Data>| plan.tests.iter().map(|x| p[x.rows.as_ref().unwrap().last.0].clone()).collect();
    let value = each(&all.iter().map(last).collect::<Vec<_>>(), &|r, x| by!(r, held(t, x, false)));
    fn error<B: Check>(value: &Data, e: &Data) -> Vec<u8> {
        let (x, mut out) = (B::view(value).unwrap(), B::view(e).unwrap().clone());
        let whole = B::whole(&B::group(x, 0, x.count, 0, 1, x.count));
        B::write(&mut out.data, 0, &ring::join::<B>(&B::powers(), &whole, &mut B::room()));
        bytes(&out)
    }
    let errors = (0..rings.len()).map(|i| by!(rings[i], error(&value[i], &e[i]))).collect();
    ((form, provers.iter().all(|p| p.passes(plan, &value, &e))), shown, errors)
}

fn product(x: Wire, y: Wire, linear: Option<Wire>) -> Form {
    Form { products: vec![(x, y)], linear, star: None }
}

/// A program with each kind of place, and the wires that lies meet.
fn program(count: usize) -> (Plan, Vec<Wire>) {
    let mut p = Program::new(&Terms::most(5, 1));
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, count));
    let gate = p.keep(Form { products: vec![(a, b), (b, b), (a, a)], linear: Some(a), star: None });
    let one = p.lift(Ring::Small, 16, Some(product(gate, b, Some(a))), count);
    let two = p.lift(Ring::Small, 17, None, count);
    let x = p.keep(Form { products: vec![one.factors, two.factors], linear: None, star: None });
    let (long, key) = (p.source(Ring::Small, Shape::Lanes, 512), p.given(Ring::Small, Shape::Equal, 256));
    let star = |x, s, period, runs| Form { star: Some(Star { x, s, period, runs }), ..Form::default() };
    let u = p.keep_values(star(long, key, 128, 2), To::Rows);
    let [hot, steps] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 256));
    let verdict = p.keep_values(star(hot, steps, 128, 1), To::Plain);
    let wide = p.lift(Ring::Wide, 9, Some(product(a, b, None)), count);
    let rho = p.keep_values(product(wide.factors.0, wide.factors.1, None), To::Slots);
    let (trace, equal) = (p.source(Ring::Wide, Shape::OneTrace, 3), p.source(Ring::Wide, Shape::Equal, 5));
    let same = p.keep_values(product(equal, equal, None), To::Same(Shape::OnePlain));
    let (low, q) = (p.source(Ring::Q, Shape::Low(1), 30), p.source(Ring::Q, Shape::Lanes, 25));
    let (square, spread) = (p.keep(product(q, q, Some(q))), p.keep_values(product(q, q, None), To::Equal));
    let root = Wire(one.factors.0.0 - 1);
    (
        p.finish().unwrap(),
        vec![gate, x, u, verdict, rho, same, square, spread, root, one.factors.0, trace, low, a],
    )
}

/// Runs the cases side by side.
fn each(count: usize, case: &(dyn Fn(usize) + Sync)) {
    std::thread::scope(|s| (0..count).for_each(|i| drop(s.spawn(move || case(i)))));
}

#[test]
fn coordinates_over_the_ring_of_points() {
    fn of<B: Check>() {
        let a = B::draw_one(&mut hash::oracle("large-engine/test", &[]));
        let x = ring::split::<B>(&a);
        let back = ring::join::<B>(
            &B::powers(),
            &B::whole(&B::group(&x, 0, x.count, 0, 1, x.count)),
            &mut B::room(),
        );
        assert!(ring::vanishes::<B>(&ring::minus::<B>(&a, &back)));
    }
    of::<Bit>();
    of::<Small>();
    of::<Wide>();
    of::<Q>();
}

#[test]
fn true_rows_pass_at_each_width() {
    for count in [3, 70, 260] {
        assert_eq!(play(&program(count).0, None, None, 0), (true, true));
    }
}

#[test]
fn false_values_points_and_sums_fail() {
    let (plan, wires) = program(5);
    let (one, n) = (points::constant(1), plan.terms.n);
    each(wires.len(), &|i| {
        let w = wires[i];
        if i < 8 {
            let lie = Some(Lie(w.0, one, n, 0));
            let ends = (play(&plan, lie, None, 0), play(&plan, lie, None, rule::KEPT_ROWS));
            assert_eq!(ends, ((true, false), (true, true)), "{i}");
        }
        assert!(!play(&plan, Some(Lie(w.0, one, 1, 0)), None, 0).0);
    });
    let shifts = [
        (0, 0),
        (0, 3),
        (1, 1),
        (2, 2),
        (3, 1),
        (8, 0),
        (8, 1),
        (8, 2),
        (8, 3),
        (9, 0),
        (9, 1),
        (9, 2),
        (9, 3),
    ];
    each(shifts.len(), &|i| {
        let shift = shifts[i];
        let levels = plan.tests.iter().filter(|x| x.rows.as_ref().unwrap().blocks.len() > shift.0).count();
        assert_eq!(play(&plan, None, Some(shift), 0).1, shift.0 < 8 && shift.1 >= levels, "{shift:?}");
    });
}

#[test]
fn degree_error_and_factors_stay_hidden_or_tested() {
    let (plan, wires) = program(5);
    let (one, n) = (points::constant(1), plan.terms.n);
    for i in [2, 3, 4, 10] {
        let lie = Some(Lie(wires[i].0, one, n, plan.terms.f + 1));
        assert_eq!(
            (play(&plan, lie, None, 0), play(&plan, lie, None, rule::RAISED)),
            ((false, true), (true, true))
        );
    }
    for (ring, i) in [(0, 3), (1, 1), (2, 5), (3, 6)] {
        let error =
            |rule, seed| seeded(&plan, Some(Lie(wires[i].0, one, n, 0)), None, rule, seed).2[ring].clone();
        assert!(error(0, 1) != error(0, 2) && error(rule::BLIND, 1) == error(rule::BLIND, 2));
    }
    for ring in 0..4 {
        let lie = Some(Lie(plan.tests[ring].rows.as_ref().unwrap().y0.0, one, n, 0));
        let moves =
            |rule| seeded(&plan, lie, None, rule, 0).1[ring] != seeded(&plan, None, None, rule, 0).1[ring];
        assert!(moves(0) && !moves(rule::Y0));
        let lie = Some(Lie(plan.tests[ring].rows.as_ref().unwrap().x0.0, points::digits(33), n, 0));
        let error = |lie, rule| seeded(&plan, lie, Some((8, ring)), rule::BLIND | rule, 0).2[ring].clone();
        assert!(error(lie, 0) != error(None, 0) && error(lie, rule::X0) == error(None, rule::X0));
    }
}

/// Each lie leaves the domain and keeps the degree: a coordinate off the image of in, one with a trace, a constant in
/// all slots, and the point itself, which differs from slot to slot.
#[test]
fn each_domain_has_its_rows() {
    let (mut p, mut lies) = (Program::new(&Terms::most(5, 1)), Vec::new());
    let a = p.source(Ring::Bit, Shape::Lanes, 2);
    p.keep(product(a, a, None));
    for ring in [Ring::Bit, Ring::Small, Ring::Wide] {
        for shape in [Shape::Lanes, Shape::Equal, Shape::OneLanes, Shape::OnePlain, Shape::Plain] {
            lies.push((p.source(ring, shape, 2), points::digits(2), 0));
        }
        lies.push((p.source(ring, Shape::OneTrace, 2), points::digits(32), 0));
    }
    for ring in [Ring::Bit, Ring::Small, Ring::Wide] {
        lies.push((p.source(ring, Shape::Equal, 2), points::constant(1), 1));
    }
    lies.push((p.source(Ring::Q, Shape::Equal, 2), points::constant(1), 1));
    lies.push((p.source(Ring::Q, Shape::Low(1), 2), points::constant(1), 0));
    let plan = p.finish().unwrap();
    assert_eq!(play(&plan, None, None, 0), (true, true));
    each(lies.len(), &|i| {
        let lie = Some(Lie(lies[i].0.0, lies[i].1, plan.terms.n, lies[i].2));
        let ends = (play(&plan, lie, None, 0), play(&plan, lie, None, rule::DOMAIN));
        assert_eq!(ends, ((true, false), (true, true)), "{i}");
    });
}

#[test]
fn nodes_are_found_in_the_residue_field() {
    fn of<B: Check>() {
        let (mut plane, even) =
            (Planes::<B>::new(1, B::RING.degree()), B::RING.bits() == 17 || B::RING.bits() == 64);
        B::put(&mut plane.data, 7, if even { 2 } else { 0 });
        let moved = |m| B::is_node(&B::plus(&B::node(m), &B::read(&plane.data, 0)));
        assert!((0..16).all(moved));
        let (lane, by) = if B::RING == Ring::Q { (0, 16) } else { (4, 1) };
        B::put(&mut plane.data, lane, by);
        assert!(!B::is_node(&B::read(&plane.data, 0)));
    }
    of::<Bit>();
    of::<Small>();
    of::<Wide>();
    of::<Q>();
}

fn each_coefficient_counts<B: Check>() {
    let (degree, bits) = (B::RING.degree(), B::RING.bits());
    assert!(ring::vanishes::<B>(&B::node(0)));
    for (i, bit) in (0..degree * bits).map(|k| (k / bits, k % bits)) {
        let mut plane = Planes::<B>::new(1, degree);
        B::put(&mut plane.data, i, 1 << bit);
        assert!(!ring::vanishes::<B>(&B::read(&plane.data, 0)));
    }
}

#[test]
fn the_last_test_reads_each_bit_of_each_coefficient() {
    each_coefficient_counts::<Bit>();
    each_coefficient_counts::<Small>();
    each_coefficient_counts::<Wide>();
    each_coefficient_counts::<Q>();
}

fn kernel<B: Base>() -> points::Element {
    let (z, mut back) = (points::digits(2), [0; 8]);
    for b in 0..4 {
        let lane = (0..8).fold(0, |s, c| B::add(s, B::mul(points::lane_out::<B>(b)[c], z[c])));
        (0..8).for_each(|c| back[c] = B::add(back[c], B::mul(points::lane_in::<B>(b)[c], lane)));
    }
    points::sub::<B>(&z, &back)
}

#[test]
fn kept_and_chosen_wires_have_domains_and_degrees() {
    let mut p = Program::new(&Terms::most(5, 1));
    let (a, w) = (p.source(Ring::Bit, Shape::Lanes, 4), p.source(Ring::Wide, Shape::Lanes, 4));
    let mut lies =
        vec![(p.keep(product(a, a, None)), kernel::<Bit>()), (p.keep(product(w, w, None)), kernel::<Wide>())];
    for to in [To::Slots, To::Rows, To::Plain, To::Equal] {
        lies.push((p.keep_values(product(w, w, None), to), kernel::<Wide>()));
    }
    let chosen = [Ring::Wide, Ring::Q].map(|ring| p.chosen(ring, Shape::Lanes, 4, 1));
    lies.push((chosen[0], kernel::<Wide>()));
    let plan = p.finish().unwrap();
    each(lies.len(), &|i| {
        let lie = Some(Lie(lies[i].0.0, lies[i].1, plan.terms.n, 0));
        let ends = (play(&plan, lie, None, 0), play(&plan, lie, None, rule::DOMAIN));
        assert_eq!(ends, ((true, false), (true, true)), "{i}");
    });
    assert!(chosen.iter().all(|w| !play(&plan, Some(Lie(w.0, points::constant(1), 1, 0)), None, 0).0));
}

#[test]
fn long_vectors_stay_in_groups_for_two_levels() {
    let mut p = Program::new(&Terms::most(5, 1));
    let a = p.source(Ring::Bit, Shape::Lanes, 33 * 256);
    p.keep(product(a, a, None));
    assert_eq!(p.finish().unwrap().tests[0].rows.as_ref().unwrap().blocks[..2], [8, 5]);
}

#[test]
fn each_sum_of_a_ring_with_no_row_reads_wires_and_blind() {
    use crate::{base::Huge, check::sums, program::SUMS};
    let plan = |other: Option<Shape>| {
        let mut p = Program::new(&Terms::most(5, 1));
        let (x, wide) = (p.source(Ring::Small, Shape::Lanes, 8), p.source(Ring::Huge, Shape::Whole, 3));
        p.keep_values(product(x, x, None), To::Coordinates(8));
        other.map(|shape| p.source(Ring::Wide, shape, 1));
        (p.finish().unwrap(), wide)
    };
    let rows = |other| plan(other).0.tests.iter().any(|x| x.ring == Ring::Wide && x.rows.is_some());
    assert!(
        !rows(None) && !rows(Some(Shape::Whole)) && rows(Some(Shape::Lanes)) && rows(Some(Shape::OneWhole))
    );
    let level = |narrow: bool, part: bool| {
        let mut p = Program::new(&Terms::most(5, 1));
        let (x, whole) = (p.source(Ring::Small, Shape::OnePlain, 8), p.source(Ring::Wide, Shape::Whole, 1));
        let y = p.source(Ring::Small, Shape::Lanes, 1);
        let kept = if narrow {
            p.keep_values(Form { linear: Some(x), ..Form::default() }, To::Level)
        } else {
            whole
        };
        p.keep(product(y, y, None));
        part.then(|| p.part(kept, 0, 1));
        p.finish().unwrap().tests.iter().any(|x| x.ring == Ring::Wide && x.rows.is_some())
    };
    assert!(!level(true, false) && level(true, true) && level(false, false));
    let (plan, wide) = plan(None);
    let last = plan.tests.len() - 1;
    let weights = |w: Wire, lane: usize, g: u8| -> Vec<Vec<u128>> {
        let zero = |x: &crate::program::Node| Data::Huge(Planes::new(8, x.count));
        let mut points: Vec<_> = plan.nodes.iter().map(zero).collect();
        if let Data::Huge(x) = &mut points[w.0] {
            x.data[lane] = 1 << 103;
        }
        let Data::Huge(y) = sums::<Huge>(&plan, &points, last, &[g; 64]) else { panic!() };
        (0..SUMS).map(|k| (0..8).map(|c| y.plane(c)[k]).collect()).collect()
    };
    let read = |w, lane| weights(w, lane, 1).iter().filter(|x| x.iter().any(|y| *y != 0)).count();
    let one = weights(wide, 2, 1);
    assert!(
        one.iter().filter(|x| **x == one[0]).count() < 4
            && one != weights(wide, 1, 1)
            && one != weights(wide, 2, 2)
    );
    assert!(read(wide, 2) >= 30 && read(plan.tests[last].form, 31) == 1);
    let mut drawn = [0; 4];
    Huge::draw(&mut hash::oracle("large-engine/test", &[]), &mut drawn, 4, 104);
    assert!(drawn.iter().any(|x| x >> 100 != 0));
}
