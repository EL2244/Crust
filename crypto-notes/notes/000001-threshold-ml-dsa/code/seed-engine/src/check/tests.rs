//! Simulated parties hold points of values that a test deals, and run the check with true levels.
use super::Claim;
use crate::fq::{self, F};
use crate::hash;
use crate::k::K;
use crate::keys::{Long, Terms};
use crate::program::{Form, Parties, Plan, Program, Ring, Wire};
use crate::rule;
use crate::small::Small;
use crate::store::{Data, Store};
use mldsa::keccak::Stream;
use mldsa::ring;

fn random(ring: Ring, count: usize, s: &mut Stream) -> Data {
    match ring {
        Ring::Bit => {
            let mut b = vec![0u8; count.div_ceil(8)];
            s.squeeze(&mut b);
            if !count.is_multiple_of(8) {
                b[count / 8] &= (1 << (count % 8)) - 1;
            }
            Data::Words(crate::wire::take_bits(&b, count).unwrap())
        }
        Ring::Residue => Data::Residues((0..count).map(|_| hash::below_q(s)).collect()),
        Ring::K => Data::K((0..count).map(|_| K::draw(s)).collect()),
        Ring::F => Data::F((0..count).map(|_| F::draw(s)).collect()),
        _ => unreachable!(),
    }
}

/// a b + c, lane by lane.
fn form(a: &Data, b: &Data, c: &Data) -> Data {
    match a {
        Data::Words(a) => Data::Words((0..a.len()).map(|i| a[i] & b.words()[i] ^ c.words()[i]).collect()),
        Data::Residues(a) => Data::Residues(
            (0..a.len()).map(|i| ring::add(ring::mul(a[i], b.residues()[i]), c.residues()[i])).collect(),
        ),
        Data::K(a) => Data::K((0..a.len()).map(|i| a[i].times(&b.k()[i]).plus(&c.k()[i])).collect()),
        Data::F(a) => Data::F((0..a.len()).map(|i| a[i].times(&b.f()[i]).plus(&c.f()[i])).collect()),
        _ => unreachable!(),
    }
}

fn copy(x: &Data) -> Data {
    match x {
        Data::Words(x) => Data::Words(x.clone()),
        Data::Residues(x) => Data::Residues(x.clone()),
        Data::K(x) => Data::K(x.clone()),
        Data::F(x) => Data::F(x.clone()),
        _ => Data::None,
    }
}

/// Adds one to a lane.
fn spoil(x: &mut Data, lane: usize) {
    match x {
        Data::Words(x) => x[lane / 64] ^= 1 << (lane % 64),
        Data::Residues(x) => x[lane] = ring::add(x[lane], 1),
        Data::K(x) => x[lane] = x[lane].plus(&K::ONE),
        Data::F(x) => x[lane] = x[lane].plus(&F::embed(1)),
        _ => unreachable!(),
    }
}

/// The points of all holders on random polynomials of degree f.
fn share(t: &Terms, ring: Ring, count: usize, value: &Data, s: &mut Stream) -> Vec<Data> {
    let e = Small::of(t.n);
    let planes = if ring == Ring::Bit { e.m } else { 1 };
    let coefficients: Vec<Vec<Data>> =
        (0..t.f).map(|_| (0..planes).map(|_| random(ring, count, s)).collect()).collect();
    let point = |j: usize| {
        let (mut small, mut residue) = (1, 1);
        let mut out = match value {
            Data::Words(v) => Data::Words([&v[..], &vec![0; (e.m - 1) * v.len()]].concat()),
            _ => copy(value),
        };
        for r in &coefficients {
            (small, residue) = (e.mul(small, j as u8 + 1), ring::mul(residue, j as u32 + 1));
            match &mut out {
                Data::Words(x) => {
                    let w = count.div_ceil(64);
                    for c in 0..e.m {
                        let image = e.mul(small, 1 << c);
                        for d in (0..e.m).filter(|d| image >> d & 1 == 1) {
                            (0..w).for_each(|i| x[d * w + i] ^= r[c].words()[i]);
                        }
                    }
                }
                Data::Residues(x) => {
                    (0..count).for_each(|i| x[i] = ring::add(x[i], ring::mul(residue, r[0].residues()[i])))
                }
                Data::K(x) => {
                    let image = K::embed(e, small);
                    (0..count).for_each(|i| x[i] = x[i].plus(&image.times(&r[0].k()[i])))
                }
                Data::F(x) => (0..count).for_each(|i| x[i] = x[i].plus(&r[0].f()[i].scale(residue))),
                _ => unreachable!(),
            }
        }
        out
    };
    (0..t.n).map(point).collect()
}

/// The values at 0 of whole points of all holders.
fn join(t: &Terms, points: &[Data]) -> Data {
    let (e, all) = (Small::of(t.n), (1 << t.n) - 1);
    match &points[0] {
        Data::K(first) => Data::K(
            (0..first.len())
                .map(|i| {
                    (0..t.n).fold(K::ZERO, |sum, j| {
                        sum.plus(&K::embed(e, e.lagrange(all, j)).times(&points[j].k()[i]))
                    })
                })
                .collect(),
        ),
        Data::F(first) => Data::F(
            (0..first.len())
                .map(|i| {
                    (0..t.n).fold(F::ZERO, |sum, j| sum.plus(&points[j].f()[i].scale(fq::lagrange(all, j))))
                })
                .collect(),
        ),
        _ => unreachable!(),
    }
}

/// The kinds of line, in the order of the plan: for each ring a kept place with two products and an open place, and
/// after those of bits an own claim.
const RINGS: [Ring; 4] = [Ring::Bit, Ring::Residue, Ring::K, Ring::F];

struct World {
    terms: Terms,
    plan: Plan,
    stores: Vec<Store>,
    s: Stream,
}

/// counts gives the lanes in each ring, and zero leaves a ring out. products false leaves only linear forms. Each pair
/// of wrong names a line and a lane that is off by one.
fn world(
    n: usize,
    f: usize,
    folds: bool,
    counts: [usize; 4],
    products: bool,
    wrong: &[(usize, usize)],
) -> World {
    let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: 1 };
    let all = (1 << n) - 1;
    let mut p = Program::new(&terms, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds });
    let mut s = hash::oracle("seed-engine/test", &[&[n as u8]]);
    let (mut wires, mut publics): (Vec<(Wire, Data)>, Vec<_>) = (Vec::new(), Vec::new());
    let mut line = 0;
    let mut off = |mut x: Data| {
        wrong.iter().filter(|w| w.0 == line).for_each(|w| spoil(&mut x, w.1));
        line += 1;
        x
    };
    for (ring, count) in RINGS.into_iter().zip(counts).filter(|r| r.1 > 0) {
        let v: Vec<Data> = (0..5).map(|_| random(ring, count, &mut s)).collect();
        let w: Vec<Wire> = (0..5).map(|_| p.given(ring, count, 0, (ring == Ring::Bit) as u32)).collect();
        let (kept, open) = if products {
            let two = Form { products: vec![(w[0], w[1]), (w[2], w[3])], linear: Some(w[4]), star: None };
            let kept = (p.keep(two, all, 0), form(&v[0], &v[1], &form(&v[2], &v[3], &v[4])));
            (kept, (p.open(Form::product(w[1], w[2], Some(w[0])), all, 0), form(&v[1], &v[2], &v[0])))
        } else {
            (
                (p.keep(Form::linear(w[4]), all, 0), copy(&v[4])),
                (p.open(Form::linear(w[0]), all, 0), copy(&v[0])),
            )
        };
        wires.push((kept.0, off(kept.1)));
        publics.push((open.0, off(open.1)));
        if ring == Ring::Bit && products {
            let rest = p.given(ring, count, 0, 1);
            let zero = Data::Words(vec![0; count.div_ceil(64)]);
            p.claim(Form::product(w[3], w[4], Some(rest)));
            wires.push((rest, off(form(&v[3], &v[4], &zero))));
        }
        wires.extend(w.into_iter().zip(v));
    }
    let plan = p.finish().unwrap();
    let empty = |n: usize| (0..n).map(|_| Data::None).collect::<Vec<_>>();
    let store = |_| Store {
        points: empty(plan.nodes.len()),
        values: Vec::new(),
        publics: empty(plan.publics.len()),
        handed: Vec::new(),
        stars: Vec::new(),
    };
    let mut stores: Vec<Store> = (0..n).map(store).collect();
    for folds in &plan.folds {
        if let Some((mask, _)) = folds.last {
            wires.push((mask, random(folds.ring, 1, &mut s)));
        }
    }
    for (w, value) in &wires {
        let node = &plan.nodes[w.0];
        for (j, point) in share(&terms, node.ring, node.count, value, &mut s).into_iter().enumerate() {
            stores[j].points[w.0] = point;
        }
    }
    for (public, value) in &publics {
        stores.iter_mut().for_each(|st| st.publics[public.0] = copy(value));
    }
    World { terms, plan, stores, s }
}

/// For each ring, whether all tested wires are zero. lie names a ring, a level and a value that is kept off by one.
fn check(mut w: World, without: u64, lie: Option<(usize, usize, usize)>) -> Vec<bool> {
    let (plan, n) = (&w.plan, w.terms.n);
    let coins = |round: usize| hash::oracle("seed-engine/test-coins", &[&round.to_le_bytes()]);
    let mut weights: Vec<Stream> = (0..n).map(|_| coins(0)).collect();
    let mut out = Vec::new();
    for (ring, folds) in plan.folds.iter().enumerate() {
        let mut claims: Vec<Claim> =
            (0..n).map(|j| Claim::batch(plan, folds, &w.stores[j], &mut weights[j], without)).collect();
        for level in 0..folds.blocks.len() {
            let points: Vec<Data> =
                (0..n).map(|j| claims[j].values(plan, folds, &w.stores[j], level)).collect();
            let mut value = join(&w.terms, &points);
            if let Some((_, _, at)) = lie.filter(|l| (l.0, l.1) == (ring, level)) {
                spoil(&mut value, at);
            }
            let kept = plan.steps[folds.levels[level].0].out.unwrap();
            let fresh = share(&w.terms, folds.ring, 2 * folds.blocks[level] - 2, &value, &mut w.s);
            for (j, point) in fresh.into_iter().enumerate() {
                w.stores[j].points[kept.0] = point;
                assert!(claims[j].fold(plan, folds, &w.stores[j], level, &mut coins(level + 1)));
            }
        }
        if let Some((_, place)) = folds.last {
            let x = join(&w.terms, &claims.iter().map(|c| c.left()).collect::<Vec<_>>());
            let public = plan.steps[place.0].public.unwrap();
            w.stores.iter_mut().for_each(|st| st.publics[public.0] = copy(&x));
        }
        let points: Vec<Data> = (0..n).map(|j| claims[j].tested(plan, folds, &w.stores[j])).collect();
        let tested = join(&w.terms, &points);
        assert_eq!(tested.k().len() + tested.f().len(), folds.tested);
        out.push(tested.k().iter().all(|x| *x == K::ZERO) && tested.f().iter().all(|x| *x == F::ZERO));
    }
    out
}

const COUNTS: [usize; 4] = [1100, 130, 5, 3];
/// For each line, its lanes and its check ring.
const LINES: [(usize, usize); 9] =
    [(1100, 0), (1100, 0), (1100, 0), (130, 1), (130, 1), (5, 0), (5, 0), (3, 1), (3, 1)];

#[test]
fn true_rows_pass_and_one_false_row_fails_in_each_line() {
    for (n, f, folds) in
        [(3, 1, true), (5, 2, true), (17, 2, true), (4, 1, false), (7, 2, false), (16, 1, false)]
    {
        assert_eq!(check(world(n, f, folds, COUNTS, true, &[]), 0, None), [true, true]);
        for (line, (count, ring)) in LINES.into_iter().enumerate() {
            for lane in [0, count / 2, count - 1] {
                let got = check(world(n, f, folds, COUNTS, true, &[(line, lane)]), 0, None);
                assert_eq!(got, [ring != 0, ring != 1], "line {line}, lane {lane}");
            }
        }
    }
}

#[test]
fn short_and_uneven_vectors_fold() {
    for counts in [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 2], [64, 11, 0, 0], [5000, 12, 40, 0]]
    {
        assert!(check(world(5, 2, true, counts, true, &[]), 0, None).iter().all(|x| *x));
        assert!(!check(world(5, 2, true, counts, true, &[(0, 0)]), 0, None).iter().all(|x| *x));
    }
}

#[test]
fn long_vectors_keep_groups_whole_at_the_second_level() {
    for (n, count) in [(3, 33000), (5, 40001), (17, 37000)] {
        let w = world(n, 1, true, [count, 0, 70, 0], true, &[]);
        assert!(w.plan.folds[0].split);
        assert_eq!(check(w, 0, None), [true]);
        for wrong in [(0, count - 1), (2, 300), (4, 69)] {
            assert_eq!(check(world(n, 1, true, [count, 0, 70, 0], true, &[wrong]), 0, None), [false]);
        }
        assert_eq!(check(world(n, 1, true, [count, 0, 70, 0], true, &[]), 0, Some((0, 1, 13))), [false]);
    }
}

#[test]
fn rings_with_no_product_test_one_wire() {
    let w = world(5, 2, true, COUNTS, false, &[]);
    assert!(w.plan.folds.iter().all(|f| f.blocks.is_empty() && f.tested == 1));
    assert_eq!(check(w, 0, None), [true, true]);
    for (line, ring) in [0, 0, 1, 1, 0, 0, 1, 1].into_iter().enumerate() {
        assert_eq!(check(world(5, 2, true, COUNTS, false, &[(line, 1)]), 0, None), [ring != 0, ring != 1]);
    }
}

#[test]
fn a_false_value_of_a_level_fails() {
    let blocks: Vec<Vec<usize>> =
        world(3, 1, true, COUNTS, true, &[]).plan.folds.iter().map(|f| f.blocks.clone()).collect();
    for ring in 0..2 {
        for level in 0..blocks[ring].len() {
            for at in [0, 2 * blocks[ring][level] - 3] {
                let got = check(world(3, 1, true, COUNTS, true, &[]), 0, Some((ring, level, at)));
                assert_eq!(got, [ring != 0, ring != 1]);
            }
        }
    }
}

#[test]
fn rules_that_are_left_out_let_their_rows_pass() {
    for (line, dropped) in
        [(0, rule::KEPT_ROWS), (1, rule::OPEN_ROWS), (2, rule::CLAIMS), (3, rule::KEPT_ROWS)]
    {
        assert!(check(world(5, 2, true, COUNTS, true, &[(line, 7)]), dropped, None).iter().all(|x| *x));
    }
    // Two false rows at one lane of two groups cancel under equal weights.
    let wrong = [(0, 3), (1, 259)];
    assert_eq!(check(world(5, 2, true, COUNTS, true, &wrong), rule::ROW_WEIGHTS, None), [true, true]);
    assert_eq!(check(world(5, 2, true, COUNTS, true, &wrong), 0, None), [false, true]);
}

#[test]
fn a_coin_at_a_node_stops_the_fold() {
    let w = world(3, 1, true, COUNTS, true, &[]);
    let (plan, store, mut s) = (&w.plan, &w.stores[0], hash::oracle("seed-engine/test-coins", &[]));
    for m in 0..17 {
        let mut k = super::Side::<K>::batch(plan, &plan.folds[0], store, &mut s, 0);
        assert_eq!(k.fold(plan, store, false, &[K::ONE; 14], K::node(m)), m > 14);
        let mut f = super::Side::<F>::batch(plan, &plan.folds[1], store, &mut s, 0);
        assert_eq!(f.fold(plan, store, false, &[F::ZERO; 14], F::embed(m as u32)), m > 14);
        assert_eq!(super::Whole::is_node(&crate::fp::P::embed(m as u32)), m < 15);
        assert_eq!(super::Whole::is_node(&crate::prime::Six([m as u64, 0, 0, 0, 0, 0])), m < 15);
    }
}
