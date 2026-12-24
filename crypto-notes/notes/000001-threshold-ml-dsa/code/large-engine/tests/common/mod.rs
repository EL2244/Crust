//! A driver for batches, a dealer of lasting wires and a reader of values.
#![allow(dead_code)]
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use large_engine::Abort;
use large_engine::base::{Base, Bit, Data, Held, Planes, Q, Ring, Small, Wide, mask};
use large_engine::groups;
use large_engine::keys::{Keys, Request, Salt};
use large_engine::points::{self, Element, Terms};
use large_engine::program::{Form, Plan, Program, Shape, Star, To as Aim, Wire};
use large_engine::relay::Relay;
use large_engine::run::Run;
use large_engine::setup::{self, Setup};

/// The given points and the chosen values of one holder.
pub type Inputs = (Vec<Data>, Vec<Data>);

fn why(x: (usize, Silence<Abort>)) -> Abort {
    if let Silence::Aborted(e) = x.1 { e } else { Abort::Malformed }
}

/// Pair keys from a run on ML-KEM keys.
pub fn set_up(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    let ids: Vec<usize> = (0..terms.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
    m.begin(Phase::Keygen);
    let first = |j: usize, (), _: &[u8]| Setup::new(terms, j, &kems, &secret[j], &seeds.get("set-up", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(why)?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(terms, round, &sent))?;
        if round == setup::ROUNDS {
            return all(m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b)))
                .map_err(why);
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

/// Keys of three from a set-up on pair keys.
pub fn grouped(m: &mut Meter, keys: &[Keys], seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    let (terms, ids): (_, Vec<usize>) = (keys[0].terms(), (0..keys.len()).collect());
    m.begin(Phase::Keygen);
    let first = |j: usize, (), _: &[u8]| groups::Setup::new(&keys[j], &seeds.get("groups", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(why)?.into_iter().unzip();
        let replies = m.coordinator(|| groups::relay(&terms, round, &sent))?;
        if round == groups::ROUNDS {
            return all(m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b)))
                .map_err(why);
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

/// A small program with each kind of place but no gate on Wide, its inputs, and the wires that holds reads.
pub fn mixed(t: &Terms, groups: bool, seeds: Seeds) -> (Plan, Vec<Inputs>, [Wire; 14]) {
    let (mut p, product) = (Program::new(t), |a, b| Form { products: vec![(a, b)], ..Form::default() });
    if groups {
        p.on_groups();
    }
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 8));
    let gate = p.keep(product(a, b));
    let (small, wide) = (p.lift(Ring::Small, 9, Some(product(gate, b)), 8), p.lift(Ring::Wide, 64, None, 8));
    let (scaled, whole) = (p.weighed(small, 256), wide.factors().unwrap());
    let lifted = p.keep(product(scaled.0, scaled.1));
    let number = p.keep_values(product(whole.0, whole.1), Aim::Slots);
    let (long, key) = (
        p.pick(lifted, (0..256).map(|i| (i % 8, i % 3 == 0)).collect()),
        p.given(Ring::Small, Shape::Equal, 256),
    );
    let u = p.keep_values(
        Form { star: Some(Star { x: long, s: key, period: 256, runs: 1 }), ..Form::default() },
        Aim::Rows,
    );
    let [x, s] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 128));
    let plain = p
        .keep_values(Form { star: Some(Star { x, s, period: 128, runs: 1 }), ..Form::default() }, Aim::Plain);
    let q = p.chosen(Ring::Q, Shape::Equal, 12, 4);
    let (same, square) = (p.keep_values(product(q, q), Aim::Same(Shape::Equal)), p.keep(product(q, q)));
    p.source(Ring::Wide, Shape::OneTrace, 2);
    let secret = |name, j| vec![seeds.get::<256>(name, j, 0).iter().map(|x| *x as u64).collect::<Vec<_>>()];
    let own = |j| vec![planes::<Q>(&[secret("chosen", j)[0][..12].to_vec()])];
    let inputs =
        share::<Small>(t, &secret("key", 0), 1).into_iter().enumerate().map(|(j, x)| (vec![x], own(j)));
    let wires = [a, b, gate, lifted, wide.bit, number, key, u, x, s, plain, q, same, square];
    (p.finish().unwrap(), inputs.collect(), wires)
}

/// A small program with wide wires, which takes no input.
pub fn wide(t: &Terms) -> (Plan, Vec<Inputs>) {
    let (mut p, linear) = (Program::new(t), |x| Form { linear: Some(x), ..Form::default() });
    for (ring, to) in
        [(Ring::Small, Aim::Coordinates(8)), (Ring::Wide, Aim::Coordinates(1)), (Ring::Bit, Aim::Packed)]
    {
        let x = p.source(ring, Shape::Lanes, 8);
        p.keep_values(linear(x), to);
    }
    let x = p.source(Ring::Wide, Shape::OnePlain, 8);
    p.keep_values(linear(x), Aim::Level);
    p.source(Ring::Huge, Shape::Whole, 3);
    (p.finish().unwrap(), (0..t.n).map(|_| (vec![], vec![])).collect())
}

/// A program by values on one slot among all holders but the first, with a load, gates and a lift, and its keys.
pub fn by_values(keys: &[Keys]) -> (Vec<Keys>, Plan, Vec<Inputs>) {
    let members: Vec<_> = (1..keys.len()).collect();
    let t = keys[0].terms().among(&members, 1);
    let (mut p, product) = (Program::new(&t), |x, y| Form { products: vec![(x, y)], ..Form::default() });
    p.by_values();
    let x = p.source(Ring::Small, Shape::OneLanes, 5);
    p.keep_values(Form { linear: Some(x), ..Form::default() }, Aim::Load);
    let [a, b] = [0, 1].map(|_| p.source(Ring::Bit, Shape::Lanes, 70));
    let gate = p.keep(product(a, b));
    let lift = p.lift(Ring::Small, 17, Some(product(gate, a)), 70).factors().unwrap();
    p.keep(product(lift.0, lift.1));
    let these = members.iter().map(|j| keys[*j].among(&t).unwrap()).collect();
    (these, p.finish().unwrap(), (0..t.n).map(|_| (vec![], vec![])).collect())
}

/// One whose ring modulo 2^64 holds masks only.
pub fn masks(t: &Terms) -> (Plan, Vec<Inputs>) {
    let mut p = Program::new(t);
    for (shape, to) in [(Shape::Lanes, Aim::Coordinates(8)), (Shape::OnePlain, Aim::Level)] {
        let x = p.source(Ring::Small, shape, 8);
        p.keep_values(Form { linear: Some(x), ..Form::default() }, to);
    }
    (p.finish().unwrap(), (0..t.n).map(|_| (vec![], vec![])).collect())
}

/// Whether all outputs of mixed are true.
pub fn holds(t: &Terms, runs: &[Run], w: &[Wire; 14]) -> bool {
    let [a, b, gate, bit, x, s] = [0, 1, 2, 4, 8, 9].map(|i| values::<Bit>(t, runs, w[i], false));
    let [lifted, key] = [3, 6].map(|i| values::<Small>(t, runs, w[i], false));
    let (number, u) = (values::<Wide>(t, runs, w[5], true), values::<Small>(t, runs, w[7], true));
    let (plain, [q, same, square]) =
        (values::<Bit>(t, runs, w[10], true), [11, 12, 13].map(|i| values::<Q>(t, runs, w[i], false)));
    let long = |v: usize, i: usize| lifted[v][i % 8] as i64 * if i.is_multiple_of(3) { -1 } else { 1 };
    let star = |v, k| {
        (0..256)
            .map(|i| long(v, (i + k) % 256) * key[0][i] as i64 * if i + k < 256 { 1 } else { -1 })
            .sum::<i64>()
    };
    (0..a.len()).all(|v| {
        (0..8).all(|i| gate[v][i] == a[v][i] & b[v][i] && lifted[v][i] == 256 * gate[v][i])
            && (0..8).all(|i| number[v % 4][v / 4 * 8 + i] == bit[v][i])
            && (0..256).all(|k| u[k % 4][64 * v + k / 4] == star(v, k) as u64 & mask(17))
            && (0..128)
                .all(|k| plain[0][128 * v + k] == (0..128).fold(0, |y, i| y ^ x[v][(i + k) % 128] & s[v][i]))
    }) && same == square
        && (0..12).all(|i| square[1][i] == Q::mul(q[0][i], q[0][i]))
}

/// A change of the replies of a round.
pub type Bend = Box<dyn FnMut(usize, &mut Vec<Vec<u8>>)>;

/// What a test changes in a batch.
#[derive(Default)]
pub struct Play {
    /// The rules that all leave out.
    #[cfg(feature = "lab")]
    pub without: u64,
    /// A lie on values.
    #[cfg(feature = "lab")]
    pub lie: Option<large_engine::relay::Lie>,
    /// A change of the replies of a round.
    pub bend: Option<Bend>,
}

/// Plays a batch to its end. It gives each holder's run if it passed, or the first refusal before the last round.
pub fn batch(
    m: &mut Meter,
    keys: &[Keys],
    plan: &Plan,
    inputs: Vec<Inputs>,
    seeds: Seeds,
    mut play: Play,
) -> Result<Vec<Result<Run, Abort>>, Abort> {
    let (ids, kid): (Vec<usize>, _) = ((0..keys.len()).collect(), [3; 64]);
    m.begin(Phase::Offline);
    let salt = |j: usize, x: Inputs, _: &[u8]| {
        let salt = Salt::draw(&keys[j], &kid, &seeds.get("salt", j, 0));
        Ok((salt.bytes().to_vec(), (salt, x))).map(|x: (Vec<u8>, _)| (x.1, x.0))
    };
    let (states, salts): (Vec<_>, Vec<_>) =
        all(m.round_by_value(&ids, inputs, To::All(&[]), salt)).map_err(why)?.into_iter().unzip();
    let salts =
        salts.iter().map(|x| x[..].try_into().map_err(|_| Abort::Malformed)).collect::<Result<_, _>>()?;
    let request = Request { kid, setup: keys[0].name(), body: vec![1], salts };
    let start = |j: usize, (salt, x): (Salt, Inputs), b: &[u8]| {
        let request = Request::decode(b, ids.len())?;
        #[cfg(feature = "lab")]
        return Run::start_without(
            &keys[j],
            plan.clone(),
            (&request, salt),
            x,
            &seeds.get("own", j, 0),
            play.without,
        );
        #[cfg(not(feature = "lab"))]
        Run::start(&keys[j], plan.clone(), &request, salt, x, &seeds.get("own", j, 0))
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) =
        all(m.round_by_value(&ids, states, To::All(&request.encode()), start))
            .map_err(why)?
            .into_iter()
            .unzip();
    let mut relay = m.coordinator(|| Relay::new(plan.clone(), &request))?;
    #[cfg(feature = "lab")]
    {
        relay = relay.without(play.without);
        relay.lie = play.lie;
    }
    for r in 1.. {
        let mut replies = m.coordinator(|| relay.round(&sent))?;
        play.bend.iter_mut().for_each(|bend| bend(r, &mut replies));
        let step = |j: usize, run: &mut Run, b: &[u8]| run.step(&keys[j], b, &seeds.get("note", j, 0));
        if relay.ended() {
            let ends = m.deliver(&ids, &mut runs, To::Each(&replies), step);
            let end =
                |(run, end): (Run, Result<Option<Vec<u8>>, _>)| end.map(|_| run).map_err(|e| why((0, e)));
            let out: Vec<_> = runs.into_iter().zip(ends).map(end).collect();
            assert!(
                out.iter().flatten().all(|run| run.digest() == Ok(relay.digest()))
                    || harness::hostile::altered().is_some()
            );
            return Ok(out);
        }
        sent = all(m.round(&ids, &mut runs, To::Each(&replies), |j, run, b| Ok(step(j, run, b)?.unwrap())))
            .map_err(why)?;
    }
    unreachable!()
}

/// The same with no change, where all pass.
pub fn honest(m: &mut Meter, keys: &[Keys], plan: &Plan, inputs: Vec<Inputs>, seeds: Seeds) -> Vec<Run> {
    batch(m, keys, plan, inputs, seeds, Play::default()).unwrap().into_iter().map(|x| x.unwrap()).collect()
}

fn holders<B: Held>(t: &Terms, range: std::ops::Range<usize>) -> Vec<Element> {
    range.map(|j| t.point::<B>(j)).collect()
}

/// The elements in the first slots, from the points of all holders. It tests that these fit the degree.
pub fn slots<B: Held>(t: &Terms, runs: &[Run], w: Wire, single: bool) -> Planes<B> {
    let (each, degree) = (B::RING.planes(), if single { t.f } else { t.degree() });
    let all: Vec<_> = runs.iter().map(|run| B::view(run.output(w).unwrap()).unwrap()).collect();
    let mut first = Planes::<B>::new((degree + 1) * each, all[0].count);
    first.data = all[..degree + 1].iter().flat_map(|x| x.data.clone()).collect();
    let mut at = holders::<B>(t, degree + 1..t.n);
    at.extend((0..if single { 1 } else { t.slots }).map(|s| t.slot::<B>(s)));
    let rest = points::expand::<B>(&points::lagrange::<B>(&holders::<B>(t, 0..degree + 1), &at), degree + 1);
    let (rest, others) = (rest.times(&first), (t.n - degree - 1) * each);
    for k in 0..others {
        let (a, b) = (rest.plane(k), all[degree + 1 + k / each].plane(k % each));
        assert!(
            (0..first.count).all(|i| (B::get(a, i) ^ B::get(b, i)) & mask(B::RING.bits()) == 0),
            "no fit"
        );
    }
    rest.rows(others, rest.planes - others)
}

/// The values, by value and then by lane. It tests that the slots lie in the image of in.
pub fn values<B: Held>(t: &Terms, runs: &[Run], w: Wire, single: bool) -> Vec<Vec<u64>> {
    let (x, each, lanes, low) =
        (slots::<B>(t, runs, w, single), B::RING.planes(), B::RING.lanes(), mask(B::RING.bits()));
    let dot = |v: usize, i: usize| {
        let row = points::lane_out::<B>(v % lanes);
        (0..each).fold(0, |s, c| B::add(s, B::mul(row[c], B::get(x.plane(v / lanes * each + c), i)))) & low
    };
    let out: Vec<Vec<u64>> =
        (0..x.planes / each * lanes).map(|v| (0..x.count).map(|i| dot(v, i)).collect()).collect();
    for k in 0..x.planes * x.count {
        let (p, i) = (k / x.count, k % x.count);
        let term = |b: usize| B::mul(points::lane_in::<B>(b)[p % each], out[p / each * lanes + b][i]);
        let back = (0..lanes).fold(0, |s, b| B::add(s, term(b)));
        assert!((back ^ B::get(x.plane(p), i)) & low == 0, "off the domain");
    }
    out
}

/// Points of packed wires with these values, by value and then by lane. One value stands in all slots and lanes.
pub fn share<B: Held>(t: &Terms, values: &[Vec<u64>], seed: u8) -> Vec<Data> {
    let (each, lanes, count) = (B::RING.planes(), B::RING.lanes(), values[0].len());
    let (mut x, mut s) = (
        Planes::<B>::new((t.slots + t.f) * each, count),
        large_engine::hash::oracle("large-engine/test", &[&[seed]]),
    );
    for k in 0..x.planes {
        if k >= t.slots * each {
            B::draw(&mut s, x.plane_mut(k), count, B::RING.bits());
        }
        for (b, i) in (0..lanes * count).map(|i| (i / count, i % count)).filter(|_| k < t.slots * each) {
            let value = values[(k / each * lanes + b) % values.len()][i];
            B::put(x.plane_mut(k), i, B::mul(points::lane_in::<B>(b)[k % each], value));
        }
    }
    let nodes: Vec<_> = (0..t.slots).map(|s| t.slot::<B>(s)).chain(holders::<B>(t, 0..t.f)).collect();
    let rest = points::expand::<B>(&points::lagrange::<B>(&nodes, &holders::<B>(t, t.f..t.n)), nodes.len())
        .times(&x);
    let one =
        |j| if j < t.f { x.rows((t.slots + j) * each, each) } else { rest.rows((j - t.f) * each, each) };
    (0..t.n).map(|j| B::hold(one(j))).collect()
}

/// Values as planes.
pub fn planes<B: Held>(values: &[Vec<u64>]) -> Data {
    let mut out = Planes::<B>::new(values.len(), values[0].len());
    for v in 0..values.len() {
        (0..out.count).for_each(|i| B::put(out.plane_mut(v), i, values[v][i]));
    }
    B::hold(out)
}
