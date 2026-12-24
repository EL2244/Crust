//! Tests of what the proof takes for granted about a party's draws: each is the draw that the specification names, each
//! sent value moves with the draws that must hide it, and no stream, secret or public element serves twice.
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use moulin_core::hash::watch::{Call, calls};

use super::super::super::stated::{CAPS, LG, PM, YM_1};
use super::super::*;
use crate::coins::Coins;
use crate::engine::relations::cut_form;
use crate::engine::sample::{big, near, residues_of, uniform};
use crate::engine::tests::fifths;
use crate::field::P;
use crate::gather::Gather;
use crate::parties::Parties;
use crate::prep::Prep;
use crate::program::Wire;
use crate::ring::FIELD;
use crate::task::Kind;
use crate::testing::{channels, sum, tape};
use crate::wire::read_long;

const STEPS: [Step; 5] = [Step::Upload, Step::JointKey, Step::Multiply, Step::Commit, Step::Respond];

/// A session of honest parties on tapes with this name.
struct Session {
    name: &'static str,
    layout: Layout,
    crs: Crs,
    /// The replies to the steps, what the coordinator opened and handed out, and the programs after one opening.
    replies: Vec<Landed>,
    handed: Vec<Vec<Fp>>,
    programs: Vec<Program>,
    sent: Vec<Sent>,
}

/// What one party sent in each step, its shares of the ciphertexts and of the pairs, and its phases.
#[derive(Default)]
struct Sent {
    fields: Vec<Data>,
    shares: [Vec<Fp>; 2],
    phases: Vec<i64>,
}

fn toss(number: u16) -> Coin {
    Coin::on([7; 64], number, [number as u8; 64])
}

/// A batch has a seed for the escrow's matrices, and a key generation has none.
fn seed(layout: &Layout) -> Option<[u8; 64]> {
    (layout.attempts > 0).then_some([5; 64])
}

impl Session {
    fn draws(&self, place: usize, step: Step) -> Draws {
        Draws::fresh(tape(&format!("{} {step:?} {place}", self.name)))
    }

    /// Step number s at one party, on the reply to the step before.
    fn step(
        &self,
        s: usize,
        parties: usize,
        place: usize,
        engine: &mut Option<Lattice>,
        out: &mut Sent,
        pad: &KeyPad,
    ) {
        let (crs, draws) = (&self.crs, self.draws(place, STEPS[s]));
        if s == 0 {
            let signers = Vec::from_iter(1..=parties as u8);
            let setting =
                Setting { seed: seed(&self.layout), layout: self.layout.clone(), parties: signers, place };
            let (started, fields, shares) = Lattice::upload(crs, setting, draws);
            (out.shares[0], out.phases) = (shares.to_vec(), started.phases.to_vec());
            *engine = Some(started);
            return out.fields.push(fields);
        }
        let (engine, reply) = (engine.as_mut().unwrap(), &self.replies[s - 1]);
        out.fields.push(match STEPS[s] {
            Step::JointKey => engine.joint_key(reply, 0, draws, pad),
            Step::Multiply => {
                let (fields, shares) = engine.multiply(crs, reply, 0, &toss(1), draws).unwrap();
                out.shares[1] = shares.to_vec();
                fields
            }
            Step::Commit => {
                engine.projected(reply, 0).unwrap();
                engine.commit(crs, &toss(2), &self.programs[place], draws).unwrap()
            }
            _ => engine.respond(reply, 0, &toss(3)).unwrap(),
        });
    }

    /// The programs take their products, and open two fresh values and one product of each of the first three pairs.
    fn open(&mut self, parties: usize) {
        for place in 0..parties {
            let (layout, own) = (&self.layout, &self.sent[place].shares);
            let (mut program, mut products) =
                (Program::new(layout, own[0].clone().into(), place == 0), own[1].clone());
            let held =
                layout.held(place, parties).into_iter().flatten().map(|at| at - layout.products().start);
            held.zip(&self.handed[1 + place]).for_each(|(at, &x)| products[at] = products[at] + x);
            program.take_products(&products, &self.handed[0]);
            let first = layout.products().start;
            let wires =
                program.list(&[3, N + 4, first + 9, first + N + 1, first + 2 * N + 150].map(Wire::slot));
            program.open(wires);
            self.programs.push(program);
        }
        let opened = sum(&Vec::from_iter(self.programs.iter().map(|p| p.pending().to_vec())));
        self.programs.iter_mut().for_each(|p| p.receive(&opened));
    }

    /// A whole session, which passes the final check.
    fn new(name: &'static str, layout: Layout, parties: usize) -> Self {
        let (mut crs, signers) = (Crs::new(), Vec::from_iter(1..=parties as u8));
        crs.expand_for(seed(&layout), &signers, &layout);
        let (replies, handed, programs, sent) = Default::default();
        let mut session = Self { name, layout, crs, replies, handed, programs, sent };
        let mut states = Vec::from_iter((0..parties).map(|_| (None, Sent::default())));
        for s in 0..STEPS.len() {
            let all = Parties { kind: Kind::KeyGen, signers: signers.clone(), new: 0 };
            let mut gather = Gather::new(Lattice::fields(STEPS[s], &session.layout, parties), all);
            for (place, (engine, out)) in states.iter_mut().enumerate() {
                session.step(s, parties, place, engine, out, &KeyPad::zero());
                gather.take(place, &out.fields[s].concat()).unwrap();
            }
            let handed = Prep::<Lattice>::on_any(&session.layout).hand_out(parties, gather.products());
            session.replies.push(gather.close(handed.clone()).0);
            if STEPS[s] == Step::Multiply {
                let shares = |(_, out): &(_, Sent)| Sent { shares: out.shares.clone(), ..Sent::default() };
                (session.handed, session.sent) = (handed, states.iter().map(shares).collect());
                session.open(parties);
            }
        }
        let checked = |(engine, out): (Option<Lattice>, Sent)| {
            engine.unwrap().check(&session.crs, &session.replies[4], 0).unwrap();
            out
        };
        session.sent = states.into_iter().map(checked).collect();
        session
    }

    /// One party again, on the same replies.
    fn replay(&self, place: usize, pad: &KeyPad) -> Sent {
        let (parties, mut engine, mut out) = (self.sent.len(), None, Sent::default());
        (0..STEPS.len()).for_each(|s| self.step(s, parties, place, &mut engine, &mut out, pad));
        out
    }
}

/// A batch's layout of three ciphertexts and three pairs, with some opened slots.
fn small_layout() -> Layout {
    Layout::new(3, &[[0, 1], [1, 2], [2, 2]], &[(2, 5..100), (2, 200..300)], 3, 4)
}

/// The distributions of the specification's Table 3. A chain has its count of draws and the multiple of its last
/// weight, whole or in fifths, and an interval the factor and the power of two of its half-width.
#[derive(Clone, Copy)]
enum Law {
    Small,
    Chain(usize, u64),
    Fifths((usize, u64)),
    Interval(u64, u32),
    Uniform,
    UniformQ,
}

impl Law {
    fn draw(self, draws: &Draws, name: &str, number: usize, count: usize) -> Vec<I192> {
        match self {
            Law::Small => small(draws, name, number, count).iter().map(|&x| I192::from_i64(x)).collect(),
            Law::Chain(n, k) => big(draws, name, number, Chain::times(n, k), count).to_vec(),
            Law::Fifths(stated) => big(draws, name, number, fifths(stated), count).to_vec(),
            Law::Interval(x, k) => {
                let range = Interval { size: I192::pow2(k).mul_u64(x), margin: I192::ZERO };
                interval(draws, name, number, range, count).to_vec()
            }
            Law::Uniform => {
                uniform(draws, name, number, count).iter().map(|x| I192([x.value(), 0, 0])).collect()
            }
            Law::UniformQ => {
                let values = residues(draws, name, number, Modulus::Q1, count);
                (0..count).map(|i| values.centred(i)).collect()
            }
        }
    }

    /// The root of the mean square.
    fn deviation(self) -> f64 {
        let mut weights = vec![1.0f64, 6.0];
        (2..51).for_each(|i| weights.push(7.0 * weights[i - 1] - weights[i - 2]));
        match self {
            Law::Small => 4.2,
            Law::Chain(n, k) => Law::Fifths((n, 5 * k)).deviation(),
            Law::Fifths((n, k)) => {
                let last = k as f64 / 5.0 * weights[n - 1];
                13.2 * (weights[..n].iter().map(|w| w * w).sum::<f64>() + last * last).sqrt()
            }
            Law::Interval(x, k) => x as f64 * 2f64.powi(k as i32) / 3f64.sqrt(),
            Law::Uniform => P as f64 / 3f64.sqrt(),
            Law::UniformQ => real(Modulus::Q1.value()) / 12f64.sqrt(),
        }
    }
}

fn real(x: I192) -> f64 {
    x.0[2] as i64 as f64 * 2f64.powi(128) + x.0[1] as f64 * 2f64.powi(64) + x.0[0] as f64
}

fn size(x: I192) -> f64 {
    if x.sign() == 0 { real(x) } else { real(x.negate()) }
}

/// Table 3 on a layout: step, name, number, distribution and count.
fn table(layout: &Layout) -> Vec<(Step, &'static str, usize, Law, usize)> {
    let secrets = [("rk", 6_144), ("sk", N), ("uk", N), ("ck", N), ("cn", 5_376)];
    let errors = [("e2", 6_144), ("e3", 2 * N), ("e4", N), ("e5", 5_376)];
    let mut rows = Vec::new();
    for (name, count) in secrets.into_iter().chain(errors) {
        rows.push((Step::Upload, name, 0, Law::Small, count));
        rows.push((Step::Commit, name, 1, Law::Chain(3, 0), count));
    }
    rows.extend(["e0", "e1"].map(|name| (Step::Upload, name, 0, Law::Small, N)));
    rows.extend((0..layout.ciphertexts()).map(|j| (Step::Upload, "nz", j, Law::Chain(16, 3), N)));
    let ym = [Law::Fifths(YM_1), Law::Chain(5, 3), Law::Chain(6, 0)];
    rows.extend((0..3).map(|i| (Step::Upload, "ym", i, ym[i], 256)));
    rows.push((Step::Upload, "gm", 0, Law::UniformQ, 36 * BASE));
    rows.push((Step::Upload, "lane-interval", 0, Law::Interval(9, 152), 24));
    rows.push((Step::Upload, "lane", 0, Law::Fifths(LG), 24));
    for name in ["lk", "fk"] {
        rows.push((Step::JointKey, name, 0, Law::Chain(13, 3), N));
        rows.push((Step::Commit, name, 1, Law::Interval(3, 47), N));
        rows.push((Step::Commit, name, 2, Law::Chain(15, 2), N));
    }
    rows.extend((0..layout.pairs()).map(|p| (Step::Multiply, "hm", p, Law::Uniform, N)));
    rows.extend((0..layout.pairs()).map(|p| (Step::Multiply, "pm", p, Law::Fifths(PM), N)));
    rows
}

/// The name and the number of a stream of draws.
fn stream_of(call: &Call) -> Option<(String, usize)> {
    let [_, name, number] = &call.parts[..] else { return None };
    let index = u16::from_le_bytes(number[..].try_into().ok()?) as usize;
    (call.label == crate::labels::DRAW && !call.prf).then(|| (String::from_utf8_lossy(name).into(), index))
}

/// All that a party sends or holds in shares, by name, as residues.
fn named(layout: &Layout, parties: usize, sent: &Sent) -> BTreeMap<String, Residues> {
    let (mut out, c) = (BTreeMap::new(), layout.ciphertexts());
    let whole = |form: Vector, bytes: &[u8]| {
        Residues::of_wide(Modulus::Q1, &Vec::from_iter(read_long(form, bytes).iter().map(|&x| x as i128)))
    };
    let shares = |x: &[Fp]| Residues::of(Modulus::Q1, &Vec::from_iter(x.iter().map(|x| x.value() as i64)));
    let [upload, key, multiply, commit, respond] = &sent.fields[..] else { panic!("five steps") };
    let mut put = |name: String, values| assert!(out.insert(name, values).is_none());
    for (i, name) in ["Ua", "Ub", "Ca", "Cb"].into_iter().enumerate() {
        put(
            name.into(),
            Residues::read(Modulus::Q3, LENGTHS[i], &upload[if i == 0 { 0 } else { c + 2 + i }]),
        );
        put(format!("move {name}"), Residues::read(Modulus::Q3, LENGTHS[i], &commit[36 + i]));
    }
    for j in 0..c {
        put(format!("ct {j}"), Residues::read(Modulus::Rest, N, &upload[1 + j]));
        put(format!("shares {j}"), shares(&sent.shares[0][N * j..N * (j + 1)]));
    }
    put("Ka".into(), Residues::read(Modulus::Q2, N, &upload[c + 1]));
    put("Kb".into(), Residues::read(Modulus::Q2, N, &upload[c + 2]));
    put("Cm".into(), Residues::read(Modulus::Q1, 42 * BASE, &upload[c + 6]));
    put("Ko".into(), uncut(41, cut_form(41), &key[0]));
    put("move Ko".into(), uncut(47, cut_form(47), &commit[40]));
    let form = multiply::form(parties);
    for p in 0..layout.pairs() {
        put(format!("product {p}"), whole(form, &multiply[0][form.len() * p..form.len() * (p + 1)]));
        put(format!("held {p}"), shares(&sent.shares[1][N * p..N * (p + 1)]));
    }
    (0..3).for_each(|i| put(format!("pr {i}"), whole(project::form(i), &multiply[1 + i])));
    for i in 0..36 {
        put(format!("claim {i}"), Residues::read(claim_modulus(i), BASE, &commit[i]));
        put(format!("move {i}"), Residues::read(claim_modulus(i), BASE, &commit[41 + i]));
    }
    put("answer rk".into(), whole(Vector::integers(LENGTHS[0], 14), &respond[0]));
    put("answer ck".into(), whole(Vector::integers(N, 14), &respond[1]));
    out
}

/// How a field moves: at nearly all places, or by these values at these places, up to the rounding of a cut.
enum Move {
    All,
    By(Vec<(usize, I192)>),
    Cut(Vec<I192>, u32),
}

/// The masks lm of the lanes, which join to 0 mod P in base 45.
fn lanes(iv: &[I192], tail: &[I192]) -> Vec<I192> {
    let mut lm = Vec::from_iter(iv.iter().zip(tail).map(|(a, b)| a.add(*b)));
    for lane in lm.chunks_mut(8) {
        let rest =
            lane[1..].iter().rev().fold(Fp::ZERO, |x, &y| (x + Fp::reduce(FIELD.of_big(y))) * Fp::reduce(45));
        lane[0] = near(lane[0], -rest);
    }
    lm
}

/// The fields that must move, by sections 4 and 6, if this draw of a party changes from old to new.
fn due(
    session: &Session,
    place: usize,
    name: &str,
    number: usize,
    [old, new]: [&[I192]; 2],
) -> Vec<(String, Move)> {
    let delta = Vec::from_iter(new.iter().zip(old).map(|(a, b)| a.sub(*b)));
    let (upsilon, theta) = (I192::pow2(54).mul_u64(29), I192::pow2(40));
    let times = |by: I192| Vec::from_iter(delta.iter().map(|x| by.mul_i128(x.low_i128())));
    let from = |first: usize, values: &[I192]| Move::By((first..).zip(values.iter().copied()).collect());
    // Component k of an element has its coefficients at 16 i + k.
    let packed = |first: usize| {
        from(
            first,
            &Vec::from_iter((0..N).map(|i| theta.mul_i64(delta[16 * (i % 1_024) + i / 1_024].low_i64()))),
        )
    };
    let answer = |degree| {
        let moved =
            Challenge::new(&toss(3)).times(&Vec::from_iter(delta.iter().map(|x| x.low_i64())), degree);
        from(0, &Vec::from_iter(moved.iter().map(|&x| I192::from_i64(x))))
    };
    let all = |names: &[&str]| Vec::from_iter(names.iter().map(|name| (name.to_string(), Move::All)));
    let run =
        |kind: &str, range: Range<usize>| Vec::from_iter(range.map(|i| (format!("{kind} {i}"), Move::All)));
    let one = |name: &str, how: Move| vec![(name.to_string(), how)];
    let field = |name: &str| ["Ka", "Kb", "Ua", "Ub", "Ca", "Cb"]["e0e1e2e3e4e5".find(name).unwrap() / 2];
    let parts = match (name, number) {
        ("sk", 0) => vec![
            run("ct", 0..3),
            run("shares", 0..3),
            run("product", 0..3),
            all(&["Ka", "Ko", "pr 0", "pr 1"]),
            run("claim", 0..8),
            run("claim", 12..36),
            one("Kb", from(0, &times(upsilon))),
            one("Ub", packed(0)),
        ],
        ("uk", 0) => vec![all(&["Kb", "Ko", "pr 1"]), run("claim", 4..8), one("Ub", packed(N))],
        ("rk", 0) => vec![all(&["Ua", "Ub", "pr 2"]), run("claim", 8..12), one("answer rk", answer(ESCROW))],
        ("ck", 0) => vec![all(&["Ca", "Cb", "Cm"]), one("answer ck", answer(N))],
        ("cn", 0) => vec![one("Cb", from(0, &times(theta))), one("Cm", from(0, &delta))],
        ("e0" | "e1", 0) => vec![one(field(name), from(0, &delta)), all(&["pr 1"]), run("claim", 4..8)],
        ("e2" | "e3", 0) => vec![one(field(name), from(0, &delta)), all(&["pr 2"]), run("claim", 8..12)],
        ("e4" | "e5", 0) => vec![one(field(name), from(0, &delta))],
        ("nz", j) => {
            // The ciphertext over prime 0 moves by the change of the quotient.
            let (first, phases) = (PRIMES[0], &session.sent[place].phases[N * j..N * (j + 1)]);
            let quotient = |i: usize| {
                let (rest, by) = (old[i].low_i64() - phases[i], delta[i].low_i64());
                assert!(2 * rest.unsigned_abs() < first.value, "the phase is the noise less a residue");
                I192::from_i64((rest + by - first.centre(first.of(rest + by))) / first.value as i64)
            };
            let moved = from(0, &Vec::from_iter((0..N).map(quotient)));
            vec![one(&format!("ct {j}"), moved), run("shares", j..j + 1), all(&["pr 0"]), run("claim", 0..4)]
        }
        ("ym", i) => vec![
            one("Cm", from(256 * i, &delta)),
            one(&format!("pr {i}"), from(0, &delta)),
            run("claim", 4 * i..4 * i + 4),
        ],
        ("gm", _) => {
            let rest =
                Vec::from_iter((0..delta.len()).map(|i| if i % BASE == 0 { I192::ZERO } else { delta[i] }));
            let claims = (0..36).map(|c| (format!("claim {c}"), from(0, &rest[BASE * c..BASE * (c + 1)])));
            vec![one("Cm", from(768, &rest)), claims.collect()]
        }
        ("lane-interval" | "lane", _) => {
            let draws = session.draws(place, Step::Upload);
            let [before, after] = [old, new].map(|own| match name {
                "lane" => lanes(&Law::Interval(9, 152).draw(&draws, "lane-interval", 0, 24), own),
                _ => lanes(own, &Law::Fifths(LG).draw(&draws, "lane", 0, 24)),
            });
            let by = |c: usize| after[c].sub(before[c]);
            let claims = (0..24).map(|c| (format!("claim {}", 12 + c), from(0, &[by(c)])));
            vec![one("Cm", Move::By((0..24).map(|c| (BASE * (18 + c), by(c))).collect())), claims.collect()]
        }
        ("lk", 0) => {
            vec![one("Ko", Move::Cut(times(upsilon), 41)), run("product", 0..3), run("claim", 12..36)]
        }
        ("fk", 0) => vec![one("Ko", Move::Cut(delta.clone(), 41))],
        ("hm", p) => vec![run("product", p..p + 1), run("held", p..p + 1)],
        // A product mask moves the sent bits with a chance near 2^-37 a place. The test of multiply::mask reads it.
        ("pm", _) => vec![],
        ("sk", _) => vec![one("move Ub", packed(0)), all(&["move Ko"]), run("move", 0..36)],
        ("uk", _) => vec![one("move Ub", packed(N)), all(&["move Ko"]), run("move", 4..12)],
        ("rk", _) => {
            vec![all(&["move Ua", "move Ub"]), run("move", 8..12), one("answer rk", from(0, &delta))]
        }
        ("ck", _) => {
            vec![all(&["move Ca", "move Cb"]), run("move", 0..36), one("answer ck", from(0, &delta))]
        }
        ("cn", _) => vec![one("move Cb", from(0, &times(theta))), run("move", 0..36)],
        ("lk", _) => vec![one("move Ko", Move::Cut(times(upsilon), 47)), run("move", 12..36)],
        ("fk", _) => vec![one("move Ko", Move::Cut(delta.clone(), 47))],
        _ => vec![one(&format!("move {}", field(name)), from(0, &delta))],
    };
    parts.into_iter().flatten().collect()
}

/// Whether a field moved from old to new in this way.
fn moved(old: &Residues, new: &Residues, how: &Move) -> bool {
    let mut step = new.clone();
    step.sub(old);
    let less = |values: &mut dyn Iterator<Item = (usize, I192)>| {
        let (mut due, mut rest) = (Residues::zero(step.modulus, step.len), step.clone());
        for (i, x) in values {
            (due.modulus.first()..due.modulus.end()).for_each(|g| due.row_mut(g)[i] = PRIMES[g].of_big(x));
        }
        rest.sub(&due);
        rest
    };
    match how {
        Move::All => (0..step.len).filter(|&i| step.lift(i) == I192::ZERO).count() <= step.len / 32,
        Move::By(values) => less(&mut values.iter().copied()).same(&Residues::zero(step.modulus, step.len)),
        Move::Cut(values, bits) => {
            // The rest is a rounding error, which does not lean against the due move.
            let rest = less(&mut values.iter().copied().enumerate());
            let signed = |i: usize| {
                size(rest.centred(i)) * if rest.centred(i).sign() == values[i].sign() { 1.0 } else { -1.0 }
            };
            (0..N).all(|i| rest.centred(i).above(I192::pow2(*bits)) == 0)
                && (0..N).map(signed).sum::<f64>().abs() < 0.15 * values.iter().map(|&x| size(x)).sum::<f64>()
        }
    }
}

/// The fields that moved in another way than due, or that moved with no cause.
fn faults(
    old: &BTreeMap<String, Residues>,
    new: &BTreeMap<String, Residues>,
    due: Vec<(String, Move)>,
) -> Vec<String> {
    let due = BTreeMap::from_iter(due);
    let wrong = |name: &&String| match due.get(*name) {
        Some(how) => !moved(&old[*name], &new[*name], how),
        None => !old[*name].same(&new[*name]),
    };
    assert!(due.keys().all(|name| old.contains_key(name)));
    old.keys().filter(wrong).cloned().collect()
}

/// Turns each draw of one party in turn, and gives the fields that did not move as due.
fn influence(session: &Session, place: usize) -> Vec<String> {
    let (layout, parties) = (&session.layout, session.sent.len());
    let (rows, base) = (table(layout), named(layout, parties, &session.sent[place]));
    let test = |&(step, name, number, law, count): &(Step, &'static str, usize, Law, usize)| {
        let turned =
            move |call: &Call| stream_of(call).is_some_and(|(own, i)| own == name && i / 4 == number);
        let draw = || law.draw(&session.draws(place, step), name, number, count);
        let (old, new) = (draw(), calls(turned, draw).0);
        let again = named(layout, parties, &calls(turned, || session.replay(place, &KeyPad::zero())).0);
        let wrong = faults(&base, &again, due(session, place, name, number, [&old, &new]));
        wrong.into_iter().map(move |field| format!("{name} {number}: {field}"))
    };
    std::thread::scope(|scope| {
        let work = |part: usize| Vec::from_iter(rows.iter().skip(part).step_by(8).flat_map(test));
        let threads = Vec::from_iter((0..8).map(|part| scope.spawn(move || work(part))));
        threads.into_iter().flat_map(|thread| thread.join().unwrap()).collect()
    })
}

fn full() -> bool {
    std::env::var_os("FULL").is_some()
}

#[test]
fn each_draw_moves_what_it_must_hide_and_nothing_else() {
    let parties = if full() { 3 } else { 2 };
    let session = Session::new("influence", small_layout(), parties);
    for place in if full() { 0 } else { 1 }..parties {
        let wrong = influence(&session, place);
        assert!(wrong.is_empty(), "{wrong:?}");
    }
    if full() {
        let mut layout = small_layout();
        layout.attempts = 0;
        assert!(influence(&Session::new("key", layout, 2), 0).is_empty());
        let wrong = influence(&Session::new("many", small_layout(), 66), 65);
        assert!(wrong.is_empty(), "{wrong:?}");
    }
    // The pad of the key step, and a control: a claim that a field stays, or moves, is refused where it is false.
    let (mut pad, base) = (KeyPad::zero(), named(&session.layout, parties, &session.sent[1]));
    pad.add(&mut tape("pad"), false);
    let padded = named(&session.layout, parties, &session.replay(1, &pad));
    let by = Vec::from_iter((0..N).map(|i| pad.0.centred(i)));
    assert!(faults(&base, &padded, vec![("Ko".into(), Move::Cut(by, 41))]).is_empty());
    assert_eq!(faults(&base, &padded, vec![("Ka".into(), Move::All)]), ["Ka", "Ko"]);
}

#[test]
fn each_place_of_a_large_set_holds_the_draws_that_the_table_names() {
    let (layout, signers, mut crs) = (small_layout(), Vec::from_iter(1..=128), Crs::new());
    crs.expand_for(seed(&layout), &signers, &layout);
    for place in [0, 64, 127] {
        let setting =
            Setting { seed: seed(&layout), layout: layout.clone(), parties: signers.clone(), place };
        let draws = || Draws::fresh(tape("places"));
        let (masks, engine) = (draw(&setting, &draws(), true), Lattice::upload(&crs, setting, draws()).0);
        for (_, name, number, law, count) in table(&layout) {
            let (x, e) = if number == 0 { (&engine.own, &engine.errors) } else { (&masks.0, &masks.1) };
            let all = [
                &x.rk[place],
                &x.sk,
                &x.uk,
                &x.ck,
                &x.cn,
                &engine.e0,
                &engine.e1,
                &e[0],
                &e[1],
                &e[2],
                &e[3],
            ];
            let Some(at) = "rkskukckcne0e1e2e3e4e5".find(name).filter(|at| at % 2 == 0) else { continue };
            let due = law.draw(&draws(), name, number, count);
            assert!(all[at / 2].iter().map(|&x| I192::from_i64(x)).eq(due), "{name} {number} at {place}");
        }
    }
}

#[test]
fn draws_have_the_widths_of_the_specification() {
    let draws = Draws::fresh(tape("widths"));
    for (_, name, number, law, _) in table(&small_layout()) {
        let values = law.draw(&draws, name, number, 1 << 14);
        let deviation = (values.iter().map(|&x| size(x).powi(2)).sum::<f64>() / values.len() as f64).sqrt();
        assert!((deviation / law.deviation() - 1.0).abs() < 0.03, "{name} {number}");
    }
    assert!((Law::Chain(16, 3).deviation() / P as f64 - 7.66).abs() < 0.01);
    let (wide, due) =
        (residues_of(&draws, "pm", 0, PRODUCT_MASK, N), Law::Fifths(PM).draw(&draws, "pm", 0, N));
    assert!((0..N).all(|i| wide.0.centred(i) == due[i] && wide.1[i] == FIELD.of_big(due[i])));
}

/// The pairs of values that are equal or opposite mod P, or 0.
fn repeats(values: impl Iterator<Item = Fp>) -> usize {
    let mut sizes = Vec::from_iter(values.map(|x| x.value().min(P - x.value())).chain([0]));
    sizes.sort_unstable();
    sizes.windows(2).filter(|pair| pair[0] == pair[1]).count()
}

/// Whether two vectors lie far apart at nearly all of their first places.
fn far(a: &Residues, b: &Residues) -> bool {
    let (mut gap, near) = (a.slice(a.modulus, 0, 64), a.modulus.value().shr(12));
    gap.sub(&b.slice(b.modulus, 0, 64));
    (0..64).filter(|&i| gap.centred(i).above(near) == 0).count() < 4
}

#[test]
fn two_sessions_share_no_secret_and_held_products_are_masked() {
    let [first, second] = ["first", "second"].map(|name| Session::new(name, small_layout(), 2));
    let layout = &first.layout;
    for place in 0..2 {
        let [a, b] = [&first, &second].map(|session| named(layout, 2, &session.sent[place]));
        for name in [
            "ct 0", "ct 1", "ct 2", "Ka", "Kb", "Ua", "Ub", "Ca", "Cb", "Cm", "move Ua", "move Ub", "move Ca",
        ] {
            assert!(far(&a[name], &b[name]), "{name}");
        }
        assert!(!far(&a["Ka"], &a["Ka"]));
    }
    // A handed value is the product plus all parties' masks, and a share is minus N times the party's own draw.
    let (start, mut masks) = (layout.products().start, Vec::new());
    let value = |at: usize| first.sent[0].shares[0][at] + first.sent[1].shares[0][at];
    let draw = |place, p| uniform(&first.draws(place, Step::Multiply), "hm", p, N);
    let own = [0, 1].map(|place| Vec::from_iter((0..3).flat_map(|p| draw(place, p).to_vec())));
    for holder in 0..2 {
        for (at, &handed) in layout.held(holder, 2).into_iter().flatten().zip(&first.handed[1 + holder]) {
            let ([j, k], i) = (layout.pair((at - start) / N), at - start);
            masks.push(handed - value(N * j + i % N) * value(N * k + i % N));
            assert!(masks[masks.len() - 1] == (own[0][i] + own[1][i]) * Fp::reduce(N as u64));
            assert!(
                (0..2).all(|place| first.sent[place].shares[1][i] == -own[place][i] * Fp::reduce(N as u64))
            );
        }
    }
    assert_eq!((masks.len(), repeats(masks.into_iter())), (3 * N - layout.shown_count(), 0));
}

#[test]
fn a_large_layout_opens_each_stream_once_and_repeats_no_value() {
    let [c, p] = if full() { CAPS } else { [66, 67] };
    let pairs = Vec::from_iter((0..c).map(|j| [j, j]).chain((0..p - c).map(|j| [2 * j, 2 * j + 1])));
    let (session, log) =
        calls(|_| false, || Session::new("large", Layout::new(c, &pairs, &[(3, 0..9)], 3, 32), 1));
    let (layout, sent) = (&session.layout, &session.sent[0]);
    let mut due = BTreeSet::new();
    for (_, name, number, law, _) in table(layout) {
        let streams = if matches!(law, Law::Small | Law::Chain(..) | Law::Fifths(_)) { 4 } else { 1 };
        due.extend((0..streams).map(|k| (name.to_string(), 4 * number + k)));
    }
    let opened = Vec::from_iter(log.iter().filter_map(stream_of));
    assert!(
        opened.len() == due.len() && BTreeSet::from_iter(opened) == due,
        "the streams of Table 3, once each"
    );
    let inputs = log.iter().filter(|call| stream_of(call).is_some() || call.label == crate::labels::CRS);
    assert_eq!(inputs.clone().count(), BTreeSet::from_iter(inputs.map(|call| call.input)).len());
    // Among n uniform values about n^2 / P pairs are equal or opposite: 2.2 at the caps, 31 at those of long sessions.
    let held = (0..N * p).filter(|&i| !layout.shown(N * c + i)).map(|i| sent.shares[1][i]);
    let mean = ((N * (c + p)) as f64).powi(2) / moulin_core::field::P as f64;
    assert!((repeats(sent.shares[0].iter().copied().chain(held)) as f64) < mean + 6.0 * mean.sqrt() + 6.0);
    // Each phase is its own noise less a residue of prime 0.
    for j in 0..c {
        let noise = Law::Chain(16, 3).draw(&session.draws(0, Step::Upload), "nz", j, N);
        assert!((0..N).all(|i| 2 * noise[i].low_i64().abs_diff(sent.phases[N * j + i]) < PRIMES[0].value));
    }
    let ct = Vec::from_iter((0..c).map(|j| Residues::read(Modulus::Rest, N, &sent.fields[0][1 + j])));
    assert!((0..c).all(|j| (0..j).all(|k| far(&ct[j], &ct[k]) && far(session.crs.a(j), session.crs.a(k)))));
}

#[test]
fn elements_of_the_reference_string_differ() {
    let (mut crs, signers, seeds) =
        (Crs::new(), Vec::from_iter(1..=128), [None, Some([1; 64]), Some([2; 64])]);
    let layout = Layout::new(176, &[], &[], 3, 0);
    seeds.iter().for_each(|&seed| crs.expand_for(seed, &signers, &layout));
    let mut all = Vec::from_iter((0..176).map(|j| (crs.a(j), N)));
    all.extend([(&crs.ka, N), (&crs.ca, N), (&crs.cb, N), (&crs.cm, N), (&crs.ae, ESCROW)]);
    all.extend(
        seeds
            .iter()
            .flat_map(|&seed| signers.iter().map(move |&i| (seed, i)))
            .map(|(s, i)| (crs.escrow(s, i), ESCROW)),
    );
    // The first two residues of each element, mod each prime.
    let (mut heads, mut count) = (BTreeSet::new(), 0);
    for (x, degree) in all {
        for g in x.modulus.first()..x.modulus.end() {
            heads.extend(
                x.row(g).chunks(degree).map(|element| [element[0] % (1 << 32), element[1] % (1 << 32)]),
            );
            count += x.len / degree;
        }
    }
    assert_eq!((heads.len(), count), (count, 176 * 4 + 3 + 2 + 2 + 4 + 2 * 36 + 3 * 128 * 192 * 2));
}

#[test]
fn rows_of_the_projections_differ() {
    let (values, mut sums) = (narrow(&Draws::fresh(tape("rows")), "x", 0, NOISE, N), vec![0; 3 * ROWS]);
    for i in 0..3 {
        let mut projector = Projector::new(&toss(1), i);
        projector.add(&values);
        projector.finish(&mut sums[ROWS * i..ROWS * (i + 1)]);
    }
    assert_eq!(BTreeSet::from_iter(sums).len(), 3 * ROWS);
}

#[test]
fn the_keys_of_draws_are_new_in_each_session() {
    let (layout, mut crs, channel) = (small_layout(), Crs::new(), &channels(2)[0]);
    crs.expand_for(None, &[1, 2], &layout);
    let upload = |fresh: u8| {
        let mut coins = Coins::new(&[1; 64], &[fresh; 64]);
        coins.derive(&channel.sid);
        let log =
            calls(|_| false, || Prep::<Lattice>::on_any(&layout).upload(&crs, channel, &coins).unwrap()).1;
        BTreeSet::from_iter(
            log.iter().filter(|call| call.label == crate::labels::DRAW).map(|call| call.input),
        )
    };
    assert!(upload(1).is_disjoint(&upload(2)) && upload(1) == upload(1));
}
