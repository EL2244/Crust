//! Honest runs against the premises on values of the Lean claims on honest holders (lean/ties/Refine/Frazil/Statement,
//! files KeyShared, MadeShared and Ready): points are sharings of degree f, the kept and opened values of key generation
//! are true, and so are the squares under lifts. The bits that a batch keeps show in the values of tests/items.rs.
#![cfg(feature = "lab")]
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;

use frazil::batch::{self, Batch, Lift};
use frazil::items::Order;
use frazil::keygen::{self, Factors, Host, Keygen};
use frazil::profile::{CIRCLE, Form, Profile};
use frazil::{Abort, lab};
use harness::meter::Meter;
use harness::seed::Seeds;
use mldsa::Q;
use seed_engine::k::K;
use seed_engine::keys::{self, Long, Terms};
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, Program, Public, Ring, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Set, fq, gr, hash, large};

const ROWS: [(usize, usize, usize); 6] = [(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 13, 4)];

fn rows() -> impl Iterator<Item = Profile> {
    let row = |(form, (t, n, f))| Profile::row(form, t, n, f).unwrap();
    [Form::Three, Form::Two].into_iter().flat_map(|form| ROWS.map(|x| (form, x))).map(row)
}

/// The value on which the first f holders agree with each further one. These panels agree just if all points lie on
/// one polynomial of degree f or less.
fn shared<T: PartialEq>(p: &Profile, at: impl Fn(Set) -> T) -> Option<T> {
    let first = at((2 << p.f) - 1);
    (p.f + 1..p.n).all(|j| at(((1 << p.f) - 1) | (1 << j)) == first).then_some(first)
}

/// A vector modulo P or q (elements of the check rings by their coefficients), bits or elements of K, or nothing.
#[derive(Clone, PartialEq)]
enum Numbers {
    Large(Vec<u64>),
    Small(Vec<u64>),
    Bits(Vec<u64>),
    K(Vec<K>),
    Other,
}

impl Numbers {
    fn of(x: &Data) -> Numbers {
        match x {
            Data::Wide(x) => Numbers::Large(x.clone()),
            Data::Residues(x) => Numbers::Small(x.iter().map(|&y| y as u64).collect()),
            Data::Large(x) => Numbers::Large(x.iter().flat_map(|y| y.0).collect()),
            Data::F(x) => Numbers::Small(x.iter().flat_map(|y| y.0.map(u64::from)).collect()),
            Data::Words(x) => Numbers::Bits(x.clone()),
            Data::K(x) => Numbers::K(x.clone()),
            Data::None => Numbers::Other,
            _ => panic!("no ring of key generation"),
        }
    }

    fn list(&self) -> &[u64] {
        if let Numbers::Large(x) | Numbers::Small(x) = self { x } else { &[] }
    }
}

/// All wires and public vectors of a plan of key generation, those of the check among them.
fn names(plan: &Plan) -> (Vec<Wire>, Vec<Public>) {
    let (text, mut c) = (format!("{plan:?}"), Program::new(plan.terms(), plan.parties()));
    let wires = (0..text.matches("Node { ring").count()).map(|_| c.given(Ring::Large, 1, 0, 0)).collect();
    (wires, (0..text.matches("Shown { ring").count()).map(|_| c.given_public(1, 0)).collect())
}

/// The points or values of all wires, and all public vectors.
#[derive(Clone)]
struct State {
    wires: Vec<(Wire, Numbers)>,
    publics: Vec<(Public, Numbers)>,
}

impl State {
    fn of(run: &mut Run) -> State {
        let (wires, publics) = names(run.plan());
        State {
            wires: wires.into_iter().map(|w| (w, Numbers::of(run.points_mut(w)))).collect(),
            publics: publics.into_iter().map(|u| (u, Numbers::of(run.public(u)))).collect(),
        }
    }

    fn wire(&mut self, w: Wire) -> &mut Vec<u64> {
        match self.wires.iter_mut().find(|x| x.0 == w) {
            Some((_, Numbers::Large(x) | Numbers::Small(x))) => x,
            _ => panic!("no numbers"),
        }
    }

    fn at(&self, w: Wire) -> &[u64] {
        self.wires.iter().find(|x| x.0 == w).unwrap().1.list()
    }

    fn shown(&self, u: Public) -> &[u64] {
        self.publics.iter().find(|x| x.0 == u).unwrap().1.list()
    }
}

/// Clear: one view, and the values that the points of each wire modulo P or q share.
fn clear(p: &Profile, all: &[State]) -> Option<State> {
    let one = |i: usize| {
        let (x, points) = (&all[0].wires[i], |j: usize| all[j].wires[i].1.list());
        let alike = |y: &State| {
            core::mem::discriminant(&y.wires[i].1) == core::mem::discriminant(&x.1)
                && y.wires[i].1.list().len() == x.1.list().len()
        };
        let large = matches!(x.1, Numbers::Large(_));
        let m = if large { large::P } else { Q as u64 } as u128;
        let at = |panel: Set| {
            let mut sum = vec![0; points(0).len()];
            for j in members(panel) {
                let by = if large { large::lagrange(panel, j) } else { fq::lagrange(panel, j) as u64 };
                let add = |(s, y): (&mut u64, &u64)| *s = ((*s as u128 + by as u128 * *y as u128) % m) as u64;
                sum.iter_mut().zip(points(j)).for_each(add);
            }
            sum
        };
        let values = all.iter().all(alike).then(|| shared(p, at))??;
        Some((x.0, if large { Numbers::Large(values) } else { Numbers::Small(values) }))
    };
    let wires = (0..all[0].wires.len()).map(one).collect::<Option<_>>()?;
    all.iter().all(|x| x.publics == all[0].publics).then(|| State { wires, publics: all[0].publics.clone() })
}

fn power(x: &[u64], e: u64) -> Vec<u64> {
    x.iter().map(|&y| large::power(y, e)).collect()
}

/// Coefficient i of the sum of x_l(X) s_l(1 / X) modulo X^256 + 1.
fn star(x: &[u64], s: &[u64], i: usize) -> u64 {
    (0..s.len()).fold(0, |sum, k| {
        let term = large::mul(x[k - k % 256 + (k + i) % 256], s[k]);
        if k % 256 + i < 256 { large::add(sum, term) } else { large::sub(sum, term) }
    })
}

/// The wires modulo P or q that the layout names.
fn named(l: &keygen::Layout) -> Vec<Wire> {
    let kept = l.picks.iter().chain(&l.tests).chain([&l.gamma]).flat_map(|x| [x.0[0], x.0[1], x.0[2], x.1]);
    let opened = l.moved.iter().chain([&l.bits, &l.masked]).chain(&l.t).map(|x| x.0);
    let rest = l.spread.0.into_iter().chain([l.spread.1]).chain(l.picked.0).chain(l.verdict.0);
    l.trits.iter().flat_map(|x| [x.0, x.1]).chain(kept).chain(opened).chain(rest).collect()
}

/// True: the names of the parts that fail.
fn untrue(l: &keygen::Layout, c: &State) -> Vec<&'static str> {
    let form = |a: &Factors| {
        let one = |(i, &x): (usize, &u64)| large::add(large::mul(x, c.at(a[1])[i]), c.at(a[2])[i]);
        c.at(a[0]).iter().enumerate().map(one).collect::<Vec<_>>()
    };
    let (g, y, b) = (l.gamma.0.map(|w| c.at(w)), l.spread.0.map(|w| c.at(w)), l.verdict.0.map(|w| c.at(w)));
    let cubes =
        |x: &(Wire, Wire, Public)| c.at(x.1) == power(c.at(x.0), 2) && c.shown(x.2) == power(c.at(x.0), 3);
    let gamma: Vec<_> = (0..128).map(|i| large::add(star(g[0], g[1], i), g[2][i])).collect();
    let mut opened = l.moved.iter().chain([&l.masked]).chain(&l.t);
    let parts = [
        (
            "trits",
            l.trits.iter().map(|x| c.at(x.0).len()).sum::<usize>() == 5632 && l.trits.iter().all(cubes),
        ),
        ("bits", c.at(l.bits.0).len() == 134 && c.shown(l.bits.1) == power(c.at(l.bits.0), 2)),
        ("gamma", c.at(l.gamma.1) == gamma),
        ("spread", c.at(l.spread.1) == [large::add(star(y[0], y[0], 0), y[1][0])]),
        ("levels", l.picks.iter().chain(&l.tests).all(|x| c.at(x.1) == form(&x.0))),
        ("picked", c.shown(l.picked.1) == form(&l.picked.0)),
        ("verdict", c.shown(l.verdict.1) == [large::mul(b[0][0], b[1][0])]),
        ("opened", opened.all(|x| !c.at(x.0).is_empty() && c.shown(x.1) == c.at(x.0))),
    ];
    parts.into_iter().filter(|x| !x.1).map(|x| x.0).collect()
}

/// A key generation. It gives the host, and the states of all holders before each message after Join.
fn once(p: &Profile, (keys, kems): &common::Listed, seeds: u64) -> Result<(Host, Vec<Vec<State>>), Abort> {
    let start =
        |j: usize| Keygen::new(p, &keys[j], kems, &Seeds::Fixed("values").get("keygen", j, seeds)).unwrap();
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    let (mut host, mut states) = (Host::new(p, &keys[0].terms, &keys[0].name)?, Vec::new());
    for round in 0.. {
        let replies = host.round(&sent)?;
        if parties[0].waits_for_verdict() {
            let end = |(j, x): (usize, Keygen)| x.finish(&keys[j], &replies[j], &[0; 32]).is_ok();
            assert!(parties.into_iter().enumerate().all(end));
            return Ok((host, states));
        }
        let mut now = Vec::new();
        for (j, x) in parties.iter_mut().enumerate() {
            sent[j] = if round == 0 {
                x.step(&keys[j], &replies[j])?
            } else {
                x.step_with(&keys[j], &replies[j], &mut |_, run| now.push(State::of(run)))?
            };
        }
        states.extend((round > 0).then_some(now));
    }
    unreachable!()
}

/// After a set-up, the first run whose key passes its test.
fn generate(p: &Profile) -> (Host, Vec<Vec<State>>) {
    let terms = Terms { n: p.n, f: p.f, holders: [0; 64], long: Long::Aes, slots: p.slots };
    let keys = common::set_up(&mut Meter::new(p.n), &terms, Seeds::Fixed("values")).unwrap();
    (0..8).map(|seeds| once(p, &keys, seeds)).find(|x| !matches!(x, Err(Abort::Test))).unwrap().unwrap()
}

/// Clear in each round, True before the last message, and the part of Steady that named values stay as they are.
#[test]
fn key_generation_shares_true_values() {
    for p in rows() {
        let (host, states) = generate(&p);
        let values: Vec<State> = states.iter().map(|x| clear(&p, x).expect("sharings")).collect();
        let (l, last) = (host.layout().1, values.last().unwrap());
        assert_eq!(untrue(l, last), [""; 0]);
        assert!(named(l).iter().all(|&w| !last.at(w).is_empty()));
        let stays = |x: &State| {
            named(l).iter().all(|&w| x.at(w).is_empty() || x.at(w) == last.at(w))
                && x.publics.iter().zip(&last.publics).all(|(u, v)| u.1 == Numbers::Other || u.1 == v.1)
        };
        assert!(values.iter().all(stays));
    }
}

#[test]
fn false_points_and_values_of_key_generation_are_seen() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
    let (host, mut states) = generate(&p);
    let (l, last) = (host.layout().1, states.pop().unwrap());
    let kept = [
        l.trits[1].1,
        l.bits.0,
        l.gamma.1,
        l.spread.1,
        l.tests[2].1,
        l.picked.0[2],
        l.verdict.0[0],
        l.t[3].0,
    ];
    let parts = ["trits", "bits", "gamma", "spread", "levels", "picked", "verdict", "opened"];
    for (w, part) in kept.into_iter().zip(parts) {
        for j in 0..p.n {
            let mut one = last.clone();
            one[j].wire(w)[0] += 1;
            assert!(clear(&p, &one).is_none());
        }
        let mut all = last.clone();
        all.iter_mut().for_each(|x| x.wire(w)[0] += 1);
        assert_eq!(untrue(l, &clear(&p, &all).unwrap()), [part]);
    }
}

/// Where the check folds, a false point or reply is seen in each vector modulo P or q.
#[test]
fn false_points_and_replies_of_the_check_are_seen() {
    let p = Profile::row(Form::Three, 3, 3, 1).unwrap();
    let (host, mut states) = generate(&p);
    let (own, last) = (named(host.layout().1), states.pop().unwrap());
    let rest = last[0].wires.iter().filter(|x| !own.contains(&x.0) && !x.1.list().is_empty());
    let wires: Vec<Wire> = rest.map(|x| x.0).collect();
    assert!(!wires.is_empty() && last[0].publics.iter().filter(|x| x.1 == Numbers::Other).count() == 0);
    for w in wires {
        let mut one = last.clone();
        one[2].wire(w)[0] += 1;
        assert!(clear(&p, &one).is_none());
    }
    for i in 0..last[0].publics.len() {
        let mut one = last.clone();
        one[1].publics[i].1 = Numbers::Other;
        assert!(clear(&p, &one).is_none());
    }
}

/// A lift in the round in which it is read: its slot, the bits in which its points must be shared and those in which
/// its square must be true, its points, its square and the reply of a bit kept under it.
#[derive(Clone)]
struct Lifted {
    slot: usize,
    bits: (usize, usize),
    points: Vec<u64>,
    square: Option<Vec<u64>>,
    kept: Option<Vec<u64>>,
}

fn due(p: &Profile, l: &batch::Layout, run: &Run, out: &mut Vec<Lifted>) {
    let mut take = |slot: usize, held: usize, ring: usize, x: &Lift| {
        let square = x.square.map(|u| run.public_wide(u).to_vec());
        let kept = x.kept.map(|u| run.public_bits(u).to_vec());
        out.push(Lifted { slot, bits: (held, ring), points: run.wide(x.drawn).to_vec(), square, kept });
    };
    let held = run.plan().held(p.ring(0));
    for (s, x) in l.nonces.iter().enumerate().filter(|x| run.plan().ready(x.1.x) == run.done()) {
        for (a, lifts) in x.lifts.iter().enumerate() {
            for (e, y) in lifts.iter().enumerate() {
                let e = if e + 1 == lifts.len() { 0 } else { e };
                take(s, held - a - e, p.ring(a) - e, y);
            }
        }
    }
    for (s, x) in l.kits.iter().enumerate().filter(|x| run.plan().ready(x.1.covered) == run.done()) {
        for (e, y) in x.circle.iter().enumerate().chain(x.low.iter().enumerate()) {
            take(s, CIRCLE - e, CIRCLE - e, y);
        }
    }
}

/// UnderLifts for lift i, one view, and the square of TrueLift: the points share an integer x, and x^2 + x has opened.
fn lifts(p: &Profile, all: &[Vec<Lifted>], i: usize) -> bool {
    let (x, e) = (&all[0][i], p.small());
    let at = |panel: Set| {
        let mut sum = vec![0; x.points.len()];
        for j in members(panel) {
            let by = gr::lagrange(e, panel, j, p.slot(x.slot));
            gr::add_scaled(e, &mut sum, &all[j][i].points, &by, x.bits.0);
        }
        sum.into_iter().map(|y| y & gr::mask(x.bits.0)).collect::<Vec<_>>()
    };
    let Some(values) = shared(p, at) else { return false };
    let (count, mask) = (values.len() / e.m, gr::mask(x.bits.1));
    let square = |(v, s): (&u64, &u64)| v.wrapping_mul(v + 1).wrapping_sub(*s) & mask == 0;
    values[count..].iter().all(|y| y & mask == 0)
        && all.iter().all(|y| y[i].square == x.square && y[i].kept == x.kept)
        && x.square.as_ref().map_or(x.bits.1 == 1, |s| s.len() == count && values.iter().zip(s).all(square))
}

/// The points of verdict bit i of kit y share a bit.
fn verdict(p: &Profile, all: &[Vec<Vec<u8>>], y: usize, i: usize) -> bool {
    let (e, slot) = (p.small(), p.slot(y % p.slots));
    let term = |panel: Set, j: usize| e.mul(e.lagrange_at(panel, j, slot), all[j][y][i]);
    shared(p, |panel| members(panel).into_iter().fold(0, |s, j| s ^ term(panel, j))).is_some_and(|b| b < 2)
}

/// A batch on dealt keys. For each holder it gives the lifts, and the points of the verdict bits of each kit.
fn batch(p: &Profile, short: bool) -> (Vec<Vec<Lifted>>, Vec<Vec<Vec<u8>>>) {
    let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long: Long::Aes, slots: p.slots };
    let keys = keys::deal(&terms, &[5; 64], &[1; 64]).unwrap();
    let shares = lab::deal(p, &keys, &[2; 64]).0;
    let kits = if p.form == Form::Three { 7 } else { 0 };
    let order = Order { attempts: p.slots + 1, kits, coins: 1, short, turn: 0 };
    let kid = shares[0].group().kid;
    let salt = |j: usize| Salt::draw(&keys[j], &kid, &hash::digest("salt", &[&[j as u8]]));
    let salts = (0..p.n).map(|j| salt(j).bytes()).collect();
    let (setup, preparers) = (keys[0].name, p.all());
    let request = Request { kid, setup, preparers, outsiders: 0, body: order.encode(), salts };
    let start = |j| Batch::start(&shares[j], &keys[j], salt(j), (&request, &[]), &order, (0, 0)).unwrap();
    let (mut batches, mut sent): (Vec<_>, Vec<_>) = (0..p.n).map(start).unzip();
    let mut relay = Relay::new(batch::plan(p, &terms, &order).unwrap(), &request.name(b""));
    let mut seen = vec![Vec::new(); p.n];
    loop {
        let replies = relay.round(&sent).unwrap();
        if batches[0].waits_for_verdict() {
            let end = |(j, b): (usize, Batch)| b.finish(&shares[j], &replies[j]).unwrap();
            let bits = |x: frazil::items::Made| x.kits.iter().map(|k| k.bits.clone()).collect();
            return (seen, batches.into_iter().enumerate().map(end).map(bits).collect());
        }
        for (j, b) in batches.iter_mut().enumerate() {
            let mut hook = |l: &batch::Layout, run: &mut Run| due(p, l, run, &mut seen[j]);
            sent[j] = b.step_with(&shares[j], (&keys[j], &keys[j]), &replies[j], &mut hook).unwrap();
        }
    }
}

#[test]
fn batches_share_true_lifts_and_verdict_bits() {
    for (p, short) in rows().filter(|p| p.n <= 10).flat_map(|p| [(p, false), (p, true)]) {
        let (seen, bits) = batch(&p, short);
        assert_eq!(seen[0].len(), p.slots * (11 + 2 * CIRCLE - p.cell_bits()));
        assert!((0..seen[0].len()).all(|i| lifts(&p, &seen, i)));
        assert!((0..bits[0].len()).all(|y| (0..p.cells()).all(|i| verdict(&p, &bits, y, i))));
    }
}

#[test]
fn false_lifts_and_verdict_bits_are_seen() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
    let (seen, bits) = batch(&p, true);
    for i in 0..seen[0].len() {
        let (top, planes) = (1 << (seen[0][i].bits.0 - 1), seen[0][i].points.len());
        let (mut one, mut all, mut off) = (seen.clone(), seen.clone(), seen.clone());
        one[i % p.n][i].points[0] ^= top;
        all.iter_mut().for_each(|x| x[i].points[0] ^= top);
        off.iter_mut().for_each(|x| x[i].points[planes - 1] ^= top);
        assert!(!lifts(&p, &one, i) && !lifts(&p, &off, i));
        assert_eq!(lifts(&p, &all, i), seen[0][i].square.is_none());
    }
    let (mut other, at) = (seen.clone(), seen[0].iter().position(|x| x.kept.is_some()).unwrap());
    other[1][at].kept.as_mut().unwrap()[0] ^= 1;
    assert!(!lifts(&p, &other, at));
    let (mut one, mut all) = (bits.clone(), bits);
    one[2][0][5] ^= 1;
    all.iter_mut().for_each(|x| x[0][5] ^= 2);
    assert!(!verdict(&p, &one, 0, 5) && !verdict(&p, &all, 0, 5));
}
