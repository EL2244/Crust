//! Drivers for firm batches and runs, and two small programs. The drivers take the feature lab.
#![cfg_attr(not(feature = "lab"), allow(unused_imports))]
use super::{KID, bit, plane};
use mldsa::{Q, ring};
use seed_engine::firm::Fault;
use seed_engine::firm::crew::Crew;
use seed_engine::firm::tally::Birth;
use seed_engine::fp;
use seed_engine::fq;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::program::Check;
use seed_engine::program::{
    Dot, Factors, Family, Form, Place, Plan, Program, Public, Ring, View, Wire, members,
};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, Set};

pub fn terms(f: usize) -> Terms {
    Terms { n: 3 * f + 1, f, holders: [3; 64], long: Long::Aes, slots: f + 1 }
}

/// A set of count holders that is not the first ones.
pub fn some(t: &Terms, count: usize) -> Set {
    (0..count).fold(0, |s, i| s | 1 << ((2 + i) % t.n))
}

/// The values of a wire in a slot, from the points of f + 1 holders.
pub fn read(t: &Terms, ring: Ring, count: usize, slot: usize, points: &[(usize, &Run)], w: Wire) -> Vec<u32> {
    let (e, from) = (t.small(), points.iter().fold(0, |s, p| s | 1 << p.0));
    let (mut planes, mut out) = (vec![0; e.m * count.div_ceil(64)], vec![0; count]);
    for &(j, run) in points {
        if ring == Ring::Bit {
            e.add_scaled(&mut planes, run.bits(w), count.div_ceil(64), e.lagrange_at(from, j, t.slot(slot)));
        }
        for (sum, &x) in out.iter_mut().zip(run.residues(w)) {
            *sum = match ring {
                Ring::Short => fp::add(*sum, fp::mul(x, fp::lagrange_at(from, j, slot))),
                _ => ring::add(*sum, ring::mul(x, fq::lagrange_at(from, j, slot))),
            };
        }
    }
    if ring == Ring::Bit {
        assert!(planes[count.div_ceil(64)..].iter().all(|&x| x == 0), "a value is no bit");
        out = (0..count).map(|l| bit(&planes, l)).collect();
    }
    out
}

/// In one ring and slot: z = x y + u, also in slot 0, and the opened z x.
pub struct Cell {
    pub ring: Ring,
    pub slot: usize,
    pub sources: [Wire; 3],
    pub z: Vec<Wire>,
    pub product: Public,
}

/// A gate: numbers of f + 1 preparers, their sum less mu, and mu in the last slot too.
pub struct Gate {
    pub owners: Vec<(usize, Vec<Wire>)>,
    pub mu: Vec<Wire>,
    pub place: Place,
    pub reply: Public,
    pub side: Wire,
}

/// A batch with all kinds of places.
pub struct Batch {
    pub terms: Terms,
    pub plan: Plan,
    pub lanes: usize,
    pub cells: Vec<Cell>,
    pub dots: Vec<(Wire, Wire, Wire, usize)>,
    /// A dealer, its residues modulo p and their bits.
    pub dealt: (usize, Wire, Vec<Wire>),
    /// An own claim a b + c, where c is an input.
    pub own: (usize, [Wire; 3]),
    pub gate: Gate,
}

impl Batch {
    pub fn new(t: &Terms, preparers: Set, lanes: usize) -> Batch {
        Batch::with_gate(t, preparers, lanes, 20, 0)
    }

    /// The gate has count lanes, and its owners are f + 1 preparers from the rank first on.
    pub fn with_gate(t: &Terms, preparers: Set, lanes: usize, count: usize, first: usize) -> Batch {
        let (mut p, list) = (Program::firm(t, preparers), members(preparers));
        let (span, mut cells, mut dots) = (list.len() - 2 * t.f, Vec::new(), Vec::new());
        let families = [Family::All, Family::Known(list[1], 0), Family::One((1 << t.f) - 1)];
        for slot in 0..span {
            p.turn_to(slot);
            for ring in [Ring::Bit, Ring::Residue, Ring::Short] {
                let lanes = if ring == Ring::Bit { lanes } else { 40 };
                let sources = families.map(|family| p.source(family, ring, lanes));
                let [x, y, u] = sources;
                let z = p.keep_in(Form::product(x, y, Some(u)), preparers, 0, (slot > 0) as u32);
                let product = p.open(Form::product(z[0], x, None), preparers, 0);
                cells.push(Cell { ring, slot, sources, z, product });
            }
            let (a, b) = (p.source(Family::All, Ring::Bit, 60), p.source(Family::All, Ring::Bit, 60));
            let view = |wire, row| View { wire, start: 0, row, step: 1 };
            let dot = Dot { left: view(a, 0), right: view(b, 3), outer: 5, rows: 1, cols: 4, inner: 3 };
            dots.push((a, b, p.keep_dot(dot, preparers, 0), slot));
        }
        p.turn_to(span - 1);
        let owner = list[list.len() - 1];
        let side = p.source(Family::Known(owner, 0), Ring::Short, 30);
        let bits: Vec<_> = (0..10).map(|_| p.input(owner, Ring::Bit, 30, 1)).collect();
        let tie = p.tie_parts(&[side]);
        p.numbers(
            owner,
            &bits.iter().enumerate().map(|(i, &b)| (b, 1 << i)).collect::<Vec<_>>(),
            Factors::Direct(tie, 1),
        );
        let [a, b] = [0; 2].map(|_| p.source(Family::Known(list[0], 0), Ring::Bit, 70));
        let c = p.input(list[0], Ring::Bit, 70, 1);
        p.claim(Form::product(a, b, Some(c)));
        p.turn_to(0);
        let owners: Vec<_> = list[first..][..t.f + 1]
            .iter()
            .map(|&d| {
                (d, (0..4).map(|_| p.source(Family::Known(d, 0), Ring::Bit, count)).collect::<Vec<_>>())
            })
            .collect();
        let mu = p.source_in(Family::All, Ring::Residue, count, 1 << t.f);
        let (place, reply) = p.sum(owners.iter().fold(0, |s, o| s | 1 << o.0), count, 1);
        let given = p.given(Ring::Residue, count, 1, 0);
        let tie = p.tie_sum(given, place, mu[0]);
        for (d, bits) in &owners {
            p.numbers(
                *d,
                &bits.iter().enumerate().map(|(i, &b)| (b, 1 << i)).collect::<Vec<_>>(),
                Factors::Direct(tie, 1),
            );
        }
        let gate = Gate { owners, mu, place, reply, side: given };
        let (dealt, own) = ((owner, side, bits), (list[0], [a, b, c]));
        Batch { terms: *t, plan: p.finish().expect("a plan"), lanes, cells, dots, dealt, own, gate }
    }

    /// What a preparer gives after a reply.
    pub fn before(&self, me: usize, run: &mut Run) {
        let g = &self.gate;
        if run.done() == 0 && me == self.dealt.0 {
            let v = run.known_residues(self.dealt.1).to_vec();
            self.dealt.2.iter().enumerate().for_each(|(b, &w)| run.enter_bits(w, plane(&v, b)));
        }
        if run.done() == 0 && me == self.own.0 {
            let [a, b, c] = self.own.1;
            let both = run.known_bits(a).iter().zip(run.known_bits(b)).map(|(x, y)| x & y).collect();
            run.enter_bits(c, both);
        }
        if let (0, Some((_, bits))) = (run.done(), g.owners.iter().find(|o| o.0 == me)) {
            let senders = g.owners.iter().fold(0, |s, o| s | 1 << o.0);
            let value = |l| (0..4).map(|b| bit(run.known_bits(bits[b]), l) << b).sum::<u32>();
            let weight = fq::lagrange(senders, me);
            let term = |l: usize| ring::sub(value(l), ring::mul(weight, run.residues(g.mu[0])[l]));
            run.hand_residues(g.place, (0..self.plan.count(g.side)).map(term).collect());
        }
        if run.done() == 1 {
            let (mu, e) = (run.residues(g.mu[0]), run.public_residues(g.reply));
            run.give_residues(g.side, mu.iter().zip(e).map(|(&x, &y)| ring::add(x, y)).collect());
        }
    }

    /// The false values among all that are kept and opened.
    pub fn wrong(&self, end: &End) -> usize {
        let (t, all): (_, Vec<_>) = (&self.terms, end.ids.iter().copied().zip(&end.runs).collect());
        let (first, last) = (&all[..t.f + 1], &all[all.len() - t.f - 1..]);
        let mut out = 0;
        for c in &self.cells {
            let (count, m) = (
                self.plan.count(c.z[0]),
                match c.ring {
                    Ring::Bit => 2,
                    Ring::Residue => Q as u64,
                    _ => fp::MOD as u64,
                },
            );
            let [x, y, u] = c.sources.map(|w| read(t, c.ring, count, c.slot, first, w));
            let z = read(t, c.ring, count, c.slot, last, c.z[0]);
            assert_eq!(read(t, c.ring, count, 0, first, c.z[c.z.len() - 1]), z);
            let shown = |l| match c.ring {
                Ring::Bit => bit(end.relay.public_bits(c.product), l),
                _ => end.relay.public_residues(c.product)[l],
            };
            out +=
                (0..count).filter(|&l| (x[l] as u64 * y[l] as u64 + u[l] as u64) % m != z[l] as u64).count();
            out += (0..count).filter(|&l| z[l] as u64 * x[l] as u64 % m != shown(l) as u64).count();
        }
        for &(a, b, z, s) in &self.dots {
            let (a, b, z) = (
                read(t, Ring::Bit, 60, s, first, a),
                read(t, Ring::Bit, 60, s, last, b),
                read(t, Ring::Bit, 20, s, first, z),
            );
            let one =
                |l: usize| (0..3).fold(0, |x, i| x ^ a[5 * i + l % 5] & b[5 * (3 * (l / 5) + i) + l % 5]);
            out += (0..20).filter(|&l| one(l) != z[l]).count();
        }
        let mu = read(t, Ring::Residue, 20, t.f, last, self.gate.mu[1]);
        let value = |l| {
            self.gate
                .owners
                .iter()
                .flat_map(|o| (0..4).map(move |b| bit(end.run(o.0).known_bits(o.1[b]), l) << b))
                .sum::<u32>()
        };
        out + (0..20)
            .filter(|&l| ring::add(mu[l], end.relay.public_residues(self.gate.reply)[l]) != value(l))
            .count()
    }
}

/// How a batch or run ended.
pub struct End {
    pub ids: Vec<usize>,
    pub runs: Vec<Run>,
    pub relay: Relay,
    /// The step and reason of each party's first refusal.
    pub stops: Vec<Option<(usize, Abort)>>,
    pub fault: Option<Fault>,
    pub sent: Vec<usize>,
    pub steps: usize,
}

impl End {
    pub fn run(&self, j: usize) -> &Run {
        &self.runs[self.ids.iter().position(|&i| i == j).unwrap()]
    }

    pub fn phases(&self) -> Vec<Phase> {
        self.runs.iter().map(Run::phase).collect()
    }
}

/// Moves at a step: on runs before they send, on messages, and on replies. In a batch steps 0 and 1 are Join, and step
/// r + 1 is round r.
#[allow(clippy::type_complexity)]
pub struct Moves<'a> {
    pub rules: u64,
    pub alter: &'a mut dyn FnMut(usize, usize, &mut Run),
    pub sent: &'a mut dyn FnMut(usize, &mut [Vec<u8>], &mut [Run]),
    pub lie: &'a mut dyn FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]),
}

pub fn coins(j: usize, number: u8) -> [u8; 64] {
    ct::secret(hash::digest("test/coins", &[&[j as u8, number]]))
}

pub fn request(keys: &[Keys], preparers: Set, number: u8) -> (Vec<Salt>, Request) {
    let salts: Vec<_> =
        members(preparers).iter().map(|&j| Salt::draw(&keys[j], &KID, &coins(j, 100 + number))).collect();
    let listed = salts.iter().map(Salt::bytes).collect();
    (
        salts,
        Request {
            kid: KID,
            setup: keys[0].name,
            preparers,
            outsiders: 0,
            body: b"test".to_vec(),
            salts: listed,
        },
    )
}

/// For each party the messages of all others, as in the list of a tally.
pub fn others(sent: &[Vec<u8>]) -> Vec<Vec<u8>> {
    (0..sent.len()).map(|v| [&sent[..v], &sent[v + 1..]].concat().concat()).collect()
}

/// A batch, which ends at the first refusal or fault.
#[cfg(feature = "lab")]
pub fn batch(keys: &[Keys], crews: &[Crew], play: &Batch, number: u8, moves: Moves) -> End {
    let (plan, ids) = (&play.plan, play.plan.targets());
    let (salts, request) = request(keys, plan.parties().preparers, number);
    let mut relay = Relay::new(plan.clone(), &Birth::of(&request, b"held").rid());
    let start = |(i, salt): (usize, Salt)| {
        let j = ids[i];
        Run::start_firm_without(
            &keys[j],
            &crews[i],
            salt,
            (&request, b"held"),
            (plan.clone(), moves.rules),
            &coins(j, number),
        )
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) =
        salts.into_iter().enumerate().map(|x| start(x).unwrap()).unzip();
    let (mut stops, mut bytes, mut fault, mut steps) = (vec![None; ids.len()], vec![0; ids.len()], None, 0);
    for step in 0..plan.rounds() + 3 {
        bytes.iter_mut().zip(&sent).for_each(|(sum, m)| *sum += m.len());
        (moves.sent)(step, &mut sent, &mut runs);
        steps = step;
        let mut replies = match relay.round_firm(&sent) {
            Ok(replies) => replies,
            Err(why) => {
                fault = Some(why);
                break;
            }
        };
        (moves.lie)(step, &sent, &mut replies);
        for (i, (run, &j)) in runs.iter_mut().zip(&ids).enumerate() {
            let mut next = || {
                if step == plan.rounds() + 2 {
                    return run.finish(&replies[i]).map(|_| Vec::new());
                }
                run.take(&keys[j], &replies[i])?;
                if run.phase() == Phase::Working {
                    play.before(j, run);
                    run.prepare_only()?;
                    (moves.alter)(step + 1, j, run);
                }
                run.send(&keys[j])
            };
            match next() {
                Ok(message) => sent[i] = message,
                Err(why) => stops[i] = Some((step, why)),
            }
        }
        if stops.iter().any(Option::is_some) {
            break;
        }
    }
    End { ids, runs, relay, stops, fault, sent: bytes, steps }
}

pub fn crews(keys: &[Keys], preparers: Set) -> Vec<Crew> {
    members(preparers).iter().map(|&j| Crew::new(&keys[j], &KID, preparers).unwrap()).collect()
}

pub fn name(run: u8) -> (Digest, Digest) {
    (seed_engine::name::run(&[run]), seed_engine::name::item(&[9; 64], 0))
}

/// Test slots, rows, terms, lanes of Top and lanes modulo q.
const J: usize = 5;
const H: usize = 4;
const I: usize = 6;
const TOP: usize = 70;
const LOW: usize = 30;

/// A vector in the clear, and the points of all holders in its slot.
pub struct Dealt {
    pub ring: Ring,
    pub values: Vec<u32>,
    pub points: Vec<Vec<u32>>,
}

impl Dealt {
    #[cfg(feature = "lab")]
    fn new(t: &Terms, ring: Ring, slot: usize, count: usize, s: &mut mldsa::keccak::Stream) -> Dealt {
        let (e, m) = (t.small(), if ring == Ring::Short { fp::MOD } else { Q });
        let mut below = |m: u32| (0..count).map(|_| hash::below_q(s) % m).collect::<Vec<_>>();
        let values = below(if ring == Ring::Bit { 2 } else { m });
        let rest: Vec<_> = (0..t.f).map(|_| below(if ring == Ring::Bit { 1 << e.m } else { m })).collect();
        let point = |j: usize, i: usize| {
            let step = |a: u32, c: &Vec<u32>| match ring {
                Ring::Bit => e.mul((a ^ c[i]) as u8, (j as u8 + 1) ^ t.slot(slot)) as u32,
                _ => ((a + c[i]) as u64 * (j + 1 + slot) as u64 % m as u64) as u32,
            };
            let sum = rest.iter().fold(0, step);
            if ring == Ring::Bit { sum ^ values[i] } else { (sum + values[i]) % m }
        };
        let points = (0..t.n).map(|j| (0..count).map(|i| ct::secret(point(j, i))).collect()).collect();
        Dealt { ring, values, points }
    }

    pub fn give(&self, t: &Terms, run: &mut Run, w: Wire, j: usize) {
        match self.ring {
            Ring::Bit => run.give_bits(w, (0..t.small().m).flat_map(|c| plane(&self.points[j], c)).collect()),
            _ => run.give_residues(w, self.points[j].clone()),
        }
    }
}

/// What an attempt holds: in each of its slots w, e, b, a and zeta, and in the last one the sides of Mark, V and z.
pub struct Attempt {
    pub terms: Terms,
    pub parts: Vec<[Dealt; 5]>,
    pub last: [Dealt; 5],
}

impl Attempt {
    #[cfg(feature = "lab")]
    pub fn new(t: &Terms, slots: usize, seed: u8) -> Attempt {
        let s = &mut hash::oracle("test/attempt", &[&[seed]]);
        let shape = [
            (Ring::Bit, TOP),
            (Ring::Short, H * I),
            (Ring::Short, J * I),
            (Ring::Short, H * J),
            (Ring::Short, J),
        ];
        let parts = (0..slots).map(|slot| shape.map(|(r, n)| Dealt::new(t, r, slot, n, s))).collect();
        let shape = [
            (Ring::Bit, 3 * J),
            (Ring::Bit, 3 * J),
            (Ring::Bit, J),
            (Ring::Residue, LOW),
            (Ring::Residue, LOW),
        ];
        Attempt { terms: *t, parts, last: shape.map(|(r, n)| Dealt::new(t, r, slots - 1, n, s)) }
    }

    pub fn shifted(&self, s: usize) -> Vec<u32> {
        let [_, e, b, a, zeta] = &self.parts[s];
        let y = |h: usize, j: usize| {
            (0..I).map(|i| e.values[h * I + i] * b.values[j * I + i]).sum::<u32>() % fp::MOD
        };
        (0..J)
            .map(|j| ((0..H).map(|h| a.values[h * J + j] * y(h, j)).sum::<u32>() + zeta.values[j]) % fp::MOD)
            .collect()
    }

    pub fn marks(&self) -> Vec<u32> {
        let [x, y, lambda, ..] = &self.last;
        (0..J)
            .map(|j| (0..3).fold(lambda.values[j], |s, i| s ^ x.values[i * J + j] & y.values[i * J + j]))
            .collect()
    }
}

/// A small signer's program, in three stages: Top, Fetch, Shift, Mark and check 1, then Low and check 2, then Release.
pub struct Script<'a> {
    pub program: Program,
    pub attempt: &'a Attempt,
    pub online: Set,
    pub given: Vec<(Wire, &'a Dealt, usize)>,
    pub top: Vec<Public>,
    pub fetch: Vec<Wire>,
    pub shift: Vec<Public>,
    /// Mark, Low and Release.
    pub others: Vec<Public>,
    pub checks: Vec<Check>,
}

impl<'a> Script<'a> {
    #[cfg(feature = "lab")]
    pub fn new(attempt: &'a Attempt, online: Set, without: u64) -> Script<'a> {
        let mut program = Program::firm_run(&attempt.terms, online);
        program.leave_out(without);
        let (given, top, fetch, shift, others, checks) = Default::default();
        Script { program, attempt, online, given, top, fetch, shift, others, checks }
    }

    fn given(&mut self, d: &'a Dealt, ready: usize) -> Wire {
        let w = self.program.given(d.ring, d.values.len(), ready, 0);
        self.given.push((w, d, ready));
        w
    }

    pub fn panel(&self) -> Set {
        members(self.online).iter().rev().take(self.attempt.terms.f + 1).fold(0, |s, j| s | 1 << j)
    }

    pub fn stage(&mut self, number: usize) -> Plan {
        let (a, all) = (self.attempt, self.online);
        let (flat, view) =
            (all.count_ones() as usize > 3 * a.terms.f, |wire, row| View { wire, start: 0, row, step: 1 });
        let mut upto = usize::MAX;
        if number == 0 {
            self.program.named(0, 0);
            for (s, [w, e, b, x, zeta]) in a.parts.iter().enumerate() {
                self.program.turn_to(s);
                self.program.pack(true);
                let w = self.given(w, 0);
                self.top.push(self.program.open(Form::linear(w), all, 0));
                let (e, b, x, zeta) =
                    (self.given(e, 1), self.given(b, 0), self.given(x, 0), self.given(zeta, 0));
                let inner = Dot {
                    left: view(e, I as isize),
                    right: view(b, I as isize),
                    outer: 1,
                    rows: H,
                    cols: J,
                    inner: I,
                };
                if flat {
                    let (place, shown) = self.program.early(view(x, 0), inner, zeta, 2);
                    self.fetch.push(self.program.late(place, 1));
                    self.shift.push(shown);
                } else {
                    self.fetch.push(self.program.keep_dot(inner, all, 1));
                    self.program.pack(false);
                    let dot = Dot {
                        left: view(x, 0),
                        right: view(self.fetch[s], 0),
                        outer: J,
                        rows: 1,
                        cols: 1,
                        inner: H,
                    };
                    self.shift.push(self.program.open_dot(dot, Some(zeta), all, 0));
                }
            }
            self.program.pack(false);
            let ready = self.program.ready_public(self.shift[0]);
            let [x, y, lambda] = [0, 1, 2].map(|i| self.given(&a.last[i], ready));
            let dot = Dot { left: view(x, 0), right: view(y, 0), outer: J, rows: 1, cols: 1, inner: 3 };
            self.others.push(self.program.open_dot(dot, Some(lambda), all, 0));
            upto = if flat { ready } else { upto };
        } else {
            let done = self.program.reveal(self.checks[number - 1]);
            let w = self.given(&a.last[2 + number], done);
            self.others.push(self.program.bare(w, self.panel(), done));
        }
        if number < 2 {
            self.program.named(0, 1 + number);
            self.checks.push(self.program.tally(upto, 0));
        }
        self.program.grow().expect("a plan")
    }

    /// The false values among all that were opened.
    pub fn wrong(&self, relay: &Relay) -> usize {
        let (a, differ) =
            (self.attempt, |x: &[u32], y: &[u32]| x.iter().zip(y).filter(|(x, y)| x != y).count());
        let bits = |p, n| (0..n).map(|l| bit(relay.public_bits(p), l)).collect::<Vec<_>>();
        let mut out = differ(&bits(self.others[0], J), &a.marks());
        for s in 0..a.parts.len() {
            out += differ(&bits(self.top[s], TOP), &a.parts[s][0].values);
            out += differ(relay.public_residues(self.shift[s]), &a.shifted(s));
        }
        out + (1..3)
            .map(|i| differ(relay.public_residues(self.others[i]), &a.last[2 + i].values))
            .sum::<usize>()
    }
}

/// A run, which ends at the first refusal or fault. Steps are rounds.
#[cfg(feature = "lab")]
pub fn run<'a>(
    keys: &[Keys],
    attempt: &'a Attempt,
    online: Set,
    number: u8,
    moves: Moves,
) -> (Script<'a>, End) {
    let (mut script, ids, (g, item)) =
        (Script::new(attempt, online, moves.rules), members(online), name(number));
    let (mut plan, mut stage) = (script.stage(0), 0);
    let open = |&j: &usize| {
        Run::open_firm_without(&keys[j], &g, &[item], (plan.clone(), moves.rules), &coins(j, number))
    };
    let (mut runs, mut relay): (Vec<_>, _) =
        (ids.iter().map(|j| open(j).unwrap()).collect(), Relay::open(plan.clone(), &g));
    let (mut stops, mut bytes, mut fault, mut steps) = (vec![None; ids.len()], vec![0; ids.len()], None, 0);
    for round in 1.. {
        if round > plan.rounds() {
            stage += 1;
            if stage == 3 {
                break;
            }
            plan = script.stage(stage);
            relay.grow(plan.clone()).unwrap();
            runs.iter_mut().zip(&ids).for_each(|(run, &j)| run.grow(&keys[j], plan.clone()).unwrap());
        }
        let mut sent = Vec::new();
        for (run, &j) in runs.iter_mut().zip(&ids) {
            for (w, d, _) in script.given.iter().filter(|g| g.2 + 1 == round) {
                d.give(&attempt.terms, run, *w, j);
            }
            run.prepare_only().unwrap();
            (moves.alter)(round, j, run);
            sent.push(run.send(&keys[j]).unwrap());
        }
        bytes.iter_mut().zip(&sent).for_each(|(sum, m)| *sum += m.len());
        (moves.sent)(round, &mut sent, &mut runs);
        steps = round;
        let mut replies = match relay.round_firm(&sent) {
            Ok(replies) => replies,
            Err(why) => {
                fault = Some(why);
                break;
            }
        };
        (moves.lie)(round, &sent, &mut replies);
        for (i, (run, &j)) in runs.iter_mut().zip(&ids).enumerate() {
            stops[i] = run.take(&keys[j], &replies[i]).err().map(|why| (round, why));
        }
        if stops.iter().any(Option::is_some) {
            break;
        }
    }
    (script, End { ids, runs, relay, stops, fault, sent: bytes, steps })
}
