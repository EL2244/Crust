//! A small signer's program after the message, in both schedules, and a driver for its runs.
use super::plane;
use harness::meter::{Meter, Phase, Silence, To, all};
use mldsa::Q;
use mldsa::keccak::Stream;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::{Check, Dot, Early, Form, Plan, Program, Public, Ring, View, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp, name};

pub const P: u32 = fp::MOD;
/// Slots of the test, rows, terms, lanes of Top and lanes modulo q.
pub const J: usize = 5;
pub const H: usize = 4;
pub const I: usize = 6;
pub const TOP: usize = 70;
pub const LOW: usize = 30;
pub const TAGS: [u64; 8] = [1 << 44, 1 << 45, 1 << 46, 1 << 47, 1 << 48, 1 << 49, 1 << 50, 1 << 51];

pub fn terms(n: usize, f: usize, slots: usize) -> Terms {
    Terms { n, f, holders: [3; 64], long: Long::Aes, slots }
}

pub fn below(s: &mut Stream, m: u32, count: usize) -> Vec<u32> {
    let mut out = vec![0; count];
    hash::residues(s, &mut out);
    out.iter().map(|x| x % m).collect()
}

/// A vector in the clear, and the points of all holders in its slot.
pub struct Dealt {
    pub ring: Ring,
    pub values: Vec<u32>,
    pub points: Vec<Vec<u32>>,
}

impl Dealt {
    pub fn new(t: &Terms, ring: Ring, slot: usize, values: Vec<u32>, s: &mut Stream) -> Dealt {
        let (e, m) = (t.small(), if ring == Ring::Short { P } else { Q });
        let range = if ring == Ring::Bit { 1 << e.m } else { m };
        let rest: Vec<_> = (0..t.f).map(|_| below(s, range, values.len())).collect();
        let point = |j: usize, i: usize| {
            let step = |a: u32, c: &Vec<u32>| match ring {
                Ring::Bit => e.mul((a ^ c[i]) as u8, (j as u8 + 1) ^ t.slot(slot)) as u32,
                _ => ((a + c[i]) as u64 * (j + 1 + slot) as u64 % m as u64) as u32,
            };
            let sum = rest.iter().fold(0, step);
            if ring == Ring::Bit { sum ^ values[i] } else { (sum + values[i]) % m }
        };
        let points = (0..t.n).map(|j| (0..values.len()).map(|i| point(j, i)).collect()).collect();
        Dealt { ring, values, points }
    }

    pub fn give(&self, t: &Terms, run: &mut Run, w: Wire, j: usize) {
        let points: Vec<_> = self.points[j].iter().map(|&x| ct::secret(x)).collect();
        match self.ring {
            Ring::Bit => run.give_bits(w, (0..t.small().m).flat_map(|c| plane(&points, c)).collect()),
            _ => run.give_residues(w, points),
        }
    }
}

/// What an attempt holds in one slot.
pub struct Part {
    pub w: Dealt,
    pub e: Dealt,
    pub b: Dealt,
    pub a: Dealt,
    pub zeta: Dealt,
    pub low: Dealt,
}

pub struct Attempt {
    pub terms: Terms,
    pub parts: Vec<Part>,
    pub left: Dealt,
    pub right: Dealt,
    pub lambda: Dealt,
    pub z: Dealt,
}

impl Attempt {
    pub fn new(t: &Terms, seed: u8) -> Attempt {
        let s = &mut hash::oracle("test/attempt", &[&[seed]]);
        let mut deal = |ring, slot, count| {
            let values = below(
                s,
                if ring == Ring::Bit {
                    2
                } else if ring == Ring::Short {
                    P
                } else {
                    Q
                },
                count,
            );
            Dealt::new(t, ring, slot, values, s)
        };
        let mut part = |slot| Part {
            w: deal(Ring::Bit, slot, TOP),
            e: deal(Ring::Short, slot, H * I),
            b: deal(Ring::Short, slot, J * I),
            a: deal(Ring::Short, slot, H * J),
            zeta: deal(Ring::Short, slot, J),
            low: deal(Ring::Residue, slot, LOW),
        };
        let (parts, last) = ((0..t.slots).map(&mut part).collect(), t.slots - 1);
        let (left, right) = (deal(Ring::Bit, last, 3 * J), deal(Ring::Bit, last, 3 * J));
        Attempt {
            terms: *t,
            parts,
            left,
            right,
            lambda: deal(Ring::Bit, last, J),
            z: deal(Ring::Residue, 0, LOW),
        }
    }

    pub fn fetched(&self, s: usize) -> Vec<u32> {
        let p = &self.parts[s];
        let one = |h: usize, j: usize| {
            (0..I).map(|i| p.e.values[h * I + i] * p.b.values[j * I + i]).sum::<u32>() % P
        };
        (0..H * J).map(|i| one(i / J, i % J)).collect()
    }

    pub fn shifted(&self, s: usize) -> Vec<u32> {
        let (p, y) = (&self.parts[s], self.fetched(s));
        let one = |j| (0..H).map(|h| p.a.values[h * J + j] * y[h * J + j]).sum::<u32>() + p.zeta.values[j];
        (0..J).map(|j| one(j) % P).collect()
    }

    pub fn marks(&self) -> Vec<u32> {
        let (x, y) = (&self.left.values, &self.right.values);
        (0..J).map(|j| (0..3).fold(self.lambda.values[j], |s, i| s ^ x[i * J + j] & y[i * J + j])).collect()
    }

    pub fn low(&self) -> Vec<u32> {
        (0..LOW).map(|i| self.parts.iter().map(|p| p.low.values[i]).sum::<u32>() % Q).collect()
    }
}

pub fn made<T>(_: T) {}

pub fn view(wire: Wire, row: isize) -> View {
    View { wire, start: 0, row, step: 1 }
}

/// The program, in three stages. Places go in the order Top, Fetch, Shift, Mark, Low and Release.
pub struct Script<'a> {
    pub program: Program,
    pub attempt: &'a Attempt,
    pub online: Set,
    pub flat: bool,
    pub given: Vec<(Wire, &'a Dealt, usize)>,
    pub top: Vec<Public>,
    pub fetch: Vec<Wire>,
    pub shift: Vec<Public>,
    pub others: Vec<Public>,
    pub checks: Vec<Check>,
}

impl<'a> Script<'a> {
    pub fn new(attempt: &'a Attempt, online: Set, flat: bool, without: u64) -> Script<'a> {
        #[allow(unused_mut)]
        let mut program = Program::run(&attempt.terms, online, true, !flat);
        #[cfg(feature = "lab")]
        program.leave_out(without);
        #[cfg(not(feature = "lab"))]
        assert_eq!(without, 0);
        let (given, top, fetch, shift, others, checks) = Default::default();
        Script { program, attempt, online, flat, given, top, fetch, shift, others, checks }
    }

    pub fn given(&mut self, d: &'a Dealt, ready: usize) -> Wire {
        let w = self.program.given(d.ring, d.values.len(), ready, 0);
        self.given.push((w, d, ready));
        w
    }

    pub fn panel(&self) -> Set {
        members(self.online).iter().rev().take(self.attempt.terms.f + 1).fold(0, |s, j| s | 1 << j)
    }

    pub fn stage(&mut self, number: usize) -> Plan {
        let (a, all, packed) = (self.attempt, self.online, self.attempt.terms.slots > 1);
        if number == 0 {
            let mut early: Vec<Early> = Vec::new();
            self.program.named(0, 0);
            for (s, part) in a.parts.iter().enumerate() {
                self.program.turn_to(s);
                self.program.pack(packed);
                let w = self.given(&part.w, 0);
                self.top.push(self.program.open(Form::linear(w), if packed { all } else { self.panel() }, 0));
                self.program.tag(TAGS[0]);
                let (e, b) = (self.given(&part.e, 1), self.given(&part.b, 0));
                let (x, zeta) = (self.given(&part.a, 0), self.given(&part.zeta, 0));
                let (left, right) = (view(e, I as isize), view(b, I as isize));
                let inner = Dot { left, right, outer: 1, rows: H, cols: J, inner: I };
                if self.flat {
                    let (place, shown) = self.program.early(view(x, 0), inner, zeta, 2);
                    early.push(place);
                    self.shift.push(shown);
                } else {
                    self.fetch.push(self.program.keep_dot(inner, all, 1));
                    self.program.tag(TAGS[1]);
                    let (left, right) = (view(x, 0), view(self.fetch[s], 0));
                    let dot = Dot { left, right, outer: J, rows: 1, cols: 1, inner: H };
                    self.shift.push(self.program.open_dot(dot, Some(zeta), all, 0));
                }
                self.program.tag(TAGS[2]);
            }
            self.program.pack(false);
            let ready = self.program.ready_public(self.shift[0]);
            let (x, y, lambda) =
                (self.given(&a.left, ready), self.given(&a.right, ready), self.given(&a.lambda, 0));
            let dot = Dot { left: view(x, 0), right: view(y, 0), outer: J, rows: 1, cols: 1, inner: 3 };
            self.others.push(self.program.open_dot(dot, Some(lambda), all, 0));
            self.program.tag(TAGS[3]);
            self.program.pack(packed);
            for place in early {
                self.fetch.push(self.program.late(place, 3));
            }
            self.program.tag(TAGS[1]);
            self.program.pack(false);
        } else {
            let (done, mut parts) = (self.program.verdict(self.checks[number - 1]), Vec::new());
            for (s, part) in a.parts.iter().enumerate().take(if number == 1 { 99 } else { 1 }) {
                self.program.turn_to(s);
                parts.push(self.given(if number == 1 { &part.low } else { &a.z }, done));
            }
            self.others.push(self.program.open_parts(&parts, self.panel(), done));
            self.program.tag(TAGS[3 + number]);
        }
        if number < 2 {
            self.program.named(0, 1 + number);
            self.checks.push(self.program.check(0));
            self.program.tag(TAGS[6 + number]);
        }
        self.program.grow().expect("a plan")
    }
}

#[cfg(feature = "lab")]
/// What a lying coordinator sees in a round, by the rank of the party.
pub struct Turn<'a> {
    pub round: usize,
    pub plan: &'a Plan,
    pub script: &'a Script<'a>,
    pub runs: &'a [Run],
    pub sent: &'a [Vec<u8>],
    pub replies: &'a mut [Vec<u8>],
}

#[cfg(feature = "lab")]
pub struct End<'a> {
    pub script: Script<'a>,
    pub runs: Vec<Run>,
    pub relay: Relay,
    /// The round and the reason of each stop.
    pub stops: Vec<Option<(usize, Abort)>>,
    pub sent: Vec<usize>,
}

#[cfg(feature = "lab")]
/// A run, which ends at the first stop.
pub fn play<'a>(
    keys: &[Keys],
    attempt: &'a Attempt,
    (online, flat): (Set, bool),
    (g, item): (Digest, Digest),
    rules: u64,
    lie: &mut dyn FnMut(Turn),
) -> End<'a> {
    altered(keys, attempt, (online, flat), (g, item), rules, &mut |_, _| {}, lie)
}

#[cfg(feature = "lab")]
/// The same, where messages may change on their way to the coordinator. A refusal there stops all parties.
pub fn altered<'a>(
    keys: &[Keys],
    attempt: &'a Attempt,
    (online, flat): (Set, bool),
    (g, item): (Digest, Digest),
    rules: u64,
    alter: &mut dyn FnMut(usize, &mut [Vec<u8>]),
    lie: &mut dyn FnMut(Turn),
) -> End<'a> {
    let (mut script, ids) = (Script::new(attempt, online, flat, rules), members(online));
    #[cfg(feature = "sealed")]
    if keys[0].sealed() {
        script.program.guard(online, false);
    }
    let (mut plan, mut stage) = (script.stage(0), 0);
    let open = |&j: &usize| Run::open_without(&keys[j], &g, &[item], plan.clone(), rules).unwrap();
    let (mut runs, mut relay): (Vec<_>, _) = (ids.iter().map(open).collect(), Relay::open(plan.clone(), &g));
    let (mut stops, mut bytes) = (vec![None; ids.len()], vec![0; ids.len()]);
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
            sent.push(run.send(&keys[j]).unwrap());
        }
        bytes.iter_mut().zip(&sent).for_each(|(sum, m)| *sum += m.len());
        alter(round, &mut sent);
        let Ok(mut replies) = relay.round(&sent) else {
            stops.fill(Some((round, Abort::Malformed)));
            break;
        };
        lie(Turn { round, plan: &plan, script: &script, runs: &runs, sent: &sent, replies: &mut replies });
        for (i, &j) in ids.iter().enumerate() {
            stops[i] = runs[i].take(&keys[j], &replies[i]).err().map(|why| (round, why));
        }
        if stops.iter().any(Option::is_some) {
            break;
        }
    }
    End { script, runs, relay, stops, sent: bytes }
}

pub fn names(run: u8, index: u16) -> (Digest, Digest) {
    (name::run(&[run]), name::item(&[9; 64], index))
}

/// Holders, degree, slots, online set and schedule.
pub const SETTINGS: [(usize, usize, usize, Set, bool); 8] = [
    (3, 1, 1, 0b111, false),
    (5, 2, 1, 0b11111, false),
    (5, 1, 1, 0b10110, false),
    (4, 1, 1, 0b1111, true),
    (8, 2, 1, 0b11110111, true),
    (4, 1, 2, 0b1111, true),
    (7, 2, 3, 0b1111111, true),
    (13, 4, 5, 0x1fff, true),
];

/// A run on the meter under all rules. A party that sends the last place holds the true replies of all earlier ones.
pub fn metered(m: &mut Meter, keys: &[Keys], a: &Attempt, online: Set, flat: bool) -> Result<Digest, Abort> {
    let (mut script, ids, (g, item)) = (Script::new(a, online, flat, 0), members(online), names(0, 0));
    let (mut plan, mut stage, mut replies) = (script.stage(0), 0, vec![Vec::new(); ids.len()]);
    let mut runs: Vec<_> = keys.iter().map(|k| Run::open(k, &g, &[item], plan.clone()).ok()).collect();
    let mut relay = Relay::open(plan.clone(), &g);
    let why = |(_, e): (usize, Silence<Abort>)| if let Silence::Aborted(e) = e { e } else { Abort::Order };
    m.begin(Phase::Online);
    for round in 1.. {
        let grows = round > plan.rounds();
        stage += grows as usize;
        if stage == 3 {
            break;
        }
        if grows {
            plan = script.stage(stage);
            relay.grow(plan.clone())?;
        }
        let (s, plan) = (&script, &plan);
        let step = |j: usize, run: &mut Option<Run>, reply: &[u8]| {
            let run = run.as_mut().unwrap();
            if round > 1 {
                run.take(&keys[j], reply)?;
            }
            if grows {
                run.grow(&keys[j], plan.clone())?;
            }
            if stage == 2 {
                assert!((0..a.parts.len()).all(|k| {
                    run.public_bits(s.top[k]) == plane(&a.parts[k].w.values, 0)
                        && run.public_residues(s.shift[k]) == a.shifted(k)
                }));
                assert!(run.public_bits(s.others[0]) == plane(&a.marks(), 0));
                assert!(run.public_residues(s.others[1]) == a.low());
            }
            s.given.iter().filter(|g| g.2 + 1 == round).for_each(|(w, d, _)| d.give(&a.terms, run, *w, j));
            run.send(&keys[j])
        };
        let sent = all(m.round(&ids, &mut runs, To::Each(&replies), step)).map_err(why)?;
        replies = m.coordinator(|| relay.round(&sent))?;
    }
    let last = |j: usize, run: &mut Option<Run>, reply: &[u8]| run.as_mut().unwrap().take(&keys[j], reply);
    all(m.deliver(&ids, &mut runs, To::Each(&replies), last)).map_err(why)?;
    Ok(relay.digest())
}
