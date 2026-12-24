//! Serac in its plain form, with a record of all calls in batches. A copy is a new process on the stored share and keys,
//! the old bytes and the recorded messages. Cheaters run the code of the crate on the replies that the play gives them.
#![allow(dead_code)]
#[path = "../../../../serac/tests/common/mod.rs"]
pub mod common;

use attacks_frazil::{forges, solve};
use common::World;
use common::hand::set;
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Long;
use seed_engine::name::Request;
use seed_engine::relay::Relay;
use seed_engine::{Set, wire};
use serac::coordinator::Want;
use serac::key::Group;
use serac::order::{Name, Order, Task};
use serac::party::{NEXT, REPLY, START};
use serac::profile::Profile;
use serac::view::{Limits, View};
use serac::{Abort, Approval, Party, attempts};

pub type Cell = (usize, usize, usize);
/// The last digest of a batch and the number of an attempt.
pub type Id = (Digest, usize);

enum Call {
    Salt([u8; 64], Vec<u8>),
    Join([u8; 48], Vec<u8>),
    Step(Vec<u8>),
    Verdict(Vec<u8>),
}

pub struct Rig {
    pub w: World,
    calls: Vec<Vec<Call>>,
    /// The answers of all holders to each Verdict.
    pub answers: Vec<Vec<Vec<u8>>>,
    /// The reply J' of each attempt.
    cells: Vec<(Id, Vec<u32>)>,
}

pub fn row((t, n, f): Cell, stages: usize) -> Profile {
    Profile::row(t, n, f, stages).unwrap()
}

pub fn name((t, n, _): Cell) -> String {
    format!("{t} of {n}")
}

/// A set-up on ML-KEM keys and a key with no dealer.
pub fn generated(p: &Profile, label: &'static str) -> World {
    let mut w = World::generated(&mut Meter::new(p.cores.n), p, Long::Aes, Seeds::Fixed(label)).unwrap();
    w.coordinator.look_ahead = false;
    w
}

pub fn entry(kind: u8, id: Id, rest: &[u8]) -> Vec<u8> {
    [&[kind], &id.0[..8], &[id.1 as u8], rest].concat()
}

impl Rig {
    pub fn new(p: &Profile, label: &'static str) -> Rig {
        let calls = (0..p.cores.n).map(|_| Vec::new()).collect();
        Rig { w: generated(p, label), calls, answers: Vec::new(), cells: Vec::new() }
    }

    /// A pool of kits, a batch of nonces and a batch of attempts, each of this size.
    pub fn filled(p: &Profile, label: &'static str, count: usize) -> Rig {
        let mut out = Rig::new(p, label);
        for (want, size) in [(Want::Kits, 2 * count), (Want::Nonces, count), (Want::Attempts, count)] {
            out.batch(want, size, want as u64);
        }
        out
    }

    pub fn group(&self) -> &Group {
        self.w.parties[0].group()
    }

    pub fn signers(&self) -> Set {
        set(&self.w.signers)
    }

    pub fn approval(&self, message: &[u8]) -> Approval {
        Approval::new(self.group(), self.signers(), b"", message).unwrap()
    }

    /// An honest batch, on new salts and on the 48 bytes with this number.
    pub fn batch(&mut self, want: Want, count: usize, noise: u64) {
        let (w, number) = (&mut self.w, self.answers.len() as u64);
        let (seeds, asks, p) = (w.seeds, w.coordinator.ask(), w.parties[0].group().profile);
        let mut salts = Vec::new();
        for (j, x) in w.parties.iter_mut().enumerate() {
            salts.push(x.salt(&seeds.get("salt", j, number), &asks[j]).unwrap());
            self.calls[j].push(Call::Salt(seeds.get("salt", j, number), asks[j].clone()));
        }
        let (request, mut sent) = (w.coordinator.request(want, count, &salts).unwrap(), Vec::new());
        for (j, x) in w.parties.iter_mut().enumerate() {
            sent.push(x.join(&seeds.get("noise", j, noise), &request).unwrap());
            self.calls[j].push(Call::Join(seeds.get("noise", j, noise), request.clone()));
        }
        let read = Request::decode(&request).unwrap();
        let mut beside = match Order::decode(&p, &read.body).unwrap() {
            Order { signers, task: Task::Attempts(turn, names) } => {
                let sets = (signers, read.preparers, turn);
                let (layout, plan) = attempts::Layout::new(&p, &w.terms, sets, &names).unwrap();
                Some((layout, Relay::new(plan, &read.name(&[]))))
            }
            _ => None,
        };
        loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            beside.iter_mut().for_each(|x| drop(x.1.round(&sent).unwrap()));
            for (j, x) in w.parties.iter_mut().enumerate() {
                sent[j] = if last { x.verdict(&replies[j]) } else { x.step(&replies[j]) }.unwrap();
                self.calls[j].push(if last { Call::Verdict } else { Call::Step }(replies[j].clone()));
            }
            if last {
                break;
            }
        }
        w.coordinator.passed(&sent).unwrap();
        self.answers.push(sent);
        if let Some((layout, relay)) = beside {
            let seen = attempts::seen(&p, &layout, &relay).into_iter().enumerate();
            self.cells.extend(seen.map(|(k, x)| ((relay.digest(), k), x.1)));
        }
    }

    /// A copy of holder j at the end of the record, with its answers to each Verdict. It draws its noise from the old
    /// bytes, or from new ones with this number.
    pub fn copy_with(&self, j: usize, noise: Option<u64>) -> (Party, Vec<Vec<u8>>) {
        let (mut x, mut answers) = (common::copies::copy(&self.w, j), Vec::new());
        for call in &self.calls[j] {
            match call {
                Call::Salt(bytes, ask) => drop(x.salt(bytes, ask).unwrap()),
                Call::Join(old, request) => {
                    let new = noise.map(|i| fixed("new noise", 100 * i + j as u64));
                    x.join(&new.unwrap_or(*old), request).unwrap();
                }
                Call::Step(reply) => drop(x.step(reply).unwrap()),
                Call::Verdict(reply) => answers.push(x.verdict(reply).unwrap()),
            }
        }
        (x, answers)
    }

    pub fn copies(&self, who: &[usize], noise: Option<u64>) -> Vec<(usize, Party)> {
        who.iter().map(|&j| (j, self.copy_with(j, noise).0)).collect()
    }

    /// The processes of all signers, taken out of the group. New processes on their stores stand in their place.
    pub fn originals(&mut self) -> Vec<(usize, Party)> {
        let all = self.w.signers.clone();
        let one = |j| {
            let other = common::copies::copy(&self.w, j);
            (j, core::mem::replace(&mut self.w.parties[j], other))
        };
        all.into_iter().map(one).collect()
    }

    /// The ready attempts, each with a free kit.
    pub fn ready(&self) -> Vec<(Id, Name)> {
        self.w.coordinator.ready().into_iter().map(|x| x.0).zip(self.w.coordinator.free(0).1).collect()
    }

    /// A batch of one attempt on these items, among these processes of all holders, with a relay for a coordinator.
    pub fn carry(&mut self, all: &mut [(usize, Party)], names: Vec<Option<Name>>) -> Result<Id, Abort> {
        let (w, s, number) = (&self.w, self.signers(), self.answers.len() as u64);
        let (p, preparers, mut salts) = (self.group().profile, set(&w.all), Vec::new());
        for (j, x) in all.iter_mut() {
            salts.push(x.salt(&w.seeds.get("salt", *j, number), &[])?.try_into().unwrap());
            self.calls[*j].push(Call::Salt(w.seeds.get("salt", *j, number), Vec::new()));
        }
        let (layout, plan) =
            attempts::Layout::new(&p, &w.terms, (s, preparers, 0), core::slice::from_ref(&names))?;
        let body = Order { signers: s, task: Task::Attempts(0, vec![names]) }.encode();
        let kid = w.parties[0].group().kid;
        let request = Request { kid, setup: w.setup, preparers, outsiders: 0, body, salts };
        let (mut relay, mut sent) = (Relay::new(plan, &request.name(&[])), Vec::new());
        for (j, x) in all.iter_mut() {
            sent.push(x.join(&w.seeds.get("noise", *j, number), &request.encode())?);
            self.calls[*j].push(Call::Join(w.seeds.get("noise", *j, number), request.encode()));
        }
        while !relay.ended() {
            let replies = relay.round(&sent)?;
            for (j, x) in all.iter_mut() {
                sent[*j] = if relay.ended() { x.verdict(&replies[*j]) } else { x.step(&replies[*j]) }?;
                self.calls[*j]
                    .push(if relay.ended() { Call::Verdict } else { Call::Step }(replies[*j].clone()));
            }
        }
        self.answers.push(sent);
        self.cells.push(((relay.digest(), 0), attempts::seen(&p, &layout, &relay).remove(0).1));
        Ok((relay.digest(), 0))
    }

    /// Leads these processes through Top and the first stages of an attempt. The reply to Top is made up from a number,
    /// and the replies to stages lie in the middle of the window. The members of halt get no reply to the first stage.
    pub fn lead(
        &self,
        all: &mut [(usize, Party)],
        message: &[u8],
        (id, kit): (Id, Name),
        (number, stages, halt): (u64, usize, Set),
    ) -> Result<Shown, Abort> {
        let (g, s, a) = (self.group(), self.signers(), self.approval(message));
        let (p, cells) = (g.profile, &self.cells.iter().find(|x| x.0 == id).unwrap().1);
        let (limits, parts, n) = (Limits::new(&p), p.parts(s), p.cores.block());
        let mut view = View::new(&limits, cells, &mldsa::hash::mu(g.tr(), b"", message).unwrap(), s);
        let top = |k: u64| {
            let block = |(b, part): (usize, &(usize, usize, Set))| {
                let (bits, bytes) =
                    (4 * p.cores.stages * part.1, fixed::<800>("top", (number << 32) + (k << 8) + b as u64));
                let mut out = bytes[..bits.div_ceil(8)].to_vec();
                *out.last_mut().unwrap() &= u8::MAX >> (7 - (bits - 1) % 8);
                out
            };
            parts.iter().enumerate().flat_map(block).collect::<Vec<_>>()
        };
        let mut reply = (0..).map(top).find(|x| view.take(&limits, 0, x) == Ok(true)).unwrap();
        let named = hash::digest("serac/message", &[&[0, 0], message]);
        let mut d = hash::digest("serac/view", &[&id.0, &[id.1 as u8], &named]);
        all.iter_mut().try_for_each(|x| x.1.sign(&a, &entry(START, id, &[])).map(drop))?;
        let (mut sent, width) = (Vec::new(), ((Q as i64 - 1) >> (p.cores.middle + 4)) * 16);
        for stage in 0..stages {
            let (index, last) = ((kit.index as u16).to_le_bytes(), stage + 1 == p.cores.stages);
            let tail = if last { [&kit.batch[..8], &index].concat() } else { Vec::new() };
            d = hash::digest("serac/reply", &[&d, &reply]);
            if last {
                d = hash::digest("serac/kit", &[&d, &kit.batch, &index]);
            }
            let (e, mut now) =
                ([entry(REPLY, id, &reply), entry(NEXT, id, &tail)].concat(), vec![None; p.cores.n]);
            for (j, x) in all.iter_mut().filter(|x| stage == 0 || halt >> x.0 & 1 == 0) {
                now[*j] = Some(x.sign(&a, &e)?);
            }
            sent.push((d, now));
            let middle = |l: usize| ring::reduce_signed(Q as i64 / 2 - width * cells[stage * n + l] as i64);
            reply = Vec::new();
            wire::put_values(&mut reply, &(0..n).map(middle).collect::<Vec<_>>(), 23);
        }
        Ok(Shown { c: view.c, sent, reply })
    }

    /// The sums of the blocks with these openers only, by place. Where a signer has not sent on this view, its message
    /// on the first view stands in.
    pub fn sums(&self, on: &Shown, first: &Shown, openers: Set) -> Vec<(usize, u32)> {
        let (p, mut out) = (self.group().profile, Vec::new());
        let (parts, n) = (p.parts(self.signers()), p.cores.block());
        for (stage, (now, before)) in on.sent.iter().zip(&first.sent).enumerate() {
            let mut sums = vec![0; n];
            for &j in &self.w.signers {
                let Some(m) = now.1[j].as_ref().or(before.1[j].as_ref()) else { continue };
                let own: Vec<_> =
                    parts.iter().filter(|x| x.2 >> j & 1 == 1).flat_map(|x| x.0..x.0 + x.1).collect();
                let mut values = vec![0; own.len()];
                wire::add_wide(&mut values, &m[..wire::bytes(own.len(), 23)], 23, true);
                own.iter().zip(values).for_each(|(&l, x)| sums[l] = ring::add(sums[l], x as u32 % Q));
            }
            let places = parts.iter().filter(|x| x.2 & !openers == 0).flat_map(|x| x.0..x.0 + x.1);
            out.extend(places.map(|l| (stage * n + l, sums[l])));
        }
        out
    }

    /// What two views of one attempt give on the blocks with these openers.
    pub fn gap(&self, first: &Shown, second: &Shown, openers: Set) -> Gap {
        let both = self.sums(second, first, openers).into_iter().zip(self.sums(first, first, openers));
        Gap::new((&first.c, &second.c), both.map(|(x, y)| (x.0, ring::sub(x.1, y.1))).collect())
    }
}

/// The challenge of a view, for each stage the digest that its pads read and the messages, and the next reply.
pub struct Shown {
    pub c: Poly,
    pub sent: Vec<(Digest, Vec<Option<Vec<u8>>>)>,
    pub reply: Vec<u8>,
}

impl Shown {
    /// The same with the messages of these signers alone.
    pub fn of(&self, who: Set) -> Shown {
        let some = |sent: &[Option<Vec<u8>>]| {
            (0..sent.len()).map(|j| sent[j].clone().filter(|_| who >> j & 1 == 1)).collect()
        };
        Shown {
            c: self.c,
            sent: self.sent.iter().map(|x| (x.0, some(&x.1))).collect(),
            reply: self.reply.clone(),
        }
    }
}

/// Values of by times s_2, at places of a core.
pub struct Gap {
    by: Poly,
    values: Vec<(usize, u32)>,
}

impl Gap {
    /// The same from this place on.
    pub fn from(mut self, place: usize) -> Gap {
        self.values.retain(|x| x.0 >= place);
        self
    }

    /// From two challenges and the differences of the openings.
    pub fn new((first, second): (&Poly, &Poly), values: Vec<(usize, u32)>) -> Gap {
        Gap { by: core::array::from_fn(|i| ring::mul(Q - 16, ring::sub(second[i], first[i]))), values }
    }
}

/// The factors of the coefficients of x in coefficient r of v x.
pub fn factors(v: &Poly, r: usize) -> impl Iterator<Item = u32> {
    (0..256).map(move |x| if x <= r { v[r - x] } else { ring::sub(0, v[256 + r - x]) })
}

/// The entries of A as polynomials, column by column.
pub fn columns(a: &mldsa::Matrix) -> [[Poly; 6]; 5] {
    core::array::from_fn(|l| {
        let (mut e, mut t) = ([[0; 256]; 5], [[0; 256]; 6]);
        e[l][0] = 1;
        a.times(&e, &mut t);
        t
    })
}

/// The number of polynomials of s_2 that these gaps fix one by one, and whether five of them give a key that signs.
pub fn whole(g: &Group, gaps: &[Gap]) -> (usize, bool) {
    let mut found = Vec::new();
    for i in 0..6 {
        let rows = |x: &Gap| {
            let here = x.values.iter().filter(|v| v.0 / 256 == i);
            here.map(|v| (factors(&x.by, v.0 % 256).collect(), v.1)).collect::<Vec<_>>()
        };
        let (m, b): (Vec<_>, _) = gaps.iter().flat_map(rows).unzip();
        if let Some(s) = solve(m, b).filter(|x| x.iter().all(|&v| ring::centre(v).abs() <= 4)) {
            let mut rest = g.t()[i];
            ring::sub_assign(&mut rest, &s.try_into().unwrap());
            ring::ntt(&mut rest);
            found.push((i, rest));
        }
    }
    if found.len() < 5 {
        return (found.len(), false);
    }
    let mut s = vec![[0; 256]; 5];
    for x in 0..256 {
        let rows = found.iter().map(|y| (0..5).map(|l| g.matrix().rows[y.0][l][x]).collect()).collect();
        let column = solve(rows, found.iter().map(|y| y.1[x]).collect()).unwrap();
        (0..5).for_each(|l| s[l][x] = column[l]);
    }
    ring::vector_intt(&mut s, 5);
    (found.len(), forges(g.pk(), g.t(), s.as_flattened()))
}

/// Whether these gaps give a key that signs, as equations on s_1 by s_2 = t - A s_1. Equations on one polynomial of s_2
/// have rank 256 at most.
pub fn through_t(g: &Group, gaps: &[Gap]) -> bool {
    let count = |i: usize| gaps.iter().flat_map(|x| &x.values).filter(|v| v.0 / 256 == i).count();
    if (0..6).map(|i| count(i).min(256)).sum::<usize>() < 1280 {
        return false;
    }
    let (a, mut m, mut b) = (columns(g.matrix()), Vec::new(), Vec::new());
    for (x, i) in gaps.iter().flat_map(|x| (0..6).map(move |i| (x, i))) {
        let (by, known) =
            (a.map(|column| ring::multiply(&x.by, &column[i])), ring::multiply(&x.by, &g.t()[i]));
        for v in x.values.iter().filter(|v| v.0 / 256 == i) {
            m.push(by.iter().flat_map(|y| factors(y, v.0 % 256)).collect());
            b.push(ring::sub(known[v.0 % 256], v.1));
        }
    }
    solve(m, b).is_some_and(|s| forges(g.pk(), g.t(), &s))
}

/// The least count up to most at which a test holds, in words.
pub fn least(most: usize, test: impl FnMut(&usize) -> bool) -> String {
    (1..=most).find(test).map_or(format!("none up to {most}"), |k| k.to_string())
}
