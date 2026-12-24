//! What a thief computes from process seeds, answers and the log, on a plan with one keyed view, and the judge. A play
//! that includes this file also includes shared/rules.rs as shared, and the driver of varve-keys as common.
#![allow(dead_code)]
use crate::common::{Calm, Draft, Faults, World, keys};
use crate::shared::*;
use harness::Meter;
use harness::seed::Seeds;
use std::collections::BTreeMap;
use varve::deal::{Frame, ROWS, Sharing, coins};
use varve::ext::{self, CAPSULE, VERIFYING};
use varve::hash::{self, DIGEST};
use varve::setup::{COIN, WIDTH};
use varve::source::Source;
use varve::{Carry, Plan, Setup, Step, Table, count, field, log, open, table};
use varve_keys::Keys;

/// Views 1 and 3 are plain, and view 2 is keyed.
pub const PLAN: Plan = Plan { views: 3, spare: 0, first: KEYED, every: 1, count: 1, timely: false };
pub const KEYED: usize = 2;
const MESSAGE: [u8; 32] = [3; 32];

pub fn world(n: usize) -> World {
    World::new(n, PLAN, Seeds::Fixed("adaptive"))
}

pub fn span(from: usize, to: usize) -> Vec<u16> {
    (from as u16..=to as u16).collect()
}

/// One round of several branches that read the same posts.
pub fn round(w: &World, branches: &mut [&mut Branch], shown: &Posts) -> Posts {
    let each = branches.iter_mut().map(|b| b.round(w, |_| shown.clone()));
    each.reduce(|a, b| filled(&a, &b)).unwrap()
}

/// What anyone reads off the joins.
pub fn frame_of(s: &Setup, joins: &Posts) -> Frame {
    let bytes = log::deliver(joins, 1);
    let posts = log::read(s.n, &s.keys, &s.sid, Step::Join as u8, 1, &bytes).unwrap();
    let mut frame = count::frame(s.n, &s.sid, 2 * VERIFYING, &posts, &bytes);
    frame.sharings.push(Sharing { degree: s.f, len: s.plan.pairs_len() + COIN, zero: false });
    frame
}

/// The number of complaints in a statement.
pub fn complaints(statement: &[u8]) -> usize {
    let body = Draft::of(0, [0; DIGEST], statement).body;
    body.chunks(1 + DIGEST).filter(|entry| entry[0] == count::COMPLAINT).count()
}

/// The points of each dealing that the thief has found. Each has passed a public check.
pub struct Loot<'a> {
    s: &'a Setup,
    frame: &'a Frame,
    deals: &'a Posts,
    known: BTreeMap<u16, Points>,
}

impl<'a> Loot<'a> {
    pub fn new(s: &'a Setup, frame: &'a Frame, deals: &'a Posts) -> Loot<'a> {
        Loot { s, frame, deals, known: BTreeMap::new() }
    }

    /// The coins of a capsule open the part of j. It says whether they pass.
    fn reopen(&mut self, dealer: u16, j: u16, m: &[u8; 32]) -> bool {
        let d = Draft::of(dealer, self.frame.run, &self.deals[dealer as usize - 1]);
        let digests: Vec<_> = d.parts.iter().map(|part| log::part_digest(part)).collect();
        let (sums, rest) = (self.frame.sums(&d.body).unwrap(), &d.parts[j as usize - 1][CAPSULE..]);
        let point = self.frame.reopen(dealer, j, &digests, &sums, m, rest);
        point.map(|p| self.known.entry(dealer).or_default().insert(j, p[0].to_vec())).is_some()
    }

    /// A string that may be the seed of a process opens the parts to its owner and those from it.
    pub fn seed(&mut self, seed: &Source) {
        let (me, bound) = (seed.owner(), seed.under(&self.frame.run));
        let dealt = |j: &&u16| !self.deals[**j as usize - 1].is_empty();
        for &j in self.frame.members.iter().filter(|&&j| j != me).filter(dealt) {
            if let Some(point) = received(self.frame, j, &self.deals[j as usize - 1], me, seed) {
                self.known.entry(j).or_default().insert(me, point);
            }
            if dealt(&&me) {
                self.reopen(me, j, &coins(&bound, j));
            }
        }
    }

    /// Values that may be the points of j in some dealing. They are kept if, beside f known points, they give a pad
    /// and a mask that meet the check value of the dealer in row 1.
    pub fn guess(&mut self, t: &Table, j: u16, values: &[u16]) {
        let (s, checks) = (self.s, leaf(self.s, t, 1));
        for (dealer, check) in t.head.dealers.iter().zip(checks.chunks(WIDTH)) {
            let known = self.known.entry(*dealer).or_default();
            let others = known.clone().into_iter().filter(|p| p.0 != j).take(s.f);
            let (xs, rows): (Vec<_>, Vec<_>) = others.chain([(j, values.to_vec())]).unzip();
            let zero = field::through(&xs, &rows, s.plan.pairs_len(), 0);
            if table::tag(&t.head.coin, &zero[..WIDTH], &zero[s.plan.mask_at(1)..][..WIDTH]) == check {
                known.insert(j, values.to_vec());
            }
        }
    }

    /// Reads the posts that are answers. It gives the number of answers that pass.
    pub fn answers(&mut self, posts: &Posts) -> usize {
        let mut passed = 0;
        for (dealer, post) in (1..).zip(posts).filter(|(_, post)| !post.is_empty()) {
            let d = Draft::of(dealer, self.frame.run, post);
            let mut rest = if d.step == Step::Answer as u8 { &d.body[..] } else { &[] };
            while !rest.is_empty() {
                passed += usize::from(self.reopen(dealer, rest[0] as u16, rest[1..33].try_into().unwrap()));
                rest = &rest[37 + u32::from_le_bytes(rest[33..37].try_into().unwrap()) as usize..];
            }
        }
        passed
    }

    /// The point P(j) of row u for each counted dealer j of whose dealing f + 1 points are known.
    pub fn points(&self, t: &Table, u: usize) -> Points {
        let (s, len, values) = (self.s, self.s.plan.pad_len(u), leaf(self.s, t, u));
        let point = |(at, &j): (usize, &u16)| {
            let (xs, rows): (Vec<_>, Vec<_>) = self.known.get(&j)?.clone().into_iter().take(s.f + 1).unzip();
            let zero = (xs.len() > s.f).then(|| field::through(&xs, &rows, s.plan.pairs_len(), 0))?;
            let mut pad = zero[s.plan.pad_at(u)..][..len].to_vec();
            if at >= s.t {
                field::add_assign(
                    &mut pad,
                    &values[WIDTH * t.head.dealers.len() + len * (at - s.t)..][..len],
                );
            }
            Some((j, pad))
        };
        t.head.dealers.iter().enumerate().filter_map(point).collect()
    }
}

/// The values k to k + 20 of P(j) in row u, for each dealer whose check value also shows under a second coin. They
/// are right if the gap of the coins reads these values alone, as each gap does on a plain row at k = 0. A singular
/// gap gives no point.
pub fn window(
    s: &Setup,
    t: &Table,
    (u, k): (usize, usize),
    coin: &[u16],
    other: impl Fn(u16) -> Option<Vec<u16>>,
) -> Points {
    let (values, dealers, mut gap) = (leaf(s, t, u), &t.head.dealers, t.head.coin.clone());
    field::sub_assign(&mut gap, coin);
    let point = |(at, &j): (usize, &u16)| {
        let mut y = values[WIDTH * at..][..WIDTH].to_vec();
        field::sub_assign(&mut y, &other(j)?);
        let mut pad = undo(&gap[k..], &y)?;
        if at >= s.t {
            field::add_assign(
                &mut pad,
                &values[WIDTH * dealers.len() + s.plan.pad_len(u) * (at - s.t) + k..],
            );
        }
        Some((j, pad))
    };
    dealers.iter().enumerate().filter_map(point).collect()
}

/// The check value of dealer j in row u, in a list that was opened with all parties as dealers.
pub fn check_at(s: &Setup, t: &Table, list: &[u16], u: usize, j: u16) -> Option<Vec<u16>> {
    let row: usize = (1..u).map(|v| t.head.own_len(s, v)).sum();
    Some(list[row + WIDTH * (j as usize - 1)..][..WIDTH].to_vec())
}

/// The values that corrupt party j deals as the crate does, with the blinding values last.
pub fn values_of(corrupt: &Corrupt, frame: &Frame, j: u16) -> Vec<u16> {
    let (w, bound) = (corrupt.0, corrupt.seed(j).under(&frame.run));
    let own = hash::own(&w.seeds.get("secret", j as usize - 1, 0));
    [
        &table::pairs(&w.setup, &frame.run, j, 0, &own)[..],
        &bound.values(4, 0, COIN),
        &bound.values(2, 0, ROWS),
    ]
    .concat()
}

/// A dealing among all parties, written out from the specification, on any values at 0 and any coins.
pub struct Dealing {
    rows: Vec<Vec<u16>>,
    pub parts: Posts,
    pub own: Vec<u16>,
}

impl Dealing {
    pub fn new(frame: &Frame, me: u16, zero: Vec<u16>, coins: impl Fn(u16) -> [u8; 32]) -> Dealing {
        let (len, n) = (zero.len(), frame.n as u16);
        let streamed = (1..=frame.sharings[0].degree as u16).map(|k| (me - 1 + k) % n + 1);
        let nodes: Vec<u16> = [0].into_iter().chain(streamed).collect();
        let capsule = |j: u16| ext::encapsulate(&frame.keys[j as usize - 1], &coins(j)).unwrap();
        let stream = |j: u16| hash::stream(&frame.run, 0, me as u8, j as u8, &capsule(j).1, len);
        let rows: Vec<_> = [zero].into_iter().chain(nodes[1..].iter().map(|&j| stream(j))).collect();
        let part = |j: u16| {
            let mut point = field::through(&nodes, &rows, len, j);
            field::sub_assign(&mut point, &stream(j));
            [capsule(j).0, if nodes.contains(&j) { Vec::new() } else { open::packed(&point) }].concat()
        };
        let parts = (1..=n).map(|j| if j == me { Vec::new() } else { part(j) }).collect();
        Dealing { own: field::through(&nodes, &rows, len - ROWS, me), rows, parts }
    }

    /// The response on its polynomials under the weights of these parts.
    pub fn response(&self, frame: &Frame, me: u16, parts: &Posts) -> Vec<u8> {
        let len = self.own.len();
        let digests: Vec<_> = parts.iter().map(|part| log::part_digest(part)).collect();
        let weights = hash::weigh(&frame.run, 0, me as u8, &digests, len + ROWS - 1);
        let sum = |row: &Vec<u16>| {
            let mut out = field::hankel::<ROWS>(&weights, &row[..len]);
            field::add_assign(&mut out, &row[len..]);
            out
        };
        open::packed(&self.rows.iter().flat_map(sum).collect::<Vec<_>>())
    }
}

/// The points of a, and those of b where a has none.
pub fn joined(a: Points, mut b: Points) -> Points {
    b.extend(a);
    b
}

/// What the live processes hand on to the phase that makes the keys.
pub fn carries(n: usize, branches: &mut [&mut Branch]) -> Vec<Option<Carry>> {
    let mut out: Vec<_> = (0..n).map(|_| None).collect();
    for (j, m) in branches.iter_mut().flat_map(|b| &mut b.members) {
        out[*j as usize - 1] = m.as_mut().and_then(|m| m.take_carry());
    }
    out
}

/// The phase on a log that shows all posts to all. It gives keys whose root T parties signed, if any.
pub fn phase(w: &World, t: &Table, carries: Vec<Option<Carry>>) -> Option<Keys> {
    phase_on(w, t, carries, &mut Calm)
}

/// The same on a log that may drop posts.
pub fn phase_on(w: &World, t: &Table, carries: Vec<Option<Carry>>, log: &mut dyn Faults) -> Option<Keys> {
    let (made, proof, _) = keys(&mut Meter::new(w.setup.n), w, t, carries, log)?;
    assert!(varve_keys::certified(&w.setup, &t.root(), &made.root(), &proof));
    Some(made)
}

/// The judge: whether this packed secret opens a message that an outsider seals to the keyed view.
pub fn opens(s: &Setup, made: &Keys, candidate: &[u16]) -> bool {
    let key = made.keys[0].as_ref().unwrap();
    let sealed = key.seal(s, b"", &MESSAGE, 0, &[4; 32]).unwrap();
    key.open(candidate).and_then(|opened| opened.unseal(b"", &sealed)) == Some(MESSAGE)
}

/// The judge: P(0) of row u, from the passing fields of T parties.
pub fn truth(w: &World, t: &Table, joins: &[u8], u: usize) -> Vec<u16> {
    let s = &w.setup;
    let (xs, rows): (Vec<_>, Vec<_>) = lasting(w, &span(1, s.n), t, joins, u).into_iter().take(s.t).unzip();
    assert_eq!(xs.len(), s.t);
    field::through(&xs, &rows, s.plan.pad_len(u), 0)
}

/// The judge: the true points among those claimed for each row, and the seeds that the claims give. A claim on a
/// point may hold the head alone.
pub fn gains(w: &World, t: &Table, joins: &[u8], read: impl Fn(usize) -> Points) -> String {
    let s = &w.setup;
    let is_true =
        |u: usize, j, p: &[u16]| point_of(w, t, joins, j, u as u64).is_some_and(|x| x.starts_with(p));
    let points = [1, 2, 3].map(|u| read(u).iter().filter(|(j, p)| is_true(u, **j, p)).count());
    let seed = |u: usize| claim(s, t, u as u64, &read(u)) == seed_of(t, u as u64, &truth(w, t, joins, u));
    format!(
        "points of rows 1 to 3 {points:?}, needed {}, seeds {}",
        s.t,
        [1, 2, 3].map(|u| yes(seed(u))).join(" ")
    )
}

/// Whether these points of the keyed row, beside the public offset, open the sealed message.
pub fn sealed(s: &Setup, made: &Option<Keys>, points: Points) -> &'static str {
    let Some(made) = made else { return "no key is made" };
    let len = s.plan.pad_len(KEYED);
    let (xs, mut rows): (Vec<_>, Vec<_>) = points.into_iter().take(s.t).unzip();
    rows.iter_mut().for_each(|row| row.resize(len, 0));
    let secret = made.keys[0].as_ref().unwrap().released(&field::through(&xs, &rows, len, 0)).unwrap();
    if opens(s, made, &secret) { "sealed message read" } else { "sealed message not read" }
}
