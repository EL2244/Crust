//! A trusted party in place of a batch, for tests of signing. It computes the outputs of a batch in the clear, by their
//! definitions, and shares them.
use crate::items::{Gate, Low, Made, Named, Near, Order, Origin, Part, Seen};
use crate::party::Party;
use crate::profile::{Code, G, GAMMA1, HIGH_ENTRIES, Kind, LOW, LOW_ENTRIES, Profile, Shape, in_turn};
use mldsa::{Q, Stream, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Terms;
use seed_engine::program::members;
use seed_engine::{Set, fp, fq};

/// Departures from plain draws.
#[derive(Clone, Default)]
pub struct Twist {
    /// Nonces modulo q for the first attempts, on their new parts.
    pub nonces: Vec<Vec<u32>>,
    /// The value of all gates.
    pub gate: Option<u32>,
    /// Each n takes its second name where it has one.
    pub second: bool,
    /// The attempt with this number gives no output.
    pub void: Option<usize>,
}

/// A slot in the clear.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    /// Its place, or None if it is empty.
    pub place: Option<usize>,
    /// The distance, if it is live.
    pub live: Option<i32>,
    /// Whether it holds the lone point.
    pub lone: bool,
}

/// A part in the clear.
#[derive(Clone)]
pub struct Sorted {
    /// Its slots.
    pub slots: Vec<Slot>,
    /// Whether it overflows.
    pub overflows: bool,
}

/// The clear values of a batch.
#[derive(Default)]
pub struct Clear {
    /// The nonce of each attempt.
    pub y: Vec<Vec<u32>>,
    /// The slots of its low part.
    pub low: Vec<Sorted>,
    /// The gates.
    pub gates: Vec<Vec<u32>>,
}

/// Whether the near places pass a cap of the tree.
pub fn overflows(shape: &Shape, near: &[bool]) -> bool {
    let mut counts: Vec<usize> = near.chunks(8).map(|b| b.iter().filter(|x| **x).count()).collect();
    let mut over = false;
    for (level, &fan) in shape.lists().0.iter().enumerate() {
        over |= counts.iter().any(|&c| c > shape.caps[level]);
        if level + 1 == shape.lists().0.len() {
            over |= (0..fan).any(|k| counts[..=k].iter().sum::<usize>() > shape.prefixes[k]);
        }
        counts = counts.chunks(fan).map(|c| c.iter().sum()).collect();
    }
    over
}

/// For each place whether it is near, its distance and whether it is the lone point.
fn sorted(kind: Kind, places: &[(bool, i32, bool)]) -> Sorted {
    let (shape, least) = (kind.shape(), if kind == Kind::Low { -509 } else { -508 });
    let overflows = overflows(&shape, &places.iter().map(|x| x.0).collect::<Vec<_>>());
    let near = places.iter().enumerate().filter(|x| x.1.0 && !overflows);
    let slot = |(n, &(_, a, lone)): (usize, &(bool, i32, bool))| Slot {
        place: Some(n),
        live: (a >= least && !lone).then_some(a),
        lone,
    };
    let mut slots: Vec<Slot> = near.map(slot).collect();
    slots.resize(shape.slots, Slot { place: None, live: None, lone: false });
    Sorted { slots, overflows }
}

/// The slots of a part of a nonce.
pub fn sort_nonce(kind: Kind, y: &[u32]) -> Sorted {
    let place = |&y: &u32| {
        let y = ring::centre(y);
        let a = if y <= 0 { y + GAMMA1 as i32 } else { y - GAMMA1 as i32 };
        ((-511..=512).contains(&a), a, false)
    };
    sorted(kind, &y.iter().map(place).collect::<Vec<_>>())
}

/// w_1 and the slots of the low part, from A y.
pub fn sort_low(w: &[u32]) -> (Vec<u32>, Sorted) {
    let place = |&w: &u32| {
        let x = ring::sub((Q - 1) / 2, ring::mul(16, w));
        let kappa = (x / 16) as i32;
        let a = if kappa < G as i32 / 2 { kappa } else { kappa - G as i32 };
        if x == Q - 1 { (15, (true, -1, true)) } else { (x % 16, (x <= 8191 || x >= Q - 8193, a, false)) }
    };
    let (w1, places): (Vec<_>, Vec<_>) = w.iter().map(place).unzip();
    (w1, sorted(Kind::Low, &places))
}

struct Dealer {
    s: Stream,
    p: Profile,
    terms: Terms,
    who: Vec<usize>,
}

impl Dealer {
    fn below(&mut self, m: u32) -> u32 {
        let mut b = [0; 8];
        self.s.squeeze(&mut b);
        ((u64::from_le_bytes(b) as u128 * m as u128) >> 64) as u32
    }

    /// Points modulo m, where value i lies in slot(i).
    fn residues(&mut self, v: &[u32], m: u32, slot: impl Fn(usize) -> usize) -> Vec<Vec<u32>> {
        let mut out = vec![vec![0; v.len()]; self.who.len()];
        for c in (0..self.p.f + 1).rev() {
            for i in 0..v.len() {
                let a = if c > 0 { self.below(m) } else { v[i] };
                for (row, &j) in out.iter_mut().zip(&self.who) {
                    row[i] = ((row[i] as u64 * (j + 1 + slot(i)) as u64 + a as u64) % m as u64) as u32;
                }
            }
        }
        out
    }

    fn bits(&mut self, v: &[bool], slot: usize) -> Vec<Vec<u64>> {
        let (e, w) = (self.terms.small(), v.len().div_ceil(64));
        let mut plain = vec![0u64; e.m * w];
        v.iter().enumerate().for_each(|(l, &x)| plain[l / 64] |= (x as u64) << (l % 64));
        let (mut out, mut power) = (vec![plain; self.who.len()], vec![1; self.who.len()]);
        for _ in 0..self.p.f {
            let mut bytes = vec![0; 8 * e.m * w];
            self.s.squeeze(&mut bytes);
            let word = |(i, c): (usize, &[u8])| {
                let spare = if i % w + 1 == w { (64 * w - v.len()) as u32 } else { 0 };
                u64::from_le_bytes(c.try_into().unwrap()) >> spare
            };
            let a: Vec<u64> = bytes.chunks(8).enumerate().map(word).collect();
            for (i, &j) in self.who.iter().enumerate() {
                power[i] = e.mul(power[i], (j as u8 + 1) ^ self.terms.slot(slot));
                e.add_scaled(&mut out[i], &a, w, power[i]);
            }
        }
        out
    }

    fn near(&mut self, kind: Kind, index: usize, slot: usize, part: &Sorted, second: bool) -> Vec<Near> {
        let (shape, p) = (kind.shape(), self.p);
        let (count, rows, inner) = (shape.slots, shape.rows(), 1 << shape.inner);
        let (mut a, mut b, mut zeta) = (vec![0; count * rows], vec![0; count * inner], Vec::new());
        let (mut high, mut low) = (vec![false; count * HIGH_ENTRIES], vec![false; count * LOW_ENTRIES]);
        for (j, s) in part.slots.iter().enumerate() {
            let place = s.place.unwrap_or(0);
            (a[rows * j + place / inner], b[inner * j + place % inner]) = (1, 1);
            zeta.push(self.below(fp::MOD));
            let mut n = (s.live.unwrap_or(0) - zeta[j] as i32).rem_euclid(fp::MOD as i32) as usize;
            if n + 1021 < 1088 && (second || self.below(2) == 1) {
                n += 1021;
            }
            (high[count * (n / 32) + j], low[count * (n % 32) + j]) = (s.live.is_some(), true);
        }
        let lambda: Vec<bool> =
            part.slots.iter().enumerate().map(|(j, s)| s.lone || (j == 0 && part.overflows)).collect();
        let a = self.residues(&a, fp::MOD, |i| p.short_slot(index, i / rows));
        let b = self.residues(&b, fp::MOD, |i| p.short_slot(index, i / inner));
        let zeta = self.residues(&zeta, fp::MOD, |i| p.short_slot(index, i));
        let (lambda, high, low) = (self.bits(&lambda, slot), self.bits(&high, slot), self.bits(&low, slot));
        let one = |i: usize| Near {
            slot,
            a: a[i].clone(),
            b: b[i].clone(),
            zeta: zeta[i].clone(),
            lambda: lambda[i].clone(),
            high: high[i].clone(),
            low: low[i].clone(),
        };
        (0..self.who.len()).map(one).collect()
    }
}

/// The residues modulo q in a slot behind the points of all parties of a set.
pub fn open(set: Set, slot: usize, points: &[&[u32]]) -> Vec<u32> {
    let mut out = vec![0; points[0].len()];
    for (j, x) in members(set).into_iter().zip(points) {
        let weight = fq::lagrange_at(set, j, slot);
        out.iter_mut().zip(*x).for_each(|(o, x)| *o = ring::add(*o, ring::mul(weight, *x)));
    }
    out
}

/// Runs a batch for the preparers, who have joined it, and gives what each holds, what the coordinator sees and the
/// clear values.
pub fn batch(
    parties: &[&Party],
    order: &Order,
    rid: &Digest,
    seed: &[u8; 32],
    twist: &Twist,
) -> (Vec<Made>, Seen, Clear) {
    let (group, terms) = (parties[0].group(), parties[0].secrets().1.terms);
    let (p, who): (_, Vec<usize>) = (group.profile, parties.iter().map(|x| x.secrets().0.me).collect());
    let preparers: Set = who.iter().map(|j| 1 << j).sum();
    let mut d = Dealer { s: hash::oracle("yedoma/ideal", &[seed, rid]), p, terms, who: who.clone() };
    let digest = ct::open(hash::digest("yedoma/ideal-digest", &[rid]));
    let origin = |index| Origin { rid: *rid, index, preparers, online: order.online };
    let new = |_| Made { digest, kept: vec![], fresh: vec![], attempts: vec![], gates: vec![] };
    let (mut made, mut clear): (Vec<Made>, _) = (who.iter().map(new).collect(), Clear::default());
    let mut values = [Vec::new(), Vec::new()];
    for (side, list) in [&order.kept, &order.fresh].into_iter().enumerate() {
        let (kind, from) = [(Kind::Kept, 0), (Kind::Fresh, 768)][side];
        for (i, &new) in list.iter().enumerate() {
            let places = kind.shape().places;
            let mut y: Vec<u32> = (0..places).map(|_| ring::sub(d.below(2 * GAMMA1), GAMMA1 - 1)).collect();
            let user = order.attempts.iter().position(|a| a[side] == Named::New(i));
            if let Some(planted) = user.and_then(|k| twist.nonces.get(k)) {
                y.copy_from_slice(&planted[from..from + places]);
            }
            let (index, slot) = (order.index(kind, i), p.bit_slot(i, list.len()));
            let near = d.near(kind, index, slot, &sort_nonce(kind, &y), twist.second);
            let points = d.residues(&y, Q, |_| new.slot);
            let leaders =
                if let Code::Leaders(f) = p.code() { in_turn(preparers, new.turn, f) } else { vec![] };
            let xi: Vec<Vec<u32>> =
                leaders.iter().map(|_| (0..places).map(|_| d.below(Q)).collect()).collect();
            let shared: Vec<_> = xi.iter().map(|x| d.residues(x, Q, |_| new.slot)).collect();
            let rest: Vec<u32> =
                (0..places).map(|l| xi.iter().fold(y[l], |s, x| ring::sub(s, x[l]))).collect();
            for (k, (near, y)) in near.into_iter().zip(points).enumerate() {
                let summands = shared.iter().map(|x| x[k].clone()).collect();
                let own = match leaders.iter().position(|&j| j == who[k]) {
                    Some(at) => xi[at].clone(),
                    None if leaders.is_empty() => Vec::new(),
                    None => rest.clone(),
                };
                let part = Some(Part { origin: origin(index), kind, new, y, summands, own, near });
                let into = &mut made[k];
                [&mut into.kept, &mut into.fresh][side].push(part);
            }
            values[side].push(y);
        }
    }
    for (k, names) in order.attempts.iter().enumerate() {
        let mut y = Vec::new();
        for side in 0..2 {
            y.extend(match names[side] {
                Named::New(i) => values[side][i].clone(),
                Named::Carried(name) => {
                    let parts: Vec<&Part> = parties.iter().map(|x| x.part(&name).unwrap()).collect();
                    open(preparers, parts[0].new.slot, &parts.iter().map(|x| &x.y[..]).collect::<Vec<_>>())
                }
            });
        }
        let (mut w, index) = ([[0; 256]; 6], order.index(Kind::Low, k));
        group.a.times(y.as_chunks().0, &mut w);
        let (w1, part) = sort_low(w.as_flattened());
        let near = d.near(Kind::Low, index, p.bit_slot(k, order.attempts.len()), &part, twist.second);
        let range = |s| {
            let (first, count) = p.top(s);
            let bits: Vec<bool> =
                (0..4 * count).map(|l| w1[first + l % count] >> (l / count) & 1 == 1).collect();
            d.bits(&bits, s)
        };
        let top: Vec<_> = (0..p.slots).map(range).collect();
        for (i, near) in near.into_iter().enumerate() {
            let low = Low { origin: origin(index), w1: top.iter().map(|t| t[i].clone()).collect(), near };
            made[i].attempts.push((twist.void != Some(k)).then_some(low));
        }
        clear.y.push(y);
        clear.low.push(part);
    }
    for g in 0..order.gates {
        let draw = |_| twist.gate.unwrap_or_else(|| (0..=p.f).map(|_| d.below(1024)).sum());
        let m: Vec<u32> = (0..LOW).map(draw).collect();
        for (i, m) in d.residues(&m, Q, |_| 0).into_iter().enumerate() {
            made[i].gates.push(Gate { origin: origin(order.gate(g)), m });
        }
        clear.gates.push(m);
    }
    let (kept, fresh) = (vec![true; order.kept.len()], vec![true; order.fresh.len()]);
    let attempts = (0..order.attempts.len()).map(|k| twist.void != Some(k)).collect();
    (made, Seen { rid: *rid, digest, kept, fresh, attempts }, clear)
}
