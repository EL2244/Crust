//! A trusted party in place of a batch, for tests of signing. It computes in the clear, with exact sums of indices
//! for the adders, and shares the results. It serves profiles with one slot.
use crate::items::{Attempt, Item, Made, Order, Seen};
use crate::key::{SLOTS, slot};
use crate::party::Party;
use crate::profile::{CORE, Form, G, NONCE, Profile};
use mldsa::{Poly, Q, Stream, ring};
use seed_engine::fq::{self, F};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::program::members;
use seed_engine::small::Small;

/// Departures from an honest batch.
#[derive(Clone, Copy, Default)]
pub struct Twist {
    /// All summands, masks and dithers but the first, and the joint masks, sit at their low end (false) or high end.
    pub end: Option<bool>,
    /// A shift of the difference that nobody checks, or of J off its grid.
    pub shift: u32,
    /// The masks m_j are zero.
    pub no_mask: bool,
    /// All dithers of attempts are zero, as if they were known or old.
    pub no_dither: bool,
    /// The attempt with this number is void.
    pub void: Option<usize>,
}

/// The clear values of an attempt.
pub struct Clear {
    /// The nonce y.
    pub y: Vec<u32>,
    /// xi.
    pub xi: Vec<u32>,
    /// xi'.
    pub core: Vec<u32>,
    /// x, the core plus the public part.
    pub x: Vec<u32>,
    /// w_1.
    pub w1: Vec<u8>,
    /// The sum of the dithers of the core.
    pub dither: Vec<i64>,
}

struct Dealer {
    s: Stream,
    p: Profile,
    e: Small,
    who: Vec<usize>,
}

fn polys<const N: usize>(v: &[u32]) -> [Poly; N] {
    core::array::from_fn(|i| v[256 * i..256 * (i + 1)].try_into().unwrap())
}

impl Dealer {
    fn below(&mut self, m: u32) -> u32 {
        let mut b = [0; 8];
        self.s.squeeze(&mut b);
        ((u64::from_le_bytes(b) as u128 * m as u128) >> 64) as u32
    }

    /// A piece under m for number i of a sum.
    fn piece(&mut self, m: u32, i: usize, end: Option<bool>) -> u32 {
        match end {
            Some(high) if i > 0 => high as u32 * (m - 1),
            _ => self.below(m),
        }
    }

    fn residues(&mut self, v: &[u32]) -> Vec<Vec<u32>> {
        let mut out = vec![vec![0; v.len()]; self.who.len()];
        for c in (0..self.p.f + 1).rev() {
            let mut a = v.to_vec();
            if c > 0 {
                hash::residues(&mut self.s, &mut a);
            }
            for (row, &j) in out.iter_mut().zip(&self.who) {
                row.iter_mut().zip(&a).for_each(|(x, a)| *x = ring::add(ring::mul(*x, j as u32 + 1), *a));
            }
        }
        out
    }

    /// Points of bit number b of each value.
    fn bits(&mut self, v: &[u32], b: usize) -> Vec<Vec<u64>> {
        let (w, m) = (v.len() / 64, self.e.m);
        let mut plain = vec![0u64; m * w];
        v.iter().enumerate().for_each(|(l, x)| plain[l / 64] |= ((*x as u64 >> b) & 1) << (l % 64));
        let mut out = vec![plain; self.who.len()];
        let mut power = vec![1; self.who.len()];
        for _ in 0..self.p.f {
            let mut bytes = vec![0; 8 * m * w];
            self.s.squeeze(&mut bytes);
            let a: Vec<u64> = bytes.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            for (i, &j) in self.who.iter().enumerate() {
                power[i] = self.e.mul(power[i], j as u8 + 1);
                add_times(self.e, &mut out[i], &a, power[i]);
            }
        }
        out
    }

    fn whole(&mut self, x: &F, y: &K) -> Vec<(F, K)> {
        let first = self.residues(&x.0);
        let a: Vec<K> = (0..self.p.f).map(|_| K::draw(&mut self.s)).collect();
        let at =
            |j: usize| a.iter().fold(K::ZERO, |sum, a| sum.plus(a).times(&K::embed(self.e, j as u8 + 1)));
        first.iter().zip(&self.who).map(|(f, &j)| (F(f[..].try_into().unwrap()), at(j).plus(y))).collect()
    }

    /// A new item: its residues and indices, by place.
    fn item(&mut self, places: usize, top: usize, b: usize, end: Option<bool>) -> (Vec<u32>, Vec<u32>) {
        let (chain, groups) = (self.p.chain(), self.p.groups(places));
        let (matrix, complements) = chain.matrix();
        let (mut xi, mut index) = (vec![0; places], vec![0; places]);
        for group in 0..groups {
            let mut words = Vec::new();
            for i in 0..chain.summands {
                let x = self.below(Q);
                let mut big = (x + x / 1023).min((1 << 23) - 1);
                if let (Some(high), true) = (end, i > 0) {
                    big = (big >> (23 - b) << (23 - b)) + high as u32 * ((1 << (23 - b)) - 1);
                }
                let x = big - (big >> 10);
                words.push((x as i64, ((x.wrapping_neg() % (1 << top)) << b | big >> (23 - b)) as i64));
            }
            for r in (0..matrix.len()).filter(|r| r * groups + group < places) {
                let sum = |of: fn(&(i64, i64)) -> i64| {
                    words.iter().zip(&matrix[r]).map(|(w, e)| of(w) * *e as i64).sum::<i64>()
                };
                xi[r * groups + group] = sum(|w| w.0).rem_euclid(Q as i64) as u32;
                index[r * groups + group] = (sum(|w| w.1) - complements[r]).rem_euclid(1 << (b + top)) as u32;
            }
        }
        (xi, index)
    }
}

fn add_times(e: Small, out: &mut [u64], x: &[u64], a: u8) {
    let (w, mut column) = (x.len() / e.m, a);
    for c in 0..e.m {
        for d in (0..e.m).filter(|d| column >> d & 1 == 1) {
            (0..w).for_each(|i| out[d * w + i] ^= x[c * w + i]);
        }
        column = e.double(column);
    }
}

/// The residues behind the points of all parties of a set.
pub fn open(set: u32, points: &[&[u32]]) -> Vec<u32> {
    let mut out = vec![0; points[0].len()];
    for (j, x) in members(set).into_iter().zip(points) {
        let weight = fq::lagrange(set, j);
        out.iter_mut().zip(*x).for_each(|(o, x)| *o = ring::add(*o, ring::mul(weight, *x)));
    }
    out
}

/// The bits behind the planes of all parties of a set, one value for each lane.
pub fn open_bits(n: usize, set: u32, points: &[&[u64]]) -> Vec<u32> {
    let e = Small::of(n);
    let mut sum = vec![0; points[0].len()];
    for (j, x) in members(set).into_iter().zip(points) {
        add_times(e, &mut sum, x, e.lagrange(set, j));
    }
    assert!(sum[sum.len() / e.m..].iter().all(|x| *x == 0), "the value is a bit");
    (0..64 * sum.len() / e.m).map(|l| (sum[l / 64] >> (l % 64)) as u32 & 1).collect()
}

/// Runs a batch for the preparers, who have joined it, and gives what each holds, what the coordinator sees and the
/// clear values.
pub fn batch(
    parties: &[&Party],
    order: &Order,
    rid: &Digest,
    seed: &[u8; 32],
    twist: Twist,
) -> (Vec<Made>, Seen, Vec<Clear>) {
    let group = parties[0].group();
    let (p, who): (_, Vec<usize>) = (group.profile, parties.iter().map(|x| x.secrets().0.me).collect());
    let (signers, preparers) = (members(order.signers), who.iter().fold(0, |s, j| s | 1 << j));
    let place = |j: usize| who.iter().position(|x| *x == j).unwrap();
    let s = hash::oracle("nunatak-cores/ideal", &[seed, rid]);
    let mut d = Dealer { s, p, e: Small::of(p.n), who: who.clone() };
    let digest = ct::open(hash::digest("nunatak-cores/ideal-digest", &[rid]));
    let new = |_| Made { digest, items: Vec::new(), attempts: Vec::new() };
    let mut made: Vec<Made> = who.iter().map(new).collect();
    let (mut seen, mut clear) = (Seen { digest, g: Vec::new(), attempts: Vec::new() }, Vec::new());
    let (exact, t, n, ranges) = (p.form == Form::Exact, p.t(), p.block(), p.ranges());
    let (inv8, inv16) = (fq::inverse(8), fq::inverse(16));
    for (k, names) in order.attempts.iter().enumerate() {
        // The nonce, with its dithers, and the core with its top and middle digits.
        let (mut xi, mut g, mut u) = (Vec::new(), Vec::new(), Vec::new());
        let (mut core, mut kept) = (Vec::new(), Vec::new());
        for (part, name) in names.iter().enumerate() {
            if let Some(name) = name {
                let items: Vec<&Item> = parties.iter().map(|x| x.item(name).unwrap()).collect();
                let points = open(preparers, &items.iter().map(|x| &x.points[..]).collect::<Vec<_>>());
                if part == 0 {
                    (xi, g) = (points, items[0].g.clone());
                    u = signers.iter().map(|&j| items[place(j)].own.clone()).collect();
                    continue;
                }
                let digit = |i: usize| {
                    open_bits(p.n, preparers, &items.iter().map(|x| &x.bits[i][..]).collect::<Vec<_>>())
                };
                let mut value = vec![0; n];
                for i in 0..4 + p.middle {
                    let at = if i < 4 { p.middle + i } else { i - 4 };
                    value.iter_mut().zip(digit(i)).for_each(|(v, b)| *v |= b << at);
                }
                core.extend(points);
                kept.extend(value);
                continue;
            }
            let (mut bits, mut shown) = (Vec::new(), Vec::new());
            let points = if part == 0 {
                let (x, index) = d.item(NONCE, 3, p.nonce_digits, twist.end);
                u = (0..t).map(|j| (0..NONCE).map(|_| d.piece(8, j, twist.end) as u8).collect()).collect();
                let sum = |l: usize| u.iter().map(|u| u[l] as u32).sum::<u32>();
                g = (0..NONCE).map(|l| (((index[l] >> p.nonce_digits) + sum(l)) % 8) as u8).collect();
                for j in (0..t).filter(|_| exact) {
                    let wide: Vec<u32> = u[j].iter().map(|x| *x as u32).collect();
                    bits.extend((0..3).map(|e| d.bits(&wide, e)));
                }
                seen.g.push((k * names.len(), g.clone()));
                shown = g.clone();
                xi = x;
                d.residues(&xi)
            } else {
                let (x, index) = d.item(n, 4, p.block_digits, twist.end);
                let value: Vec<u32> = index.iter().map(|i| i >> (p.block_digits - p.middle)).collect();
                bits.extend((0..4).map(|e| d.bits(&value, p.middle + e)));
                bits.extend((0..p.middle).map(|e| d.bits(&value, e)));
                let both: Vec<u32> = value.iter().map(|v| v & v >> 1).collect();
                bits.extend((0..p.middle / 2).map(|e| d.bits(&both, 2 * e)));
                let points = d.residues(&x);
                core.extend(x);
                kept.extend(value);
                points
            };
            for (i, points) in points.into_iter().enumerate() {
                let own = signers
                    .iter()
                    .position(|j| *j == who[i] && part == 0)
                    .map_or(Vec::new(), |j| u[j].clone());
                let (bits, g) = (bits.iter().map(|b| b[i].clone()).collect(), shown.clone());
                let item = Item { rid: *rid, signers: order.signers, preparers, part, points, bits, g, own };
                made[i].items.push((k * names.len() + part, item));
            }
        }
        // Masks, dithers and the difference.
        let ([w, i, w2, i2], low) = if exact { (p.masks.map(|x| x as u32), 0) } else { ([9, 1, 9, 1], 4) };
        let mut draw = |m: u32, len: usize, low: i32, none: bool| -> Vec<Vec<i32>> {
            let one = |d: &mut Dealer, j| if none { 0 } else { d.piece(m, j, twist.end) as i32 - low };
            (0..t).map(|j| (0..len).map(|_| one(&mut d, j)).collect()).collect()
        };
        let (m, m2) = (draw(w, NONCE, low, twist.no_mask), draw(w2, CORE, low, false));
        let dither = draw(16, CORE, 0, twist.no_dither);
        let joint: Vec<u32> = (0..NONCE).map(|_| w * d.piece(i, 1, twist.end)).collect();
        let total = |v: &[Vec<i32>], l: usize| v.iter().map(|x| x[l] as i64).sum::<i64>();
        let y: Vec<u32> = (0..NONCE)
            .map(|l| {
                let centre = if exact { ranges[l / p.groups(NONCE)].centres.0 } else { 0 };
                let lift = xi[l] as i64 + g[l] as i64 - u.iter().map(|u| u[l] as i64).sum::<i64>();
                let first = ring::mul(ring::reduce_signed(lift), inv8) as i64;
                ring::reduce_signed(first - G - total(&m, l) - joint[l] as i64 + centre)
            })
            .collect();
        let mut ay = [[0; 256]; 6];
        group.a.times(&polys::<5>(&y), &mut ay);
        let (mut difference, mut top, mut w1) = (Vec::new(), Vec::new(), Vec::new());
        let mut void = twist.void == Some(k);
        for l in 0..CORE {
            let hidden = ring::mul(ring::reduce_signed(total(&dither, l) - core[l] as i64), inv16);
            let mut sum = ay[l / 256][l % 256] as i64
                + total(&m2, l)
                + (w2 * d.piece(i2, 1, twist.end)) as i64
                + hidden as i64;
            let j = if exact {
                sum += G / 2 - ranges[l % n / p.groups(n)].centres.1 + twist.shift as i64;
                difference.push(ring::reduce_signed(sum));
                ((((difference[l] as u64) << (p.middle + 5)) + Q as u64) / (2 * Q as u64)) as u32
            } else {
                let (mut last, r, drop) =
                    (ring::reduce_signed(sum + p.centre() as i64), p.cell_bits, p.cell_bits - 4 - p.middle);
                let mut cells = (1 << (r - 5)) + t as u32 / 2 + (1 << drop >> 1);
                for j in 0..t {
                    let term = if j + 1 < t { d.below(Q) } else { last };
                    last = ring::sub(last, term);
                    void |= term == Q - 1;
                    cells += term / ((Q - 1) >> r);
                }
                difference.push(((cells >> drop << drop) + twist.shift) % (1 << r));
                difference[l] >> drop
            };
            let mask = (1 << p.middle) - 1;
            let carry = ((kept[l] & mask) + (j & mask)) >> p.middle;
            top.push(((kept[l] >> p.middle) + carry + total(&dither, l) as u32) % 16);
            w1.push(((top[l] + (j >> p.middle)) % 16) as u8);
        }
        // Shares of W, of the joint mask and of the tags.
        let shares: Vec<_> = (0..4).map(|e| d.bits(&top, e)).collect();
        let joint = if i > 1 { d.residues(&joint) } else { vec![Vec::new(); who.len()] };
        let (mut first, mut second) = (polys::<5>(&xi), polys::<6>(&core));
        ring::vector_ntt(&mut first, 5);
        ring::vector_ntt(&mut second, 6);
        let values: Vec<F> = (0..SLOTS).map(|s| slot(&first, &second, s)).collect();
        let mut packed = vec![K::ZERO; 24];
        for l in 0..4 * CORE {
            packed[l / 256].0[l % 256 / 64] |= ((top[l % CORE] >> (l / CORE)) as u64 & 1) << (l % 64);
        }
        let (mut masks, mut shown) = (Vec::new(), Vec::new());
        for &v in &signers {
            let (share, x, y) = (parties[place(v)].secrets().0, F::draw(&mut d.s), K::draw(&mut d.s));
            shown.push((F::dot(&share.tag, &values).minus(&x), K::dot(&share.bit_tag, &packed).plus(&y)));
            masks.push(d.whole(&x, &y));
        }
        for (number, &j) in signers.iter().enumerate() {
            let i = place(j);
            made[i].attempts.push(Attempt {
                void,
                difference: difference.clone(),
                w: shares.iter().map(|s| s[i].clone()).collect(),
                zeta: masks.iter().map(|m| m[i].0).collect(),
                bit_zeta: masks.iter().map(|m| m[i].1).collect(),
                shown: shown[number],
                mask: m[number].clone(),
                joint: joint[i].clone(),
            });
        }
        seen.attempts.push((void, difference));
        let step = if exact { 16 } else { 16 * ((Q - 1) >> p.cell_bits) };
        let x = (0..CORE).map(|l| ring::add(core[l], ring::mul(step, seen.attempts[k].1[l]))).collect();
        clear.push(Clear { y, xi, core, x, w1, dither: (0..CORE).map(|l| total(&dither, l)).collect() });
    }
    (made, seen, clear)
}
