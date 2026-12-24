//! A trusted party in place of a batch, for tests. It draws from the alias tables of a batch, and deals all points.
use crate::items::{Attempt, Kit, LABEL, Made, Nonce, Order};
use crate::key::Share;
use crate::lab;
use crate::profile::{BOTH, CIRCLE, Form, GAMMA, PLACES, Profile, Row};
use crate::tables::{self, Table};
use mldsa::{Q, Stream};
use seed_engine::hash::Digest;
use seed_engine::program::members;
use seed_engine::{fq, gr, hash, large, lifts};

/// What a batch holds in the clear.
pub struct Clear {
    /// x of each attempt, 2,816 values.
    pub x: Vec<Vec<i64>>,
    /// mu of each attempt.
    pub mu: Vec<Vec<u64>>,
    /// The mask and the verdict bits of each kit.
    pub kits: Vec<(u64, Vec<u8>)>,
}

fn word(s: &mut Stream) -> u64 {
    let mut b = [0; 8];
    s.squeeze(&mut b);
    u64::from_le_bytes(b)
}

/// A value of an alias table.
fn pick(table: &Table, s: &mut Stream) -> u64 {
    let (cell, fair) = (word(s) % table.cells.len() as u64, word(s) >> (64 - table.bits));
    let (threshold, alias) = table.cells[cell as usize];
    if fair < threshold { cell } else { alias as u64 }
}

/// Points of degree f modulo m with these values at the point -at.
fn shared(p: &Profile, m: u64, at: usize, values: &[u64], s: &mut Stream) -> Vec<Vec<u64>> {
    let mut out = vec![vec![0; values.len()]; p.n];
    for (d, i) in (0..=p.f).flat_map(|d| (0..values.len()).map(move |i| (d, i))) {
        let c = if d < p.f { word(s) % m } else { values[i] };
        for j in 0..p.n {
            out[j][i] = ((out[j][i] as u128 * (j + 1 + at) as u128 + c as u128) % m as u128) as u64;
        }
    }
    out
}

/// Planes of points modulo 2^n with these values at a slot.
fn in_ring(p: &Profile, n: usize, slot: usize, values: &[i64], s: &mut Stream) -> Vec<Vec<u64>> {
    let (e, mut out) = (p.small(), vec![vec![0u64; p.small().m * values.len()]; p.n]);
    for d in 0..=p.f {
        let value = |i: usize| values.get(i).map_or(0, |x| *x as u64);
        let next: Vec<u64> = (0..out[0].len()).map(|i| if d < p.f { word(s) } else { value(i) }).collect();
        for j in 0..p.n {
            let (mut sum, at) = (next.clone(), gr::sub(&gr::lift(j as u8 + 1), &gr::lift(p.slot(slot))));
            gr::add_scaled(e, &mut sum, &out[j], &at, n);
            lifts::cut(&mut sum, n);
            out[j] = sum;
        }
    }
    out
}

/// The variance of the table of a part.
#[allow(clippy::float_arithmetic)]
pub fn variance(p: &Profile, part: usize) -> f64 {
    (if p.row == Row::Small { 6.8 } else { 8.0 }) / if part == 0 { 3.0 } else { 1.0 }
}

/// The circle L in nats.
#[allow(clippy::float_arithmetic)]
pub fn circle(p: &Profile) -> f64 {
    #[cfg(feature = "levers")]
    let p = &p.with_levers(0);
    4f64.powi(p.ring(0) as i32) / (variance(p, 0) * p.scale(0) as f64 * Q as f64)
}

/// x, or twice x on half integers.
pub fn nonce(p: &Profile, s: &mut Stream) -> Vec<i64> {
    #[cfg(not(feature = "levers"))]
    let (cells, half) = (tables::constants(p.row).cells, 0);
    #[cfg(feature = "levers")]
    let half = p.pulls(crate::levers::HALF) as i64;
    #[cfg(feature = "levers")]
    let cells = match p.pulls(crate::levers::SHARED) {
        true => tables::levers::tables(p.row, half == 1).map(|x| x.cells),
        false => tables::constants(p.row).cells,
    };
    let place = |i: usize| ((pick(&cells[(i >= PLACES[0]) as usize], s) as i64) << half) + half;
    let sizes: Vec<i64> = (0..BOTH).map(place).collect();
    sizes.iter().map(|x| if word(s) & 1 == 0 { *x } else { -x }).collect()
}

/// The coin of a kit: E_lo, from one fair bit and its digits, and E_hi up to the last value that a verdict bit reads.
pub fn coin(p: &Profile, s: &mut Stream) -> (u64, usize) {
    let (k, mut low, mut at) = (tables::constants(p.row), word(s) & 1, 1);
    for digit in &k.digits {
        low |= pick(digit, s) << at;
        at += digit.index();
    }
    (low, (pick(&k.top, s) as usize).min(p.cells() - 1 - p.ahead()))
}

/// The verdict bits for o and E_hi.
pub fn verdicts(p: &Profile, o: u64, high: usize) -> Vec<u8> {
    let (g, cell, back) = (p.cells(), (o >> (CIRCLE - p.cell_bits())) as usize, p.cells() - 1 - p.ahead());
    (0..g).map(|j| ((cell + g - j + back) % g + high >= back) as u8).collect()
}

fn narrow(v: &[u64]) -> Vec<u32> {
    v.iter().map(|x| *x as u32).collect()
}

/// What each holder has at the pass of a batch under the key s. Seeds, coins and blinds still come from rid.
pub fn batch(shares: &[Share], s: &[i32], order: Order, rid: &Digest, digest: &Digest) -> (Vec<Made>, Clear) {
    let (p, mut r) = (&shares[0].group.profile, hash::oracle("frazil/lab", &[rid, digest]));
    let (m, n, two, e) = (p.modulus(), p.ring(0), p.form == Form::Two, p.small());
    let scaled = |x: u64, from: u64| {
        ((2 * m as u128 * x as u128 + from as u128) / (2 * from as u128) % m as u128) as u64
    };
    let values: Vec<u64> = (0..two as usize * LABEL * p.n).map(|_| word(&mut r) % m).collect();
    let mut out: Vec<_> = (shared(p, m, 0, &values, &mut r).iter().enumerate())
        .map(|(j, steps)| {
            let own_step = narrow(&values[two as usize * LABEL * j..][..two as usize * LABEL]);
            let (nonces, attempts, kits) = Default::default();
            Made { order, rid: *rid, digest: *digest, nonces, attempts, kits, steps: narrow(steps), own_step }
        })
        .collect();
    let (mut clear, gamma) = (Clear { x: Vec::new(), mu: Vec::new(), kits: Vec::new() }, lab::gamma(s));
    for a in 0..order.attempts {
        let (x, slot, mut u) = (nonce(p, &mut r), a % p.slots, vec![0i64; 256]);
        for (at, i) in (0..BOTH).flat_map(|at| (0..256).map(move |i| (at, i))) {
            let (b, twice) = (at % 256, 1 + (at >= PLACES[0]) as i64);
            u[i] += twice * s[at] as i64 * x[at - b + (b + i) % 256] * if b + i < 256 { 1 } else { -1 };
        }
        let u: Vec<u64> = u.iter().map(|v| scaled(*v as u64 & gr::mask(n), 1 << n)).collect();
        let high = |g: &i64| large::mul(p.factor(), (g + large::P as i64) as u64 % large::P);
        let g: Vec<u64> = gamma[..two as usize * GAMMA].iter().map(|g| scaled(high(g), large::P)).collect();
        let mu: Vec<u64> = (0..PLACES[0]).map(|_| word(&mut r) % Q as u64).collect();
        let labels: Vec<u64> = (0..two as usize * LABEL * (p.f + 1)).map(|_| word(&mut r) % m).collect();
        let (mut packed, all) = (vec![vec![0; p.bundles()]; p.n], members(p.garblers(order.turn, a)));
        for lane in 0..p.lanes() {
            let part: Vec<u64> = mu.iter().skip(lane).step_by(p.lanes()).copied().collect();
            for (j, points) in shared(p, Q as u64, lane + 1, &part, &mut r).iter().enumerate() {
                let others = (0..p.lanes()).filter(|l| *l != lane);
                let gap = |l: usize| fq::inverse((Q + l as u32 - lane as u32) % Q) as u64;
                let weight = others.fold(1, |w, l| w * (j + l + 2) as u64 % Q as u64 * gap(l) % Q as u64);
                (0..points.len()).for_each(|t| packed[j][t] = (packed[j][t] + weight * points[t]) % Q as u64);
            }
        }
        let parts =
            [in_ring(p, n, slot, &x[..PLACES[0]], &mut r), in_ring(p, n - 1, slot, &x[PLACES[0]..], &mut r)];
        let points =
            [(&mu, Q as u64), (&u, m), (&g, m), (&labels, m)].map(|(v, m)| shared(p, m, 0, v, &mut r));
        for j in 0..p.n {
            let rank = all.iter().position(|g| *g == j && two);
            let own = rank.map_or(Vec::new(), |g| narrow(&labels[LABEL * g..][..LABEL]));
            let (x, mask) = ([parts[0][j].clone(), parts[1][j].clone()], narrow(&points[0][j]));
            out[j].nonces.push(Nonce {
                slot,
                x,
                mask,
                own,
                #[cfg(feature = "sealed")]
                seed: None,
            });
            let (u, gamma, labels) = (points[1][j].clone(), points[2][j].clone(), narrow(&points[3][j]));
            out[j].attempts.push(Attempt { packed: narrow(&packed[j]), u, gamma, labels });
        }
        clear.x.push(x);
        clear.mu.push(mu);
    }
    for y in 0..order.made_kits(p) {
        let (mask, slot) = (word(&mut r) % m, y % p.slots);
        let rho = ((((mask as u128) << CIRCLE) + (word(&mut r) % m) as u128) / m as u128) as u64;
        let (low, high) = coin(p, &mut r);
        let bits = verdicts(p, (rho + low) % (1 << CIRCLE), high);
        let slopes: Vec<u8> = (0..bits.len() * p.f).map(|_| (word(&mut r) % (1 << e.m)) as u8).collect();
        for (j, mask) in shared(p, m, 0, &[mask], &mut r).iter().enumerate() {
            let x = (j as u8 + 1) ^ p.slot(slot);
            let point =
                |i: usize| slopes[p.f * i..][..p.f].iter().fold(0, |sum, c| e.mul(sum ^ c, x)) ^ bits[i];
            out[j].kits.push(Kit { slot, mask: mask[0], bits: (0..bits.len()).map(point).collect() });
        }
        clear.kits.push((mask, bits));
    }
    (out, clear)
}
