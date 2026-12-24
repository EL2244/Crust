//! What the points of an attempt stand for, and the relations that a true batch meets.
use super::rig::{End, Moves, Rig};
use mldsa::{Poly, Q, ring};
use nunatak_cores::items::{Attempt, Item, Name, Order};
use nunatak_cores::key::slot;
use nunatak_cores::layout::Layout;
use nunatak_cores::profile::{CORE, Form, G, NONCE};
use seed_engine::fq::{self, F};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::program::members;
use seed_engine::run::Run;
use std::sync::Mutex;

/// An attempt in the clear.
pub struct Clear {
    pub xi: Vec<u32>,
    pub core: Vec<u32>,
    pub g: Vec<u8>,
    /// U, m and the bits of W, digit by digit.
    pub u: Vec<i64>,
    pub m: Vec<i64>,
    pub w: Vec<Vec<u32>>,
    /// x, w_1, and the remainder rounded up.
    pub x: Vec<u32>,
    pub w1: Vec<i64>,
    pub rest: Vec<i64>,
}

pub fn polys<const N: usize>(v: &[u32]) -> [Poly; N] {
    std::array::from_fn(|i| v[256 * i..256 * (i + 1)].try_into().unwrap())
}

/// The lift of a value that is x modulo q and u modulo k, on the given arc.
pub fn lift(x: u32, u: i64, k: i64, arc: i64) -> i64 {
    let (x, q) = (x as i64, Q as i64);
    (x + q * (u - x).rem_euclid(k) - q * arc + k * q / 2).rem_euclid(k * q) - k * q / 2
}

/// The signers' parts of attempt k. All must have passed.
pub fn parts<'a>(rig: &Rig, end: &'a End, k: usize) -> Vec<&'a Attempt> {
    let signs = members(rig.preparers).into_iter().map(|j| rig.signers >> j & 1 == 1);
    end.made.iter().zip(signs).filter(|x| x.1).map(|x| &x.0.as_ref().ok().unwrap().attempts[k]).collect()
}

pub fn open(rig: &Rig, order: &Order, end: &End, k: usize) -> Clear {
    let (p, all, signers) = (&rig.p, members(rig.preparers), members(rig.signers));
    let (batch, mine) = (end.made[0].as_ref().ok().unwrap().digest, parts(rig, end, k));
    let name =
        |part: usize| order.attempts[k][part].unwrap_or(Name { batch, index: k * (1 + p.stages) + part });
    let items = |part, who: &[usize]| who.iter().map(|&j| rig.item(j, &name(part))).collect::<Vec<&Item>>();
    let residues = |part| {
        rig.residues(rig.preparers, &items(part, &all).iter().map(|x| &x.points[..]).collect::<Vec<_>>())
    };
    let (nonce, g) = (items(0, &signers), rig.item(all[0], &name(0)).g.clone());
    assert!(
        items(0, &all).iter().all(|x| x.g == g) && mine.iter().all(|a| a.difference == mine[0].difference)
    );
    let mut m: Vec<i64> = (0..NONCE).map(|l| mine.iter().map(|a| a.mask[l] as i64).sum()).collect();
    if !mine[0].joint.is_empty() {
        let joint = rig.residues(rig.signers, &mine.iter().map(|a| &a.joint[..]).collect::<Vec<_>>());
        assert!(
            joint
                .iter()
                .all(|&x| (x as usize).is_multiple_of(p.masks[0]) && (x as usize) < p.masks[0] * p.masks[1])
        );
        m.iter_mut().zip(joint).for_each(|(m, x)| *m += x as i64);
    }
    let w: Vec<_> = (0..4)
        .map(|e| rig.bits(rig.signers, &mine.iter().map(|a| &a.w[e][..]).collect::<Vec<_>>()))
        .collect();
    let core: Vec<u32> = (1..=p.stages).flat_map(residues).collect();
    let (mut x, mut w1, mut rest, q) = (Vec::new(), Vec::new(), Vec::new(), Q as i64);
    for l in 0..CORE {
        let d = mine[0].difference[l] as i64;
        let (shift, j, digits) = if p.form == Form::Exact {
            (16 * d, ((d << (p.middle + 5)) + q) / (2 * q), p.middle)
        } else {
            (16 * ((q - 1) >> p.cell_bits) * d, d, p.cell_bits - 4)
        };
        x.push(((core[l] as i64 + shift) % q) as u32);
        w1.push(((0..4).map(|e| (w[e][l] as i64) << e).sum::<i64>() + (j >> digits)) % 16);
        rest.push(if p.form == Form::Exact { -((j * q - (shift << digits)) >> digits) } else { 0 });
    }
    let u = (0..NONCE).map(|l| nonce.iter().map(|x| x.own[l] as i64).sum()).collect();
    Clear { xi: residues(0), core, g, u, m, w, x, w1, rest }
}

impl Clear {
    /// x - 16 (A y + gamma_2 - c'_0), centred: 16 m' + U' in the exact form.
    pub fn excess(&self, rig: &Rig) -> Vec<i64> {
        let (first, second) = rig.p.places();
        let part = |l: usize| ring::reduce_signed(self.xi[l] as i64 + self.g[l] as i64 - self.u[l]);
        let rest = |l: usize| if rig.p.form == Form::Exact { first[l].centres.0 - G } else { -G } - self.m[l];
        let y = |l| ring::add(ring::mul(part(l), fq::inverse(8)), ring::reduce_signed(rest(l)));
        let mut w = [[0; 256]; 6];
        rig.shares[0].group().matrix().times(&polys::<5>(&(0..NONCE).map(y).collect::<Vec<_>>()), &mut w);
        let shifted = |l: usize| 16 * (w[l / 256][l % 256] as i64 + G / 2 - second[l].centres.1);
        (0..CORE).map(|l| ring::centre(ring::reduce_signed(self.x[l] as i64 - shifted(l))) as i64).collect()
    }

    /// The places whose lift leaves the range, for the nonce and for the core under the dither U'.
    pub fn false_lifts(&self, rig: &Rig, dither: &[i64]) -> (usize, usize) {
        let (first, second) = rig.p.places();
        let out = |n: i64, range: (i64, i64)| n < -range.0 || n >= Q as i64 + range.1;
        let nonce =
            (0..NONCE).filter(|&l| out(lift(self.xi[l], self.u[l], 8, self.g[l] as i64), first[l].nonce));
        let core = (0..CORE)
            .filter(|&l| out(lift(self.x[l], dither[l], 16, self.w1[l]) - self.rest[l], second[l].block));
        (nonce.count(), core.count())
    }

    /// Whether the replies and masks of the tags of signer number v fit its keys.
    pub fn tagged(&self, rig: &Rig, mine: &[&Attempt], v: usize) -> bool {
        let (signers, e) = (members(rig.signers), rig.p.small());
        let (_, _, [.., key], [_, bit_key]) = rig.shares[signers[v]].opened();
        let (mut first, mut second) = (polys::<5>(&self.xi), polys::<6>(&self.core));
        first.iter_mut().chain(&mut second).for_each(ring::ntt);
        let want = (0..256).fold(F::ZERO, |s, i| s.plus(&key[i].times(&slot(&first, &second, i))));
        let (mut packed, words) = (vec![K::ZERO; bit_key.len()], rig.p.words());
        for (s, places) in Rig::slots(&rig.p).iter().enumerate() {
            for (i, x) in self.w.iter().flat_map(|w| places.iter().map(|&l| w[l])).enumerate() {
                packed[words[s] + i / 256].0[i % 256 / 64] |= (x as u64) << (i % 64);
            }
        }
        let bits = K::dot(bit_key, &packed);
        let (mut got, mut got_bits) = mine[v].shown;
        for (a, &j) in mine.iter().zip(&signers) {
            got = got.plus(&a.zeta[v].scale(fq::lagrange(rig.signers, j)));
            got_bits = got_bits.plus(&a.bit_zeta[v].times(&K::embed(e, e.lagrange(rig.signers, j))));
        }
        got == want && got_bits == bits
    }
}

/// Adds the own dithers u'_j of a signer to a sum, before its first round.
pub fn note_dither(sum: &Mutex<Vec<i64>>, j: usize, after: bool, l: &Layout, run: &Run) {
    let rank = members(l.roles.signers).iter().position(|&s| s == j);
    if let (Some(rank), true, 0) = (rank, after, run.done()) {
        let mut sum = sum.lock().unwrap();
        sum.resize(CORE * l.from.len(), 0);
        for (slot, e) in l.slots.iter().flat_map(|s| (0..4).map(move |e| (s, e))) {
            let (bits, n) = (run.known_bits(slot.dithers[4 * rank + e]), CORE / (l.from[0].len() - 1));
            let places =
                |x: usize| slot.runs[1].iter().flat_map(move |&(at, len)| x * n + at..x * n + at + len);
            for (i, at) in (0..sum.len() / n).flat_map(places).enumerate() {
                sum[at] += ((bits[i / 64] >> (i % 64) & 1) as i64) << e;
            }
        }
    }
}

/// Tests that each digit of each line of a dither has bits of its own: any two agree at about half of the groups.
fn apart(u: &[u8], groups: usize) {
    let all: Vec<_> = u.chunks(groups).flat_map(|line| [0, 1, 2].map(|e| (line, e))).collect();
    for (i, (a, e)) in all.iter().enumerate() {
        for (b, d) in &all[..i] {
            let same = a.iter().zip(*b).filter(|(x, y)| (*x >> e ^ *y >> d) & 1 == 0).count();
            assert!(same.abs_diff(groups / 2) < groups / 5);
        }
    }
}

/// Runs an honest batch, tests all relations, and gives its last digest.
pub fn checked(rig: &mut Rig, order: &Order) -> Digest {
    let dither = Mutex::new(Vec::new());
    let party = |j, after, l: &Layout, run: &mut Run| note_dither(&dither, j, after, l, run);
    let end = rig.play(order, Moves { rules: 0, party: &party, replies: &mut |_, _, _, _| {} });
    let (p, t, dither) = (rig.p, rig.p.t() as i64, dither.into_inner().unwrap());
    let seen = end.seen.as_ref().unwrap();
    assert!(end.made.iter().all(|x| x.as_ref().is_ok_and(|x| x.digest == seen.digest)));
    for k in 0..order.attempts.len() {
        let (clear, mine, dither) = (open(rig, order, &end, k), parts(rig, &end, k), &dither[CORE * k..]);
        assert!(
            seen.attempts[k].1 == mine[0].difference && mine.iter().all(|a| a.void == seen.attempts[k].0)
        );
        assert!(seen.g.iter().all(|(index, g)| *index != k * (1 + p.stages) || *g == clear.g));
        assert_eq!(clear.false_lifts(rig, dither), (0, 0));
        let nonce = order.attempts[k][0].unwrap_or(Name { batch: seen.digest, index: k * (1 + p.stages) });
        members(rig.signers).iter().for_each(|&j| apart(&rig.item(j, &nonce).own, p.groups(NONCE)));
        assert!((0..p.t()).all(|v| clear.tagged(rig, &mine, v)));
        let excess = clear.excess(rig);
        if p.form == Form::Exact {
            let (sum, sum2) = p.mask_sums();
            assert!(mine.iter().all(|a| a.mask.iter().all(|&m| 0 <= m && (m as usize) < p.masks[0])));
            assert!(clear.m.iter().all(|&m| m <= sum) && clear.m.iter().any(|&m| m > sum / 2));
            let low = |l: usize| excess[l] - dither[l];
            assert!((0..CORE).all(|l| low(l) % 16 == 0 && 0 <= low(l) && low(l) <= 16 * sum2));
        } else if !mine[0].void {
            assert!(mine.iter().all(|a| a.mask.iter().all(|m| m.abs() <= 4)));
            let cell = (Q as i64 - 1) >> p.cell_bits;
            let bound = cell * (t + (1 << (p.cell_bits - p.middle - 4)) + 1) / 2 + 5 * t;
            assert!(excess.iter().all(|e| e.abs() <= 16 * bound));
            // The error has no lean of half a cell. Its mean has a deviation under a twentieth of a cell.
            assert!((excess.iter().sum::<i64>() / CORE as i64).abs() < 16 * cell / 4);
        }
    }
    seen.digest
}
