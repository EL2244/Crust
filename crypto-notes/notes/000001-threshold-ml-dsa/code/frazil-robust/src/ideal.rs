//! A trusted party in place of a batch and its run for u, for tests. It deals nonces and verdict bits from the
//! alias tables of a batch, and all else comes from the seeds.
use crate::Profile;
use crate::draw;
use crate::items::{Source, Told};
use frazil::ideal::{coin, nonce, verdicts};
use frazil::profile::{BOTH, CIRCLE, PLACES};
use mldsa::Stream;
use seed_engine::firm::Data;
use seed_engine::firm::fit::{At, read};
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::program::Ring;
use seed_engine::{gr, hash, large, lifts};

/// What all know.
#[derive(Clone)]
pub struct Public {
    /// The source of the batch.
    pub source: Source,
    /// The last digests of batch and run.
    pub digest: Digest,
    /// See digest.
    pub last: Digest,
    /// The audited attempts.
    pub audited: Vec<usize>,
    /// e_u of each attempt.
    pub shown: Vec<Vec<u32>>,
    /// The terms of each kit. Those of the verdict bits are zero.
    pub kits: Vec<Told>,
}

/// What a holder gets.
pub struct Dealt {
    /// The public part.
    pub told: Public,
    /// The planes of (x_1, 2 x_2) of each attempt.
    pub x: Vec<Vec<u64>>,
    /// The points of the verdict bits of each kit.
    pub bits: Vec<Vec<u8>>,
}

/// What the batch holds in the clear.
pub struct Clear {
    /// x of each attempt.
    pub x: Vec<Vec<i64>>,
    /// mu of each attempt.
    pub mu: Vec<Vec<u32>>,
    /// The mask and the verdict bits of each kit.
    pub kits: Vec<(u64, Vec<u8>)>,
}

fn word(s: &mut Stream) -> u64 {
    let mut b = [0; 8];
    s.squeeze(&mut b);
    u64::from_le_bytes(b)
}

/// u = x_1 * s_1 + 2 x_2 * s_2, for the vector (x_1, 2 x_2).
pub fn star(both: &[i64], s: &[i32]) -> Vec<i64> {
    let mut u = vec![0i64; 256];
    for (at, i) in (0..BOTH).flat_map(|at| (0..256).map(move |i| (at, i))) {
        let b = at % 256;
        u[i] += s[at] as i64 * both[at - b + (b + i) % 256] * if b + i < 256 { 1 } else { -1 };
    }
    u
}

/// What each holder gets under the key s, by its number.
pub fn deal(
    keys: &[Keys],
    p: &Profile,
    s: &[i32],
    source: &Source,
    audited: &[usize],
) -> (Vec<Dealt>, Clear) {
    let (terms, e, order, first) = (&keys[0].terms, p.small(), source.order, (1 << (p.f + 1)) - 1);
    let mut r = hash::oracle("frazil-robust/lab", &[&source.rid]);
    let (attempts, kits): (Vec<_>, Vec<_>) = ((0..order.attempts).collect(), (0..order.kits).collect());
    let drawn: Vec<_> = keys[..=p.f]
        .iter()
        .map(|k| draw::items(k, p, (&source.rid, source.slots), &attempts, &kits))
        .collect();
    let (mut digest, mut last) = ([0; 64], [0; 64]);
    r.squeeze(&mut digest);
    r.squeeze(&mut last);
    let (source, audited) = (source.clone(), audited.to_vec());
    let mut told = Public { source, digest, last, audited, shown: Vec::new(), kits: Vec::new() };
    let mut clear = Clear { x: Vec::new(), mu: Vec::new(), kits: Vec::new() };
    let (mut xs, mut bits) = (vec![Vec::new(); p.n], vec![Vec::new(); p.n]);
    for a in attempts {
        let (x, slot) = (nonce(p, &mut r), told.source.slot(a));
        let both: Vec<i64> = (0..BOTH).map(|i| x[i] << (i >= PLACES[0]) as usize).collect();
        let points: Vec<_> = drawn.iter().map(|d| Data::Wide(d.0[a].r.clone())).collect();
        let mask = read(terms, Ring::Z(17), 256, first, &points, At::Slot(slot));
        let gap = |(u, r): (i64, &u64)| ((u as u64).wrapping_sub(*r) & gr::mask(17)) as u32;
        told.shown.push(star(&both, s).into_iter().zip(mask.wide()).map(gap).collect());
        let mut planes = vec![vec![0u64; e.m * BOTH]; p.n];
        for d in 0..=p.f {
            let value = |i: usize| both.get(i).map_or(0, |x| *x as u64);
            let even = |i: usize| !((i % BOTH >= PLACES[0]) as u64);
            let next: Vec<u64> =
                (0..e.m * BOTH).map(|i| if d < p.f { word(&mut r) & even(i) } else { value(i) }).collect();
            for j in 0..p.n {
                let (mut sum, at) = (next.clone(), gr::sub(&gr::lift(j as u8 + 1), &gr::lift(p.slot(slot))));
                gr::add_scaled(e, &mut sum, &planes[j], &at, 17);
                lifts::cut(&mut sum, 17);
                planes[j] = sum;
            }
        }
        planes.into_iter().zip(&mut xs).for_each(|(v, o)| o.push(v));
        let points: Vec<_> = drawn.iter().map(|d| Data::Residues(d.0[a].mask.clone())).collect();
        clear.mu.push(read(terms, Ring::Residue, 1280, first, &points, At::Slot(0)).residues().to_vec());
        clear.x.push(x);
    }
    for y in kits {
        let slot = told.source.slot(y);
        let points: Vec<_> = drawn
            .iter()
            .map(|d| Data::Wide(d.1[y].scaled[..e.m].iter().map(|x| *x as u64).collect()))
            .collect();
        let rho = read(terms, Ring::Z(CIRCLE), 1, first, &points, At::Slot(slot)).wide()[0];
        let mask = (0..=p.f)
            .fold(0, |s, j| large::add(s, large::mul(large::lagrange(first, j), drawn[j].1[y].mask)));
        let ((low, high), o) = (coin(p, &mut r), word(&mut r) % (1 << CIRCLE));
        let shown = o.wrapping_sub(low).wrapping_sub(rho) % (1 << CIRCLE);
        let (all, added) =
            (verdicts(p, o, high), ((large::P as u128 * shown as u128 + (1 << 21)) >> 22) as u64);
        let slopes: Vec<u8> = (0..all.len() * p.f).map(|_| (word(&mut r) % (1 << e.m)) as u8).collect();
        for j in 0..p.n {
            let x = (j as u8 + 1) ^ p.slot(slot);
            let point =
                |i: usize| slopes[p.f * i..][..p.f].iter().fold(0, |sum, c| e.mul(sum ^ c, x)) ^ all[i];
            bits[j].push((0..all.len()).map(point).collect());
        }
        told.kits.push(Told { shown: shown as u32, kept: 0 });
        clear.kits.push((large::add(mask, added % large::P), all));
    }
    (xs.into_iter().zip(bits).map(|(x, bits)| Dealt { told: told.clone(), x, bits }).collect(), clear)
}
