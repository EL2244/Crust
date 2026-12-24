//! Commit: noise on panels, the wide part less its mask, and the top digits of the terms of w.
use crate::Abort;
use crate::items::Nonces;
use crate::key::Group;
use crate::key::Share;
use crate::profile::BOTH;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::profile::SCALES;
use crate::view;
use large_engine::base;
use large_engine::base::Base;
use large_engine::base::Planes;
use large_engine::base::Small;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::hash::Key;
use large_engine::points;
use large_engine::points::Element;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
use moulin_core::gauss;
use moulin_core::gauss::WEIGHTS;
use moulin_core::gauss::widths::Gaussian;
use moulin_core::hash::seeded;
use seed_engine::fq;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// 2^64 / q, rounded up, which divides numbers under 2^37 by q.
pub const OVER: u128 = (1 << 64) / Q as u128 + 1;

/// The square of weight number i.
fn square(i: usize) -> u128 {
    WEIGHTS[i] as u128 * WEIGHTS[i] as u128
}

/// The longest chain whose squares total less than least, with the least further weight that reaches it.
fn chain(least: u128) -> Gaussian {
    let (mut draws, mut sum) = (0, 0);
    while sum + square(draws) < least {
        sum += square(draws);
        draws += 1;
    }
    Gaussian::plus(draws, (least - sum - 1).isqrt() as u64 + 1)
}

/// The chain of a part for h honest members of a panel, at the width 2^17 times the deviation.
pub fn noise(part: usize, h: usize) -> Gaussian {
    let (hidden, step) = ([260, 170][part], [516, 86][part] * Q as u128);
    let smooth = [3200 * 1183 * 1183, 100 * 1200 * 1200u128][part];
    chain((hidden * step * step + (smooth << 34)).div_ceil(17424 * h as u128))
}

/// The places of a part of an attempt at which holder j sends.
fn places(p: &Profile, part: usize, attempt: usize, j: usize) -> usize {
    let mut sum = 0;
    for k in 0..p.terms.n {
        if p.sends(part, attempt + k, j) {
            sum += p.piece(part, k).1 - p.piece(part, k).0;
        }
    }
    sum
}

/// Bytes that holder j sends for both parts of an attempt.
pub fn sent_bytes(p: &Profile, attempt: usize, j: usize) -> usize {
    wire::bytes(places(p, 0, attempt, j), 23) + wire::bytes(places(p, 1, attempt, j), p.digits)
}

/// The weights of a holder in the panels of one part, by the first member of the panel and then by slot.
struct Weights {
    ring: Vec<Vec<Element>>,
    residues: Vec<Vec<Element>>,
}

impl Weights {
    fn new(p: &Profile, part: usize, me: usize) -> Weights {
        let (n, mut out) = (p.terms.n, Weights { ring: Vec::new(), residues: Vec::new() });
        for first in 0..n {
            let (mut panel, sends) = (Vec::with_capacity(p.panels[part]), p.sends(part, first, me));
            for i in 0..if sends { p.panels[part] } else { 0 } {
                panel.push((first + i) % n);
            }
            out.ring.push(view::weights::<Small>(p, &panel, me, if sends { p.terms.slots } else { 0 }));
            out.residues.push(view::weights::<base::Q>(p, &panel, me, if sends { p.turns() } else { 0 }));
        }
        out
    }
}

/// The row on coordinates that gives out_b of weight times scale times a point.
pub fn reader(weight: &Element, lane: usize, scale: u64) -> [u32; 8] {
    let (mut out, mut column) = ([0; 8], *weight);
    for d in 0..8 {
        let mut sum = 0;
        for c in 0..8 {
            sum = Small::add(sum, Small::mul(points::OUT[lane][c], column[c]));
        }
        (out[d], column) = (Small::mul(sum, scale) as u32, points::double::<Small>(&column));
    }
    out
}

/// The term in mu at place i: minus the weighted point of its bundle, or the weighted turns of A times the bundles.
fn masked(p: &Profile, part: usize, by: &[Element], wire: &[u32], i: usize) -> u32 {
    if part == 0 {
        return ring::sub(0, ring::mul(by[i % p.turns()][0] as u32, wire[i / p.turns()]));
    }
    let (row, mut sum) = (&wire[512 * (i / 256) + 256 + i % 256 + 1 - by.len()..][..by.len()], 0u64);
    for s in 0..by.len() {
        sum = sum.wrapping_add(by[s][0].wrapping_mul(row[by.len() - 1 - s] as u64));
    }
    fq::reduce_word(sum)
}

/// (q a + e + 2^16) / 2^17 modulo q, for the low 17 bits of a.
#[inline(always)]
fn rounded(a: u32, e: i64) -> u32 {
    let centre = (a as u64 & base::mask(17)).wrapping_mul(Q as u64) as i64;
    ring::reduce_signed(centre.wrapping_add(e).wrapping_add(1 << 16) >> 17)
}

/// A row times the point of a wire.
#[inline(always)]
fn read(x: &Planes<Small>, wire: usize, by: &[u32; 8]) -> u32 {
    let mut a = 0u32;
    for d in 0..8 {
        a = a.wrapping_add(x.plane(d)[wire].wrapping_mul(by[d]));
    }
    a
}

/// Appends the terms of piece k, whose panel starts at holder start. The noise of a place stands at the place of its term.
fn piece(
    p: &Profile,
    (nonces, attempt, part): (&Nonces, usize, usize),
    (k, start): (usize, usize),
    (weights, wire, drawn): (&Weights, &[u32], &[i64]),
    out: &mut Vec<u32>,
) {
    let (fold, (from, to)) = (nonces.fold, p.piece(part, k));
    let (lane, run) = ((BOTH * (attempt / p.values()) + part * PLACES[0]) / fold, 256 / fold);
    let mut by = vec![[0; 8]; fold];
    for v in 0..fold {
        let value = attempt % p.values() * fold + v;
        by[v] = reader(&weights.ring[start][value / 4], value % 4, SCALES[part]);
    }
    for i in from..to {
        let a = read(&nonces.x, lane + i / 256 * run + i % run, &by[i % 256 / run]);
        let term = masked(p, part, &weights.residues[start], wire, i);
        out.push(ring::add(rounded(a, drawn[out.len()]), term));
    }
}

/// Adds or subtracts the next residues of a stream.
fn cover(s: &mut Stream, add: bool, pad: &mut [u32], x: &mut [u32]) {
    hash::residues(s, pad);
    for i in 0..x.len() {
        x[i] = if add { ring::add(x[i], pad[i]) } else { ring::sub(x[i], pad[i]) };
    }
}

/// The pads with all other members of the panel.
fn cover_all(
    (p, me): (&Profile, usize),
    (part, start): (usize, usize),
    pads: &mut [Stream],
    pad: &mut [u32],
    x: &mut [u32],
) {
    for l in 0..p.terms.n {
        if l != me && p.sends(part, start, l) {
            cover(&mut pads[l], me < l, pad, x);
        }
    }
}

/// Appends the padded terms of piece k, if its panel holds this holder.
fn padded(
    (p, me): (&Profile, usize),
    (nonces, attempt, part, k): (&Nonces, usize, usize, usize),
    values: (&Weights, &[u32], &[i64]),
    pads: &mut [Stream],
    pad: &mut [u32],
    out: &mut Vec<u32>,
) {
    let (start, at) = ((attempt + k) % p.terms.n, out.len());
    if p.sends(part, start, me) {
        piece(p, (nonces, attempt, part), (k, start), values, out);
        let len = out.len() - at;
        cover_all((p, me), (part, start), pads, &mut pad[..len], &mut out[at..]);
    }
}

/// The same for all pieces.
fn pieces(
    (p, me): (&Profile, usize),
    (nonces, attempt, part): (&Nonces, usize, usize),
    values: (&Weights, &[u32], &[i64]),
    pads: &mut [Stream],
    pad: &mut [u32],
    out: &mut Vec<u32>,
) {
    for k in 0..p.terms.n {
        padded((p, me), (nonces, attempt, part, k), values, pads, pad, out);
    }
}

/// The padded terms of one part, piece by piece.
fn terms(
    (p, me): (&Profile, usize),
    (nonces, attempt, part): (&Nonces, usize, usize),
    (weights, wire): (&Weights, &[u32]),
    seed: &Digest,
    pads: &mut [Stream],
) -> Zeroizing<Vec<u32>> {
    let (first, count) = (4 * part as u64, places(p, part, attempt, me));
    let streams = [
        seeded(seed, b"", first),
        seeded(seed, b"", first + 1),
        seeded(seed, b"", first + 2),
        seeded(seed, b"", first + 3),
    ];
    let drawn = gauss::sample(streams, noise(part, p.panels[part] - p.terms.f), count);
    let (mut out, mut pad) = (Zeroizing::new(Vec::with_capacity(count)), Zeroizing::new(vec![0; PLACES[1]]));
    pieces((p, me), (nonces, attempt, part), (weights, wire, &drawn), pads, &mut pad, &mut out);
    out
}

/// The top digits of each residue.
fn tops(x: &mut [u32], digits: usize) {
    for i in 0..x.len() {
        x[i] = ((((x[i] as u64) << digits) as u128).wrapping_mul(OVER) >> 64) as u32;
    }
}

/// The streams of pads of a batch, one for each preparer.
fn streams(share: &Share, p: &Profile, layer: &[Key], digest: &Digest) -> Vec<Stream> {
    let (me, mut out) = (share.me, Vec::with_capacity(p.terms.n));
    for i in 0..p.terms.n {
        let l = p.terms.number(i);
        let ends = [me.min(l) as u8, me.max(l) as u8];
        out.push(hash::prf(&layer[l], "frazil-large/commit", &[&share.group.kid, digest, &ends]));
    }
    out
}

/// For each polynomial of A times the bundles at their places, minus and then plus it.
fn image(group: &Group, step: usize, mu: &[u32], twice: &mut [u32]) {
    let (mut spread, mut product) = ([[0; 256]; 5], [[0; 256]; 6]);
    for i in 0..mu.len() {
        spread[step * i / 256][step * i % 256] = mu[i];
    }
    group.a.times(&spread, &mut product);
    for i in 0..PLACES[1] {
        let (x, at) = (product[i / 256][i % 256], 512 * (i / 256) + i % 256);
        (twice[at], twice[at + 256]) = (ring::sub(0, x), x);
    }
    spread.zeroize();
    product.zeroize();
}

/// Appends both parts of attempt a.
fn both(
    (share, p, rank): (&Share, &Profile, usize),
    (nonces, a): (&Nonces, usize),
    (weights, seed): (&[Weights; 2], &Digest),
    pads: &mut [Stream],
    twice: &mut [u32],
    out: &mut Vec<u8>,
) {
    let mu = &nonces.mu.data[p.bundles() * a..p.bundles() * (a + 1)];
    image(&share.group, p.turns(), mu, twice);
    let wide = terms((p, rank), (nonces, a, 0), (&weights[0], mu), seed, pads);
    let mut narrow = terms((p, rank), (nonces, a, 1), (&weights[1], twice), seed, pads);
    tops(&mut narrow, p.digits);
    ct::open_slice(&wide);
    ct::open_slice(&narrow);
    wire::put_values(out, &wide, 23);
    wire::put_values(out, &narrow, p.digits);
}

/// The seed of the noise of attempt a.
fn seed(share: &Share, fresh: &[u8; 48], digest: &Digest, a: usize) -> Zeroizing<Digest> {
    let parts: [&[u8]; 5] = [fresh, &share.own[..], &[share.me as u8], digest, &(a as u16).to_le_bytes()];
    Zeroizing::new(hash::digest("frazil-large/noise", &parts))
}

/// Appends both parts of each of count attempts, each under its own seed.
fn all(
    (share, p, rank): (&Share, &Profile, usize),
    (digest, nonces, count): (&Digest, &Nonces, usize),
    (weights, fresh): (&[Weights; 2], &[u8; 48]),
    pads: &mut [Stream],
    twice: &mut [u32],
    out: &mut Vec<u8>,
) {
    for a in 0..count {
        let seed = seed(share, fresh, digest, a);
        both((share, p, rank), (nonces, a), (weights, &seed), pads, twice, out);
    }
}

/// Appends both parts of count attempts of the batch with this profile and last digest.
pub(crate) fn send(
    (share, p): (&Share, &Profile),
    layer: &[Key],
    (digest, nonces, count): (&Digest, &Nonces, usize),
    fresh: &[u8; 48],
    out: &mut Vec<u8>,
) {
    let Some(rank) = p.rank(share.me) else { return };
    let mut pads = streams(share, p, layer, digest);
    let weights = [Weights::new(p, 0, rank), Weights::new(p, 1, rank)];
    let mut twice = Zeroizing::new(vec![0; 2 * PLACES[1]]);
    all((share, p, rank), (digest, nonces, count), (&weights, fresh), &mut pads, &mut twice, out);
}

/// Adds values from place at on to a run of sums.
fn add_run(sums: &mut [u32], values: &[u32], at: usize) {
    for i in 0..sums.len() {
        sums[i] = ring::add(sums[i], values[at + i]);
    }
}

/// Adds the values that holder j sends for a part at their places.
fn spread(p: &Profile, (part, attempt, j): (usize, usize, usize), values: &[u32], sums: &mut [u32]) {
    let mut at = 0;
    for k in 0..p.terms.n {
        if p.sends(part, attempt + k, j) {
            let (from, to) = p.piece(part, k);
            add_run(&mut sums[from..to], values, at);
            at += to - from;
        }
    }
}

/// Adds both parts of holder j.
fn take(
    p: &Profile,
    (attempt, j): (usize, usize),
    b: &[u8],
    e: &mut [u32],
    digits: &mut [u32],
) -> Result<(), Abort> {
    let counts = [places(p, 0, attempt, j), places(p, 1, attempt, j)];
    if b.len() != sent_bytes(p, attempt, j) {
        return Err(Abort::Malformed);
    }
    let (first, second) = b.split_at(wire::bytes(counts[0], 23));
    let values = [wire::take_residues(first, counts[0])?, wire::take_values(second, counts[1], p.digits)?];
    spread(p, (0, attempt, j), &values[0], e);
    spread(p, (1, attempt, j), &values[1], digits);
    Ok(())
}

/// Adds the middle of the range that each sum of digits names.
fn middle(p: &Profile, digits: &[u32], w: &mut [u32]) {
    for i in 0..w.len() {
        let twice = 2 * (digits[i] & ((1 << p.digits) - 1)) as u64 + p.panels[1] as u64;
        w[i] = ring::add(w[i], ring::reduce((Q as u64 * twice + (1 << p.digits)) >> (p.digits + 1)));
    }
}

/// The sum e and the commitment of an attempt, from the parts of all preparers.
pub fn add(
    (group, p): (&Group, &Profile),
    attempt: usize,
    parts: &[Vec<u8>],
) -> Result<(Vec<u32>, Vec<u16>), Abort> {
    let (mut e, mut digits, mut result) = (vec![0; PLACES[0]], vec![0; PLACES[1]], Ok(()));
    for j in 0..p.terms.n {
        if result.is_ok() {
            result = take(p, (attempt, j), &parts[j], &mut e, &mut digits);
        }
    }
    result?;
    let mut w = view::times(group, &e);
    middle(p, &digits, &mut w);
    Ok((e, view::phases(&w)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_fault_at_any_holder_refuses_the_sums() {
        let p = Profile::row(5, 7, 2).unwrap();
        let group = Group::new(&p, [&[0; 64]; 2], &[0; 32], &[[0; 256]; 6]).unwrap();
        let good: Vec<_> = (0..7).map(|j| vec![0; sent_bytes(&p, 1, j)]).collect();
        assert!(add((&group, &p), 1, &good).is_ok());
        for j in 0..7 {
            let (mut long, mut over) = (good.clone(), good.clone());
            long[j].push(0);
            over[j][..3].copy_from_slice(&Q.to_le_bytes()[..3]);
            assert_eq!(add((&group, &p), 1, &long).err(), Some(Abort::Malformed));
            assert_eq!(add((&group, &p), 1, &over).err(), Some(Abort::Malformed));
        }
    }

    #[test]
    fn chains_and_digits_hold() {
        assert!((1..141).all(|h| noise(0, h).draws <= 11 && noise(1, h).draws <= 11));
        assert_eq!((noise(0, 1).draws, noise(0, 1).extra), (11, 492_650_990));
        for d in (0..Q as u64).step_by(997).chain([Q as u64 - 1, 1023, 1024]) {
            assert_eq!((((d << 13) as u128 * OVER) >> 64) as u64, (d << 13) / Q as u64);
        }
    }
}
