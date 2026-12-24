//! Commit: noise on panels, the wide part less its mask, and the top digits of the terms of w.
#[cfg(feature = "levers")]
mod levers;

use crate::Abort;
use crate::items::Nonce;
use crate::key::Group;
use crate::key::Share;
#[cfg(feature = "levers")]
use crate::levers::CUT;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::profile::Row;
use crate::view;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
use moulin_core::gauss;
use moulin_core::gauss::Short;
use moulin_core::gauss::WEIGHTS;
use moulin_core::gauss::widths::Gaussian;
use moulin_core::hash::seeded;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::gr;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::wire;
use zeroize::Zeroizing;

/// 2^64 / q, rounded up, which divides numbers under 2^36 by q.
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

/// The chain of a part for h honest members of a panel. The table has the variance 174.24.
pub fn noise(p: &Profile, part: usize, h: usize) -> Gaussian {
    let hidden: [u128; 2] = if p.row == Row::Small { [310, 172] } else { [260, 170] };
    let (smooth, step) = ([3200 * 1183 * 1183, 100 * 1200 * 1200u128], p.scale(part) as u128 * Q as u128);
    #[cfg(feature = "levers")]
    let step = step << p.pulls(crate::levers::HALF) as usize;
    chain((hidden[part] * step * step + (smooth[part] << (2 * p.ring(part)))).div_ceil(17424 * h as u128))
}

/// The places of a part of an attempt at which holder j sends.
fn places(p: &Profile, part: usize, attempt: usize, j: usize) -> usize {
    let mut sum = 0;
    for k in 0..p.n {
        if (p.panel(part, attempt, k) >> j) & 1 == 1 {
            let (from, to) = p.piece(part, k);
            sum += to - from;
        }
    }
    sum
}

/// Bytes that holder j sends for both parts of an attempt.
pub fn sent_bytes(p: &Profile, attempt: usize, j: usize) -> usize {
    #[cfg(feature = "levers")]
    if p.pulls(CUT) {
        return places(p, 0, attempt, j) + wire::bytes(places(p, 1, attempt, j), p.digits);
    }
    wire::bytes(places(p, 0, attempt, j), 23) + wire::bytes(places(p, 1, attempt, j), p.digits)
}

/// The private seed under a label, from fresh bytes, the own key, the holder, the last digest and an index.
pub(crate) fn seed(share: &Share, label: &str, fresh: &[u8; 48], digest: &Digest, index: usize) -> Digest {
    hash::digest(label, &[fresh, &share.own[..], &[share.me as u8], digest, &(index as u16).to_le_bytes()])
}

/// count values of the noise of a part.
fn draw(p: &Profile, part: usize, count: usize, seed: &Digest) -> Short {
    let first = 4 * part as u64;
    let streams = [
        seeded(seed, b"", first),
        seeded(seed, b"", first + 1),
        seeded(seed, b"", first + 2),
        seeded(seed, b"", first + 3),
    ];
    gauss::sample(streams, noise(p, part, p.panels[part] - p.cheaters), count)
}

/// The same on streams that name the key.
#[cfg(feature = "sealed")]
fn draw_named(group: &Group, part: usize, count: usize, seed: &Digest) -> Short {
    let (p, first, panel) = (&group.profile, 4 * part as u64, group.profile.panels[part]);
    let streams = [
        seeded(seed, &group.kid, first),
        seeded(seed, &group.kid, first + 1),
        seeded(seed, &group.kid, first + 2),
        seeded(seed, &group.kid, first + 3),
    ];
    gauss::sample(streams, noise(p, part, panel - p.cheaters), count)
}

/// Coordinate 0 of the product of point i of m planes of len words with the element that has these columns.
#[inline(always)]
fn first(x: &[u64], (m, len): (usize, usize), i: usize, by: &[gr::Element; 8]) -> u64 {
    let mut out = 0u64;
    for d in 0..m {
        out = out.wrapping_add(x[d * len + i].wrapping_mul(by[d][0]));
    }
    out
}

/// (q a + e + 2^(n - 1)) / 2^n modulo q, for the low n bits of a.
#[inline(always)]
fn rounded(a: u64, e: i64, n: usize) -> u32 {
    let centre = (a & gr::mask(n)).wrapping_mul(Q as u64) as i64;
    ring::reduce_signed(centre.wrapping_add(e).wrapping_add(1 << (n - 1)) >> n)
}

/// Appends the terms of piece k. The noise of a place stands at the place of its term.
fn piece(
    share: &Share,
    (nonce, attempt, part): (&Nonce, usize, usize),
    k: usize,
    (wire, drawn): (&[u32], &[i64]),
    out: &mut Vec<u32>,
) {
    let (p, me) = (&share.group.profile, share.me);
    let (e, n, scale, panel) = (p.small(), p.ring(part), p.scale(part), p.panel(part, attempt, k));
    let by = gr::columns(e, &gr::lagrange(e, panel, me, p.slot(nonce.slot)));
    let among = if p.fixed() { panel & p.signers } else { panel };
    let weight = if p.signs(me) { fq::lagrange(among, me) } else { 0 };
    let weight = if part == 0 { ring::sub(0, weight) } else { weight };
    let ((from, to), x) = (p.piece(part, k), &nonce.x[part]);
    for i in from..to {
        let a = first(x, (e.m, PLACES[part]), i, &by).wrapping_mul(scale);
        out.push(ring::add(rounded(a, drawn[out.len()], n), ring::mul(weight, wire[i])));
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
fn cover_all(panel: Set, me: usize, pads: &mut [Stream], pad: &mut [u32], x: &mut [u32]) {
    for l in 0..pads.len() {
        if l != me && (panel >> l) & 1 == 1 {
            cover(&mut pads[l], me < l, pad, x);
        }
    }
}

/// Appends the padded terms of piece k, if its panel holds this holder.
fn padded(
    share: &Share,
    (nonce, attempt, part, k): (&Nonce, usize, usize, usize),
    values: (&[u32], &[i64]),
    pads: &mut [Stream],
    pad: &mut [u32],
    out: &mut Vec<u32>,
) {
    let (panel, at) = (share.group.profile.panel(part, attempt, k), out.len());
    if (panel >> share.me) & 1 == 1 {
        piece(share, (nonce, attempt, part), k, values, out);
        let len = out.len() - at;
        cover_all(panel, share.me, pads, &mut pad[..len], &mut out[at..]);
    }
}

/// The same for all pieces, of which there is one for each stream.
fn pieces(
    share: &Share,
    (nonce, attempt, part): (&Nonce, usize, usize),
    values: (&[u32], &[i64]),
    pads: &mut [Stream],
    pad: &mut [u32],
    out: &mut Vec<u32>,
) {
    for k in 0..pads.len() {
        padded(share, (nonce, attempt, part, k), values, pads, pad, out);
    }
}

/// The padded terms of one part.
fn terms(
    share: &Share,
    (nonce, attempt, part): (&Nonce, usize, usize),
    wire: &[u32],
    seed: &Digest,
    pads: &mut [Stream],
) -> Zeroizing<Vec<u32>> {
    let (p, me) = (&share.group.profile, share.me);
    let count = places(p, part, attempt, me);
    #[cfg(not(feature = "sealed"))]
    let drawn = draw(p, part, count, seed);
    #[cfg(feature = "sealed")]
    let drawn =
        if p.sealed() { draw_named(&share.group, part, count, seed) } else { draw(p, part, count, seed) };
    let (mut out, mut pad) = (Zeroizing::new(Vec::with_capacity(count)), Zeroizing::new(vec![0; PLACES[1]]));
    pieces(share, (nonce, attempt, part), (wire, &drawn), pads, &mut pad, &mut out);
    out
}

/// The top digits of each residue.
fn tops(x: &mut [u32], digits: usize) {
    for i in 0..x.len() {
        x[i] = ((((x[i] as u64) << digits) as u128).wrapping_mul(OVER) >> 64) as u32;
    }
}

/// The streams of pads of a batch, one for each holder.
fn streams(share: &Share, layer: &[Key], digest: &Digest) -> Vec<Stream> {
    let (n, me) = (share.group.profile.n, share.me);
    let mut out = Vec::with_capacity(n);
    for l in 0..n {
        let ends = if me < l { [me as u8, l as u8] } else { [l as u8, me as u8] };
        out.push(hash::prf(&layer[l], "frazil/commit", &[&share.group.kid, digest, &ends]));
    }
    out
}

/// A mu.
fn image(group: &Group, mu: &[u32]) -> Zeroizing<Vec<Poly>> {
    let (mut mask, mut out) = (Zeroizing::new(vec![[0; 256]; 5]), Zeroizing::new(vec![[0; 256]; 6]));
    mask.as_flattened_mut().copy_from_slice(mu);
    group.a.times(&mask, &mut out);
    out
}

/// Appends both parts of attempt a.
fn both(share: &Share, (nonce, a): (&Nonce, usize), seed: &Digest, pads: &mut [Stream], out: &mut Vec<u8>) {
    let (product, digits) = (image(&share.group, &nonce.mask), share.group.profile.digits);
    let wide = terms(share, (nonce, a, 0), &nonce.mask, seed, pads);
    let mut narrow = terms(share, (nonce, a, 1), product.as_flattened(), seed, pads);
    tops(&mut narrow, digits);
    #[cfg(feature = "levers")]
    if share.group.profile.pulls(CUT) {
        return levers::put(wide, &narrow, digits, out);
    }
    ct::open_slice(&wide);
    ct::open_slice(&narrow);
    wire::put_values(out, &wide, 23);
    wire::put_values(out, &narrow, digits);
}

/// Appends both parts of all attempts of the batch with this last digest. It wipes the frames in which items are boxed
/// next.
pub(crate) fn send(
    share: &Share,
    layer: &[Key],
    (digest, nonces): (&Digest, &[Nonce]),
    fresh: &[u8; 48],
    out: &mut Vec<u8>,
) {
    ct::wiped!(1 << 12, {
        let mut pads = streams(share, layer, digest);
        for a in 0..nonces.len() {
            #[cfg(not(feature = "sealed"))]
            let seed = Zeroizing::new(seed(share, "frazil/noise", fresh, digest, a));
            #[cfg(feature = "sealed")]
            let seed = Zeroizing::new(match &nonces[a].seed {
                Some(sealed) => **sealed,
                None => seed(share, "frazil/noise", fresh, digest, a),
            });
            both(share, (&nonces[a], a), &seed, &mut pads, out);
        }
    })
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
    for k in 0..p.n {
        if (p.panel(part, attempt, k) >> j) & 1 == 1 {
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
    #[cfg(feature = "levers")]
    if p.pulls(CUT) {
        return levers::take(p, (attempt, j), b, e, digits);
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

/// The sum e and the commitment of an attempt, from the parts of all holders.
pub fn add(group: &Group, attempt: usize, parts: &[Vec<u8>]) -> Result<(Vec<u32>, Vec<u16>), Abort> {
    let p = &group.profile;
    let (mut e, mut digits, mut result) = (vec![0; PLACES[0]], vec![0; PLACES[1]], Ok(()));
    for j in 0..p.n {
        if result.is_ok() {
            result = take(p, (attempt, j), &parts[j], &mut e, &mut digits);
        }
    }
    result?;
    #[cfg(feature = "levers")]
    if p.pulls(CUT) {
        levers::middle(p, &mut e);
    }
    let mut w = view::times(group, &e);
    middle(p, &digits, &mut w);
    Ok((e, view::phases(&w)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Form;

    #[test]
    fn the_chains_are_those_of_the_proof() {
        let of = |form, n, h| {
            let p = Profile::row(form, 17, n, 8).unwrap();
            [0, 1].map(|part| (noise(&p, part, h).draws, noise(&p, part, h).extra))
        };
        assert_eq!(of(Form::Three, 25, 1), [(11, 492_650_990), (10, 20_861_156)]);
        assert_eq!(of(Form::Three, 25, 9), [(10, 175_005_846), (9, 11_236_463)]);
        assert_eq!(of(Form::Two, 25, 5), [(11, 431_294_795), (10, 13_217_149)]);
        assert!((1..25).all(|h| of(Form::Two, 17, h)[0].0 <= 11 && of(Form::Two, 17, h)[1].0 <= 10));
    }

    #[test]
    fn a_fault_at_any_holder_refuses_the_sums() {
        let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
        let group = Group::new(&p, [&[0; 64]; 3], &[0; 32], &[[0; 256]; 6]).unwrap();
        let good: Vec<_> = (0..4).map(|j| vec![0; sent_bytes(&p, 1, j)]).collect();
        assert!(add(&group, 1, &good).is_ok());
        for j in 0..4 {
            let (mut long, mut over) = (good.clone(), good.clone());
            long[j].push(0);
            over[j][..3].copy_from_slice(&Q.to_le_bytes()[..3]);
            assert_eq!(add(&group, 1, &long).err(), Some(Abort::Malformed));
            assert_eq!(add(&group, 1, &over).err(), Some(Abort::Malformed));
        }
    }

    #[test]
    fn digits_agree_with_long_division() {
        for d in (0..Q as u64).step_by(997).chain([Q as u64 - 1, 1023, 1024]) {
            assert_eq!((((d << 13) as u128 * OVER) >> 64) as u64, (d << 13) / Q as u64);
        }
    }
}
