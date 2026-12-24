//! Steps 1 to 3: hand over, lift and deal.
use super::shape::{Shape, WIDE};
use super::transfers::Handed;
use crate::draws::{Draws, mod_p};
use crate::error::Abort;
use crate::pairs::{Digest, Pairs, draw_p};
use crate::params::{BASE, LIFT};
use crate::zq::{self, Sum, Zq};
use mldsa::keccak::Stream;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::write_values;

const HAND: &str = "glaze-lasting/hand-cover";
const POINT: &str = "glaze-lasting/point";
const COVER: &str = "glaze-lasting/deal-cover";
/// Values that a dealer draws at once.
const BATCH: usize = 64;

/// The values K of a grower toward one holder.
fn key(draws: &Draws, holder: usize) -> Secret<Vec<Fp>> {
    draws.uniform_p("K", holder, WIDE * BASE)
}

/// The stream from one party to another under a label. This party is one of the two.
fn between(pairs: &Pairs, label: &str, ends: [usize; 2], digest: &Digest) -> Stream {
    pairs.stream(ends[(ends[0] == pairs.place) as usize], label, ends, &[digest])
}

/// The streams of the covers of step 1, and of the points and the covers of step 3.
fn hand(pairs: &Pairs, ends: [usize; 2], digest: &Digest) -> Stream {
    between(pairs, HAND, ends, digest)
}

fn point(pairs: &Pairs, ends: [usize; 2], digest: &Digest) -> Stream {
    between(pairs, POINT, ends, digest)
}

fn veil(pairs: &Pairs, ends: [usize; 2], digest: &Digest) -> Stream {
    between(pairs, COVER, ends, digest)
}

/// Adds the pad, and K where this party grows, to its shares of a D for receiver h.
fn pad(shape: &Shape, pairs: &Pairs, draws: &Draws, digest: &Digest, h: usize, shares: &mut [Fp]) {
    let (own, size, mut held) = (pairs.place, WIDE * BASE, 0);
    for j in 0..shape.parties {
        held += (j != h && !shape.grows(h, j)) as usize;
    }
    let mut pad = Secret::new(vec![Fp::ZERO; held * size]);
    pairs.add_zero_p("glaze-lasting/hand-pad", &[digest, &[h as u8]], &mut pad);
    let (mut at, mut next) = (0, 0);
    for j in 0..shape.parties {
        if j != h && !shape.grows(h, j) {
            let k = if j == own { key(draws, h) } else { Secret::new(vec![Fp::ZERO; size]) };
            for x in 0..size {
                shares[at + BASE + x] = shares[at + BASE + x] + pad[next + x] + k[x];
            }
            next += size;
        }
        if j != h {
            at += shape.handed_for(h, j);
        }
    }
}

/// Adds one draw to each value.
fn cover(values: &mut [Fp], mut s: Stream) {
    for x in 0..values.len() {
        values[x] = values[x] + draw_p(&mut s);
    }
}

/// Takes one draw off each value.
fn uncover(values: &mut [Fp], mut s: Stream) {
    for x in 0..values.len() {
        values[x] = values[x] - draw_p(&mut s);
    }
}

/// Step 1: the shares for all other receivers under covers, and what the party adds to its own sums.
pub fn hand_over(
    shape: &Shape,
    pairs: &Pairs,
    draws: &Draws,
    digest: &Digest,
    mut handed: Vec<Secret<Vec<Fp>>>,
) -> (Vec<u8>, Secret<Vec<Fp>>) {
    let (own, mut out) = (pairs.place, Vec::new());
    for h in 0..shape.parties {
        pad(shape, pairs, draws, digest, h, &mut handed[h]);
    }
    let mut rest = Secret::new(handed[own].to_vec());
    for h in 0..shape.parties {
        if h != own {
            cover(&mut handed[h], hand(pairs, [own, h], digest));
            out.extend_from_slice(&write_values(&handed[h]));
            uncover(&mut rest, hand(pairs, [h, own], digest));
        }
    }
    (out, rest)
}

/// What step 1 leaves for the pair with j, from the own sums with covers taken off.
pub fn of_pair(shape: &Shape, draws: &Draws, own: usize, j: usize, values: &[Fp]) -> Handed {
    let mut at = 0;
    for l in 0..j {
        if l != own {
            at += shape.handed_for(own, l);
        }
    }
    let end = at + shape.handed_for(own, j);
    if shape.grows(own, j) {
        Handed { wide: key(draws, j), other: Secret::new(values[at..end].to_vec()) }
    } else {
        let (a, z) = (&values[at..at + BASE], &values[at + BASE..end]);
        Handed { wide: Secret::new(z.to_vec()), other: Secret::new(a.to_vec()) }
    }
}

/// Step 2: the padded share of v with the masks w, which it also gives.
pub fn raise(
    shape: &Shape,
    pairs: &Pairs,
    draws: &Draws,
    digest: &Digest,
    mut v: Secret<Vec<Fp>>,
) -> (Vec<u8>, Secret<Vec<I192>>) {
    let dealt = shape.dealt_by(pairs.place);
    let w = draws.chain("w", 0, LIFT, dealt.len());
    for x in 0..dealt.len() {
        v[dealt[x] as usize] = v[dealt[x] as usize] + mod_p(w[x]);
    }
    pairs.add_zero_p("glaze-lasting/lift-pad", &[digest], &mut v);
    (write_values(&v), w)
}

/// The weight at x of known point k, among 0 and the points of the parties after a dealer.
fn weight(points: &[i64], k: usize, x: i64) -> Zq {
    let (mut above, mut below) = (Zq::ONE, Zq::ONE);
    for l in 0..points.len() {
        if l != k {
            above = above * Zq::from_i64(x - points[l]);
            below = below * Zq::from_i64(points[k] - points[l]);
        }
    }
    above * below.inverse()
}

/// The sum of the known points of value x under these weights.
fn through(known: &[Zq], x: usize, weights: &[Zq]) -> Zq {
    let mut sum = Sum::ZERO;
    for k in 0..weights.len() {
        sum.add_product(&known[k * BATCH + x], &weights[k]);
    }
    sum.reduce()
}

/// The values of the dealer's polynomials at its own point and at the parties that are not after it, by rising party.
fn spread(shape: &Shape, pairs: &Pairs, digest: &Digest, w: &[I192]) -> Vec<Secret<Vec<Zq>>> {
    let (own, t, mut points, mut streams) =
        (pairs.place, shape.threshold, vec![0], Vec::with_capacity(shape.threshold));
    for j in 0..shape.parties {
        if j != own && shape.near(own, j) {
            points.push(j as i64 + 1);
            streams.push(point(pairs, [own, j], digest));
        }
    }
    let (mut weights, mut out) = (Vec::new(), Vec::new());
    for j in 0..shape.parties {
        if j == own || !shape.near(own, j) {
            for k in 0..t {
                weights.push(weight(&points, k, j as i64 + 1));
            }
            out.push(Secret::new(vec![Zq::ZERO; w.len()]));
        }
    }
    // Point k of value x lies at k BATCH + x mod BATCH.
    let mut known = Secret::new(vec![Zq::ZERO; t * BATCH]);
    for first in 0..w.len().div_ceil(BATCH) {
        let count = if w.len() - first * BATCH < BATCH { w.len() - first * BATCH } else { BATCH };
        for k in 1..t {
            Zq::fill(&mut streams[k - 1], &mut known[k * BATCH..k * BATCH + count]);
        }
        for x in 0..count {
            known[x] = -Zq::from_big(w[first * BATCH + x]);
            for r in 0..out.len() {
                out[r][first * BATCH + x] = through(&known, x, &weights[t * r..t * (r + 1)]);
            }
        }
    }
    out
}

/// count draws from a stream.
fn drawn(mut s: Stream, count: usize) -> Secret<Vec<Zq>> {
    let mut out = Secret::new(vec![Zq::ZERO; count]);
    Zq::fill(&mut s, &mut out);
    out
}

/// Adds value x to the sum at place at[x].
pub fn add_at(sums: &mut [Zq], at: &[u32], values: &[Zq]) {
    for x in 0..values.len() {
        sums[at[x] as usize] += values[x];
    }
}

/// Takes it off.
fn take_at(sums: &mut [Zq], at: &[u32], values: &[Zq]) {
    for x in 0..values.len() {
        sums[at[x] as usize] -= values[x];
    }
}

/// Adds value x to sum x.
fn add_all(sums: &mut [Zq], values: &[Zq]) {
    for x in 0..values.len() {
        sums[x] += values[x];
    }
}

/// Step 3: the values under covers, and the share but for the sums that the coordinator returns.
pub fn deal(
    shape: &Shape,
    pairs: &Pairs,
    digest: &Digest,
    o: &[Fp],
    w: &[I192],
) -> (Vec<u8>, Secret<Vec<Zq>>) {
    let (own, mut values, mut out, mut r) = (pairs.place, spread(shape, pairs, digest, w), Vec::new(), 0);
    let mut share = Secret::new(Vec::with_capacity(o.len()));
    for x in 0..o.len() {
        share.push(Zq::from_i64(o[x].centred()));
    }
    for j in 0..shape.parties {
        let dealt = shape.dealt_by(j);
        if j == own {
            add_at(&mut share, &dealt, &values[r]);
        } else if shape.near(j, own) {
            add_at(&mut share, &dealt, &drawn(point(pairs, [j, own], digest), dealt.len()));
        } else {
            take_at(&mut share, &dealt, &drawn(veil(pairs, [j, own], digest), dealt.len()));
        }
        if j != own && !shape.near(own, j) {
            add_all(&mut values[r], &drawn(veil(pairs, [own, j], digest), w.len()));
            zq::pack(&values[r], &mut out);
        }
        r += (j == own || !shape.near(own, j)) as usize;
    }
    (out, share)
}

/// Adds the sums of step 3.
pub fn dealt(shape: &Shape, share: &mut [Zq], sums: &[u8]) -> Result<(), Abort> {
    let sums = zq::unpack(sums, shape.sums()).ok_or(Abort::Form)?;
    add_all(share, &sums);
    Ok(())
}
