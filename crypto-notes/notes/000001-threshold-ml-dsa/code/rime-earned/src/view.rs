//! The values of a session that follow from the opened seeds, which each party and the coordinator compute.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::pack::digits;
use crate::pack::room;
use crate::params::Kind;
use crate::params::Places;
use crate::params::Row;
use crate::wipe::Wiped;
use crate::wipe::same;

/// Bytes of a seed and of a pair of digests.
pub(crate) const SEED: usize = 48;
pub(crate) const PAIR: usize = 128;

/// Low: the digest cm and the pads p, which are secret until the seed is sent.
pub(crate) struct Low {
    pub cm: Digest,
    pub pads: Wiped<Vec<u8>>,
}
/// High: the digest cm', the pads p' of top bits, two in a byte, and the pads p'' of refinements.
pub(crate) struct High {
    pub cm: Digest,
    pub top: Wiped<Vec<u8>>,
    pub fine: Wiped<Vec<u8>>,
}
fn head(b: &[u8]) -> Digest {
    let mut cm = [0; 64];
    cm.copy_from_slice(&b[..64]);
    ct::open(cm)
}
/// The pads of row 0 and of the scored rows, attempt by attempt.
fn merged(zero: &[u8], rest: &[u8], k: usize, scored: usize) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(Vec::with_capacity((256 + scored) * k));
    for j in 0..k {
        out.0.extend_from_slice(&zero[256 * j..256 * (j + 1)]);
        out.0.extend_from_slice(&rest[scored * j..scored * (j + 1)]);
    }
    out
}
pub(crate) fn low(g: &Group, l: Party, sd: &[u8]) -> Result<Low, Abort> {
    let scored = 256 * g.row.scored();
    let (n0, n) = (256 * g.row.k, scored * g.row.k);
    let at = 64 + room(g.row.l0, n0);
    let b = h(b"low").part(&g.gid).word(l).part(sd).stream(at + room(g.row.l, n));
    match (digits(&b.0[64..at], g.row.l0, n0), digits(&b.0[at..], g.row.l, n)) {
        (Some(zero), Some(rest)) => {
            Ok(Low { cm: head(&b.0), pads: merged(&zero.0, &rest.0, g.row.k, scored) })
        }
        _ => Err(Abort::Nobody),
    }
}
pub(crate) fn high(g: &Group, l: Party, sd: &[u8]) -> Result<High, Abort> {
    let (tops, n) = (g.row.places() / 2 * g.row.k, g.row.refined() * g.row.k);
    let b = h(b"high").part(&g.gid).word(l).part(sd).stream(64 + tops + room(g.row.fine, n));
    let mut top = Wiped::new(Vec::with_capacity(tops));
    top.0.extend_from_slice(&b.0[64..64 + tops]);
    match digits(&b.0[64 + tops..], g.row.fine, n) {
        Some(fine) => Ok(High { cm: head(&b.0), top, fine }),
        None => Err(Abort::Nobody),
    }
}
/// Value number p of a string of values of four bits.
#[inline(always)]
pub(crate) fn nibble(b: &[u8], p: usize) -> u8 {
    (b[p / 2] >> (4 * (p % 2))) & 15
}

fn add_pads(pads: &[u8], sum: &mut [u16]) {
    for p in 0..sum.len() {
        sum[p] = sum[p].wrapping_add(u16::from(pads[p]));
    }
}
fn add_nibbles(top: &[u8], sum: &mut [u8]) {
    for p in 0..top.len() {
        sum[2 * p] = sum[2 * p].wrapping_add(top[p]) & 15;
        sum[2 * p + 1] = sum[2 * p + 1].wrapping_add(top[p] >> 4) & 15;
    }
}
/// Adds the low pads of party l, if its seed gives its digest.
fn add_low(g: &Group, l: Party, cm: &[u8], sd: &[u8], sum: &mut [u16]) -> Result<(), Abort> {
    let x = low(g, l, sd)?;
    if !same(&x.cm, cm) {
        return Err(Abort::Party(l));
    }
    add_pads(&x.pads.0, sum);
    Ok(())
}
/// (C3): the sums less all low pads mod 16 L*, if each seed gives its digest.
pub(crate) fn unpadded(
    g: &Group,
    signers: &[Party],
    list: &[u8],
    seeds: &[u8],
    sums: &[u16],
) -> Result<Vec<u16>, Abort> {
    let (mut pads, mut result) = (vec![0u16; sums.len()], Ok(()));
    for a in 0..signers.len() {
        if result.is_ok() {
            let (cm, sd) = (&list[PAIR * a..PAIR * a + 64], &seeds[SEED * a..SEED * (a + 1)]);
            result = add_low(g, signers[a], cm, sd, &mut pads);
        }
    }
    result?;
    let places = g.row.places();
    for p in 0..sums.len() {
        let turn = 16 * g.row.steps(p % places);
        pads[p] = ((u32::from(sums[p]) + 2 * turn - u32::from(pads[p])) % turn) as u16;
    }
    Ok(pads)
}
/// The sums of all pads of top bits mod 16, and of all pads of refinements.
pub(crate) struct Highs {
    pub top: Vec<u8>,
    pub fine: Vec<u16>,
}
fn add_high(g: &Group, l: Party, cm: &[u8], sd: &[u8], sum: &mut Highs) -> Result<(), Abort> {
    let x = high(g, l, sd)?;
    if !same(&x.cm, cm) {
        return Err(Abort::Party(l));
    }
    add_nibbles(&x.top.0, &mut sum.top);
    add_pads(&x.fine.0, &mut sum.fine);
    Ok(())
}
/// (C7): the sums of the high pads, if each seed gives its digest.
pub(crate) fn highs(g: &Group, signers: &[Party], list: &[u8], seeds: &[u8]) -> Result<Highs, Abort> {
    let mut sum = Highs { top: vec![0; g.row.places() * g.row.k], fine: vec![0; g.row.refined() * g.row.k] };
    let mut result = Ok(());
    for a in 0..signers.len() {
        if result.is_ok() {
            let (cm, sd) = (&list[PAIR * a + 64..PAIR * (a + 1)], &seeds[SEED * a..SEED * (a + 1)]);
            result = add_high(g, signers[a], cm, sd, &mut sum);
        }
    }
    result?;
    Ok(sum)
}

/// The gain of each place of the scored rows: the distance of b from the centre of its cell, in steps.
pub(crate) fn gains(row: &Row, base: &[u16], o: &[u32]) -> Vec<u8> {
    let (step, mut out) = (row.coarse_step(), Vec::with_capacity(row.places() - 256));
    for p in 256..row.places() {
        let b = (u32::from(base[p]) + (o[p] + step / 2) / step) % row.l;
        out.push(b.min(row.l - b) as u8);
    }
    out
}
/// The sum of the scores.
pub(crate) fn score(row: &Row, gains: &[u8]) -> u32 {
    let mut sum = 0;
    for p in 0..gains.len() {
        let x = u32::from(gains[p]).saturating_sub(row.d0);
        sum += (x * x * x).min(row.cap);
    }
    sum
}
/// The ranks of a row's places, each above zero.
fn ranks(gains: &[u8], keys: &[u8]) -> Vec<u64> {
    let mut out = Vec::with_capacity(256);
    for i in 0..256 {
        let key = u32::from_le_bytes([keys[4 * i], keys[4 * i + 1], keys[4 * i + 2], keys[4 * i + 3]]);
        out.push(((u64::from(gains[i]) + 1) << 32) - u64::from(key));
    }
    out
}
/// The number of ranks at or above x.
fn reach(ranks: &[u64], x: u64) -> usize {
    let mut count = 0;
    for i in 0..ranks.len() {
        count += usize::from(ranks[i] >= x);
    }
    count
}
/// The largest x that m ranks or more reach.
fn edge(ranks: &[u64], m: usize) -> u64 {
    let (mut lo, mut hi) = (0, 1u64 << 40);
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if reach(ranks, mid) >= m {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}
fn put_reached(ranks: &[u64], x: u64, out: &mut Vec<u8>) {
    for i in 0..256 {
        if ranks[i] >= x {
            out.push(i as u8);
        }
    }
}
/// Places: the set of attempt j under an offset with image o, or None if it fails (C4) or ties at its edge.
pub(crate) fn places(
    row: &Row,
    vw: &Digest,
    seeds: &[u8],
    j: u16,
    base: &[u16],
    o: &[u32],
) -> Option<Places> {
    let gains = gains(row, base, o);
    if score(row, &gains) > row.s0 {
        return None;
    }
    let keys = h(b"order").part(vw).part(seeds).word(j).stream(1024 * row.scored());
    let mut at = Vec::with_capacity(row.places());
    for s in 0..row.scored() {
        let ranks = ranks(&gains[256 * s..256 * (s + 1)], &keys.0[1024 * s..1024 * (s + 1)]);
        put_reached(&ranks, edge(&ranks, row.m), &mut at);
    }
    // Each row gives m places or more, and more at a tie.
    if at.len() == row.refined() { Some(Places { m: row.m, at }) } else { None }
}

/// vw, from the name of the file, the set, the list of pairs and the sums as they were sent. A fixed set is not named.
pub(crate) fn first(g: &Group, fd: &Digest, set: Parties, list: &[u8], sums: &[u8]) -> Digest {
    let x = h(b"view").part(&g.gid).part(fd);
    if g.row.kind == Kind::Fixed {
        x.part(list).part(sums).public()
    } else {
        x.part(&set.to_le_bytes()).part(list).part(sums).public()
    }
}
/// vw'. A fixed set keeps vw.
pub(crate) fn second(row: &Row, vw: &Digest, seeds: &[u8], named: &[u8], offsets: &[u8]) -> Digest {
    if row.kind == Kind::Fixed {
        *vw
    } else {
        h(b"view2").part(vw).part(seeds).part(named).part(offsets).public()
    }
}
/// vw''. A fixed set keeps vw.
pub(crate) fn third(row: &Row, vw: &Digest, mu: &Digest, live: &[u8], sums: &[u8]) -> Digest {
    if row.kind == Kind::Fixed { *vw } else { h(b"view3").part(vw).part(mu).part(live).part(sums).public() }
}
/// The members of a set, rising, in the numbers of the row.
pub(crate) fn members(row: &Row, set: Parties) -> Vec<Party> {
    let mut out = Vec::new();
    for b in 0..64 {
        if (set >> b) & 1 == 1 {
            out.push(b + row.first_party());
        }
    }
    out
}
/// Whether a set has T parties among the N.
pub(crate) fn quorum(row: &Row, set: Parties) -> bool {
    set >> row.n == 0 && members(row, set).len() == row.t
}

#[cfg(feature = "trial-rows")]
pub mod units;
