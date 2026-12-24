//! The release of the second kind.
use crate::Abort;
use crate::attempts::Attempt;
use crate::deposits;
use crate::items::Kit;
use crate::key::Share;
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::rule;
use crate::sign;
use crate::sign::Step;
use crate::view::FIRST;
use crate::view::Limits;
use crate::view::View;
use mldsa::Stream;
use mldsa::ring;
use nunatak_cores::profile::Profile as Cores;
use nunatak_cores::profile::Runs;
use nunatak_cores::values;
use seed_engine::Set;
use seed_engine::draw;
use seed_engine::draw::Outside;
use seed_engine::fq;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::prime;
use seed_engine::prime::Six;
use seed_engine::program::Family;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The keys of each keeper, and the blinds of all keepers.
struct Sources {
    plan: Plan,
    keys: Vec<[Wire; 3]>,
    top: Vec<Wire>,
    blinds: [Wire; 3],
}

fn sources(terms: &Terms, keepers: &[usize], slot: usize) -> Result<Sources, Abort> {
    let (all, count, mut keys) = ((1 << terms.n) - 1, keepers.len(), Vec::new());
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: terms.slots == 1 };
    let mut p = Program::new(terms, parties);
    let top = p.source_in_all_slots(count);
    for i in 0..count {
        let family = Family::Known(keepers[i], 0);
        keys.push([p.source(family, Ring::K, 2), p.source(family, Ring::F, 1), p.source(family, Ring::P, 6)]);
    }
    let (low, mask) = (p.source(Family::All, Ring::F, count), p.source(Family::All, Ring::P, 6 * count));
    p.turn_to(slot);
    let blinds = [low, mask, p.source(Family::All, Ring::K, count)];
    Ok(Sources { plan: p.outside()?, keys, top, blinds })
}

/// The stream that wraps the last values of a keeper, from the bytes of its first three keys.
fn wrap(limits: &Limits, view: &Digest, keeper: usize, keys: &[u8], bytes: &mut [u8]) {
    let mut pad = Zeroizing::new(vec![0; bytes.len()]);
    hash::oracle("serac/wrap", &[view, &[keeper as u8], keys]).squeeze(&mut pad);
    for i in 0..if limits.holds(rule::WRAP) { bytes.len() } else { 0 } {
        bytes[i] ^= pad[i];
    }
}

/// The stream of the lock of a keeper, from the bytes of its four keys.
fn lock(view: &Digest, keeper: usize, keys: &[u8]) -> Stream {
    hash::oracle("serac/lock", &[view, &[keeper as u8], keys])
}

/// One value for each wire.
type Four = (K, F, Six, K);

/// The points of the four wires. Those over K carry their weights, and the first one has a point in each slot.
struct Wires {
    top: Vec<K>,
    low: F,
    gap: u64,
    test: K,
}

impl Drop for Wires {
    fn drop(&mut self) {
        self.top.zeroize();
        self.low.zeroize();
        self.gap.zeroize();
        self.test.zeroize();
    }
}

/// The planes of W less the reply to the top, with the four digits end to end in each plane.
fn differences(m: usize, view: &View, attempt: &Attempt) -> Zeroizing<Vec<u64>> {
    let w = CORE / 64;
    let mut all = vec![0u64; m * 4 * w];
    for i in 0..4 * m {
        all[i * w..(i + 1) * w].copy_from_slice(&attempt.w[i % 4][i / 4 * w..][..w]);
    }
    for i in 0..4 * w {
        all[i] ^= view.top[i];
    }
    Zeroizing::new(all)
}

/// The point of the wire on the top in one slot.
fn on_top(c: &Cores, z: &[K; 8], runs: &Runs, all: &[u64], s: &mut Stream) -> K {
    let (m, count, mut sum) = (c.small().m, values::count(runs), K::ZERO);
    let len = 4 * (4 * c.stages * count).div_ceil(256);
    let mut part = vec![0u64; m * len];
    for b in 0..4 * c.stages {
        values::gather_bits(&mut part, b * count, all, b * c.block(), m, runs);
    }
    for i in 0..len / 4 {
        sum = sum.plus(&k::pack(z, m, &part, len, 4 * i).times(&K::draw(s)));
    }
    part.zeroize();
    sum
}

/// The differences at the places of group g of the low part.
fn group(rest: &[u32], low: &[u32], g: usize) -> F {
    let mut x = [0; fq::DEGREE];
    for i in 0..if 11 * g + 11 < CORE { 11 } else { CORE - 11 * g } {
        x[i] = ring::sub(rest[11 * g + i], low[11 * g + i]);
    }
    F(x)
}

/// The points of the wire on the top in each slot, and of the wire on the low part.
fn weighed(
    c: &Cores,
    limits: &Limits,
    d: &Digest,
    view: &View,
    attempt: &Attempt,
    rest: &[u32],
) -> (Vec<K>, F) {
    let (e, mut top, mut low) = (c.small(), Vec::with_capacity(c.slots), F::ZERO);
    let (z, mut s, all) =
        (K::powers(e), hash::oracle("serac/weights", &[d]), differences(e.m, view, attempt));
    for slot in 0..c.slots {
        top.push(on_top(c, &z, &limits.slots[slot].0, &all, &mut s));
    }
    for g in 0..CORE.div_ceil(11) {
        low = low.plus(&group(rest, &view.low, g).times(&F::draw(&mut s)));
    }
    (top, low)
}

/// The weights of a signer at each slot.
fn weights(c: &Cores, signers: Set, me: usize) -> Vec<K> {
    let (e, mut out) = (c.small(), Vec::new());
    for s in 0..c.slots {
        out.push(K::embed(e, e.lagrange_at(signers, me, c.slot(s))));
    }
    out
}

/// The four wires, from the points of xi' - 16 c s_2 and of T(c) plus the mask, and the kit.
fn wires(
    c: &Cores,
    limits: &Limits,
    d: &Digest,
    view: &View,
    attempt: &Attempt,
    (rest, point, kit): (&[u32], u64, &Kit),
    weights: &[K],
) -> Wires {
    let (top, low) = weighed(c, limits, d, view, attempt, rest);
    let test = deposits::embed(&K::powers(c.small()), deposits::failing(kit, view.d));
    let mut out = Wires { top, low, gap: prime::sub(point, view.d), test };
    for s in 0..c.slots {
        out.top[s] = if limits.holds(rule::TOP_WIRE) { out.top[s].times(&weights[s]) } else { K::ZERO };
    }
    out.low = if limits.holds(rule::LOW_WIRE) { out.low } else { F::ZERO };
    out.gap = if limits.holds(rule::MASK_WIRE) { out.gap } else { 0 };
    out.test = if limits.holds(rule::TEST_WIRE) { out.test.times(&weights[kit.slot]) } else { K::ZERO };
    out
}

/// The terms toward keeper number i, with the blinds number b and the weights in K, modulo q and modulo P.
fn terms(from: &Sources, drawn: &Outside, x: &Wires, i: usize, b: usize, weight: &(K, u32, u64)) -> Four {
    let (own, mut first) = (drawn.k(from.keys[i][0]), K::ZERO);
    for s in 0..x.top.len() {
        first = first.plus(&drawn.k(from.top[s])[b].times(&x.top[s]));
    }
    let second = drawn.f(from.blinds[0])[b].times(&x.low).plus(&drawn.f(from.keys[i][1])[0]);
    let third =
        Six::of(&drawn.p(from.blinds[1])[6 * b..]).scale(x.gap).plus(&Six::of(drawn.p(from.keys[i][2])));
    let last = drawn.k(from.blinds[2])[b].times(&x.test).plus(&own[1].times(&weight.0));
    (first.plus(&own[0].times(&weight.0)), second.scale(weight.1), third.scale(weight.2), last)
}

/// x plus a pad, or minus it.
fn padded(x: &Four, pad: &Four, add: bool) -> Four {
    let second = if add { x.1.plus(&pad.1) } else { x.1.minus(&pad.1) };
    let third = if add { x.2.plus(&pad.2) } else { x.2.minus(&pad.2) };
    (x.0.plus(&pad.0), second, third, x.3.plus(&pad.3))
}

/// Adds four pads toward each keeper in turn, or subtracts them.
fn pad(all: &mut [Four], s: &mut Stream, add: bool) {
    for i in 0..all.len() {
        let pad = (K::draw(s), F::draw(s), Six::draw(s), K::draw(s));
        all[i] = padded(&all[i], &pad, add);
    }
}

/// Keeper number i wraps the last values and locks the response.
fn cover(
    limits: &Limits,
    view: &Digest,
    me: usize,
    keys: &[Wire; 3],
    drawn: &Outside,
    last: &mut [u8],
    z: &mut [u32],
) {
    let mut own = Vec::with_capacity(FIRST + 32);
    drawn.known_k(keys[0])[0].encode(&mut own);
    wire::put_f(&mut own, &drawn.known_f(keys[1])[0]);
    Six::of(drawn.known_p(keys[2])).encode(&mut own);
    wrap(limits, view, me, &own, last);
    drawn.known_k(keys[0])[1].encode(&mut own);
    sign::pad(z, &mut lock(view, me, &own), true);
    own.zeroize();
}

/// Appends the first three values toward each keeper, and gives the bytes of all last values.
fn put(all: &[Four], out: &mut Vec<u8>) -> Vec<u8> {
    let mut last = Vec::with_capacity(32 * all.len());
    for i in 0..all.len() {
        all[i].0.encode(out);
        wire::put_f(out, &all[i].1);
        all[i].2.encode(out);
        all[i].3.encode(&mut last);
    }
    last
}

/// Appends the message, from the drawn keys and blinds.
fn message(
    step: &Step,
    share: &Share,
    layer: &[Key],
    limits: &Limits,
    (from, drawn): (&Sources, &Outside),
    view: &View,
    attempt: &Attempt,
    held: (&[u32], u64, &Kit),
    out: &mut Vec<u8>,
) {
    let (c, me, signers) = (&share.group.profile.cores, share.me, members(step.signers));
    let at_slots = weights(c, step.signers, me);
    let x = wires(c, limits, &step.d, view, attempt, held, &at_slots);
    let weight = (at_slots[0], fq::lagrange(step.signers, me), prime::lagrange(step.signers, me));
    let mut all = Vec::with_capacity(c.f + 1);
    for i in 0..c.f + 1 {
        let b = if limits.holds(rule::BLINDS) { i } else { 0 };
        all.push(terms(from, drawn, &x, i, b, &weight));
    }
    let (others, mut z) = (step.others(me, limits), step.response(share, view, attempt));
    for o in 0..others.len() {
        pad(&mut all, &mut step.pads(share, layer, others[o], "serac/release-pad", 0), me < others[o]);
        sign::pad(&mut z, &mut step.pads(share, layer, others[o], "serac/response", 0), me < others[o]);
    }
    let start = out.len();
    out.reserve(limits.sent_bytes(&view.parts, c.stages + 1, me) + 64);
    let mut last = put(&all, out);
    for i in 0..c.f + 1 {
        if signers[i] == me {
            cover(limits, &step.d, me, &from.keys[i], drawn, &mut last, &mut z);
        }
    }
    ct::open_slice(&z);
    out.extend_from_slice(&last);
    wire::put_values(out, &z, 23);
    ct::open_slice(&out[start..]);
    // With no items left, the padding between their fields is overwritten too.
    all.clear();
    all.zeroize();
    last.zeroize();
}

/// Appends the message of a signer, from its points of xi' - 16 c s_2 and of T(c) plus the mask, and the kit.
pub fn send(
    step: &Step,
    share: &Share,
    keys: &Keys,
    layer: &[Key],
    limits: &Limits,
    view: &View,
    attempt: &Attempt,
    held: (&[u32], u64, &Kit),
    out: &mut Vec<u8>,
) -> Result<(), Abort> {
    let from = sources(&keys.terms, &members(step.signers)[..share.group.profile.cores.f + 1], held.2.slot)?;
    let name = hash::digest("serac/release", &[&share.group.kid, &step.d]);
    let drawn = draw::outside(keys, &from.plan, &name);
    message(step, share, layer, limits, (&from, &drawn), view, attempt, held, out);
    Ok(())
}

/// Adds the first three values toward a keeper from their bytes.
fn add_first(sums: &mut (K, F, Six), part: &[u8]) -> Result<(), Abort> {
    let (second, third) = (wire::take_f(&part[32..64])?, Six::decode(&part[64..])?);
    *sums = (sums.0.plus(&K::decode(part)), sums.1.plus(&second), sums.2.plus(&third));
    Ok(())
}

/// The bytes of the sums of the first three values toward keeper number i, over count messages.
fn first(messages: &[Vec<u8>], count: usize, i: usize) -> Result<Vec<u8>, Abort> {
    let (mut sums, mut good) = ((K::ZERO, F::ZERO, Six::default()), true);
    for j in 0..count {
        good &= add_first(&mut sums, &messages[j][FIRST * i..FIRST * (i + 1)]).is_ok();
    }
    let mut out = Vec::with_capacity(FIRST + 32);
    sums.0.encode(&mut out);
    wire::put_f(&mut out, &sums.1);
    sums.2.encode(&mut out);
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// The first three keys of all keepers, and the sum of their wraps.
fn wraps(
    limits: &Limits,
    view: &Digest,
    all: &[usize],
    messages: &[Vec<u8>],
) -> Result<(Vec<Vec<u8>>, Vec<u8>), Abort> {
    let count = limits.profile.cores.f + 1;
    let (mut keys, mut last, mut good) = (Vec::new(), vec![0u8; 32 * count], true);
    for i in 0..count {
        match first(messages, all.len(), i) {
            Ok(bytes) => {
                wrap(limits, view, all[i], &bytes, &mut last);
                keys.push(bytes);
            }
            Err(_) => good = false,
        }
    }
    if good { Ok((keys, last)) } else { Err(Abort::Malformed) }
}

/// Adds the last values and the response of one message, which begin at byte at.
fn add_last(last: &mut [u8], z: &mut [u32], message: &[u8], at: usize) -> Result<(), Abort> {
    let sent = wire::take_residues(&message[at + last.len()..], NONCE)?;
    for i in 0..last.len() {
        last[i] ^= message[at + i];
    }
    for l in 0..NONCE {
        z[l] = ring::add(z[l], sent[l]);
    }
    Ok(())
}

/// The sum of the responses with the locks taken off. It is uniform unless all four wires are zero.
pub fn open(limits: &Limits, view: &Digest, signers: Set, messages: &[Vec<u8>]) -> Result<Vec<u32>, Abort> {
    let (all, count, mut good) = (members(signers), limits.profile.cores.f + 1, true);
    let ((mut keys, mut last), mut z) = (wraps(limits, view, &all, messages)?, vec![0; NONCE]);
    for j in 0..all.len() {
        good &= add_last(&mut last, &mut z, &messages[j], FIRST * count).is_ok();
    }
    if !good {
        return Err(Abort::Malformed);
    }
    for i in 0..count {
        keys[i].extend_from_slice(&last[32 * i..32 * (i + 1)]);
        sign::pad(&mut z, &mut lock(view, all[i], &keys[i]), false);
    }
    Ok(z)
}

/// The first and the fourth key of a keeper.
#[cfg(feature = "lab")]
pub fn own_keys(step: &Step, kid: &Digest, keys: &Keys, slot: usize) -> Vec<K> {
    let keepers = &members(step.signers)[..keys.terms.f + 1];
    let (from, name) =
        (sources(&keys.terms, keepers, slot).unwrap(), hash::digest("serac/release", &[kid, &step.d]));
    let at = keepers.iter().position(|j| *j == keys.me).unwrap();
    draw::outside(keys, &from.plan, &name).known_k(from.keys[at][0]).to_vec()
}

/// Its points of the fourth key and of the fourth blind of each keeper.
#[cfg(feature = "lab")]
pub fn own_points(step: &Step, kid: &Digest, keys: &Keys, slot: usize) -> Vec<(K, K)> {
    let keepers = &members(step.signers)[..keys.terms.f + 1];
    let from = sources(&keys.terms, keepers, slot).unwrap();
    let drawn = draw::outside(keys, &from.plan, &hash::digest("serac/release", &[kid, &step.d]));
    (0..keepers.len()).map(|i| (drawn.k(from.keys[i][0])[1], drawn.k(from.blinds[2])[i])).collect()
}

/// The bytes of the four keys of a keeper.
#[cfg(feature = "lab")]
pub fn own_bytes(step: &Step, kid: &Digest, keys: &Keys, slot: usize) -> Vec<u8> {
    let keepers = &members(step.signers)[..keys.terms.f + 1];
    let (from, mut out) = (sources(&keys.terms, keepers, slot).unwrap(), Vec::new());
    let drawn = draw::outside(keys, &from.plan, &hash::digest("serac/release", &[kid, &step.d]));
    let own = from.keys[keepers.iter().position(|j| *j == keys.me).unwrap()];
    drawn.known_k(own[0])[0].encode(&mut out);
    wire::put_f(&mut out, &drawn.known_f(own[1])[0]);
    Six::of(drawn.known_p(own[2])).encode(&mut out);
    drawn.known_k(own[0])[1].encode(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Profile;

    /// A value out of range toward any keeper, or in the response, of any message.
    #[test]
    fn a_false_value_at_any_place_is_refused() {
        let limits = Limits::new(&Profile::row(5, 5, 2, 1).unwrap());
        let good = vec![vec![0u8; 3 * (FIRST + 32) + wire::bytes(NONCE, 23)]; 5];
        assert!(open(&limits, &[0; 64], 31, &good).is_ok());
        let places = (0..3).flat_map(|i| [FIRST * i + 32, FIRST * i + 64]).chain([3 * (FIRST + 32)]);
        for (j, at) in places.flat_map(|at| (0..5).map(move |j| (j, at))) {
            let mut bad = good.clone();
            bad[j][at..at + 7].fill(255);
            assert_eq!(open(&limits, &[0; 64], 31, &bad).err(), Some(Abort::Malformed));
        }
    }
}
