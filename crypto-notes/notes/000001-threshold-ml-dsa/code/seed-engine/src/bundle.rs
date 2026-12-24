//! Slots as transport: the packed places of a round travel as one vector of points in each ring, under a cover.
use crate::Abort;
use crate::Set;
use crate::fp;
use crate::fq;
use crate::gr;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::lanes::LANES;
use crate::pads::Pads;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Step;
use crate::program::Wire;
use crate::small::Small;
use crate::store::Store;
use crate::terms;
use crate::terms::Part;
use crate::terms::dot;
use crate::terms::points_of;
use crate::wire;
use mldsa::ring;
use zeroize::Zeroize;

#[cfg(feature = "firm")]
pub(crate) mod firm;

/// I_s at the point x: the polynomial with the value 1 at slot s and zeros at the other slots.
fn indicator(terms: &Terms, s: usize, x: u8) -> u8 {
    let (e, mut out) = (terms.small(), 1);
    for t in 0..terms.slots {
        if t != s {
            out = e.mul(out, e.mul(x ^ terms.slot(t), e.inverse(terms.slot(s) ^ terms.slot(t))));
        }
    }
    out
}

/// z_B at the point of holder j: zero on all slots and at all holders outside B.
fn word(terms: &Terms, crew: Set, j: usize) -> u8 {
    let (e, x, mut out) = (terms.small(), j as u8 + 1, 1);
    for s in 0..terms.slots {
        out = e.mul(out, x ^ terms.slot(s));
    }
    for l in 0..terms.n {
        if (crew >> l) & 1 == 0 {
            out = e.mul(out, x ^ (l as u8 + 1));
        }
    }
    out
}

/// Words that a product takes at a time.
const RUN: usize = 16;

#[inline(always)]
fn xor_into(to: &mut [u64], x: &[u64]) {
    for i in 0..to.len() {
        to[i] ^= x[i];
    }
}

#[inline(always)]
fn and_into(to: &mut [u64], x: &[u64], y: &[u64]) {
    for i in 0..to.len() {
        to[i] ^= x[i] & y[i];
    }
}

/// Reduces the planes of z^m to z^(2m - 2).
#[inline(always)]
fn lower(e: Small, p: &mut [[u64; RUN]; 15]) {
    for k in 0..e.m - 1 {
        let top = p[2 * e.m - 2 - k];
        add_low(e, p, &top, e.m - 2 - k);
    }
}

/// Adds the plane top times the low terms of the modulus, from plane at on.
#[inline(always)]
fn add_low(e: Small, p: &mut [[u64; RUN]; 15], top: &[u64; RUN], at: usize) {
    for c in 0..e.m {
        if (e.low >> c) & 1 == 1 {
            xor_into(&mut p[at + c], top);
        }
    }
}

/// Adds x y in E, lane by lane.
pub(crate) fn add_product(e: Small, out: &mut [u64], x: &[u64], y: &[u64]) {
    let (m, w, mut from) = (e.m, out.len() / e.m, 0);
    let mut p = [[0u64; RUN]; 15];
    while from < w {
        let len = if w - from < RUN { w - from } else { RUN };
        p = [[0; RUN]; 15];
        for a in 0..m {
            for b in 0..m {
                and_into(&mut p[a + b][..len], &x[a * w + from..][..len], &y[b * w + from..][..len]);
            }
        }
        lower(e, &mut p);
        for c in 0..m {
            xor_into(&mut out[c * w + from..][..len], &p[c][..len]);
        }
        from += len;
    }
    p.zeroize();
}

/// The points of the form of a place less its mask.
fn form(e: Small, store: &Store, step: &Step) -> Vec<u64> {
    let mut out = vec![0u64; e.m * step.count.div_ceil(64)];
    if let Some(d) = &step.dot {
        dot::points(store, d, e, &mut out);
    }
    if let Some(form) = &step.form {
        for t in 0..form.products.len() {
            let (a, b) = form.products[t];
            add_product(e, &mut out, store.point(a).words(), store.point(b).words());
        }
        add_wire(&mut out, store, form.linear);
    }
    add_wire(&mut out, store, step.mask);
    out
}

fn add_wire(out: &mut [u64], store: &Store, wire: Option<Wire>) {
    if let Some(w) = wire {
        xor_into(out, store.point(w).words());
    }
}

/// Copies the points of a place that starts at lane at of its slot into the blocks of the coordinates.
fn lay(blocks: &mut [u64], x: &[u64], m: usize, at: usize, count: usize, points: usize) {
    let (parts, w, each) = (runs(at, count, points), points.div_ceil(64), count.div_ceil(64));
    for k in 0..parts.len() {
        let part = parts[k];
        for c in 0..m {
            let into = &mut blocks[(part[0] * m + c) * w..][..w];
            wire::copy_bits(into, part[1], &x[c * each..(c + 1) * each], part[2], part[3]);
        }
    }
}

/// The runs of a place that starts at lane at of its slot: coordinate, point, lane of the place, and length.
fn runs(at: usize, count: usize, points: usize) -> Vec<[usize; 4]> {
    let (mut out, mut done) = (Vec::new(), 0);
    while done < count {
        let (b, first) = ((at + done) / points, (at + done) % points);
        let len = if points - first < count - done { points - first } else { count - done };
        out.push([b, first, done, len]);
        done += len;
    }
    out
}

/// Adds the cover of this holder to m planes of words. Keys with one weight are summed first.
fn cover(keys: &Keys, r: usize, view: &Digest, points: usize, out: &mut [u64]) {
    let (e, w, mut by_weight) = (keys.terms.small(), points.div_ceil(64), vec![Vec::new(); 256]);
    for i in 0..keys.crews.len() {
        by_weight[word(&keys.terms, keys.crews[i], keys.me) as usize].push(i);
    }
    let (mut order, mut weights) = (Vec::with_capacity(keys.crews.len()), Vec::new());
    for a in 0..256 {
        order.extend_from_slice(&by_weight[a]);
        weights.resize(order.len(), a as u8);
    }
    let (len, mut planes) = (e.m * points / 8, vec![0u64; e.m * w]);
    let mut sum = Part::Bytes(vec![0; len]);
    for first in 0..order.len().div_ceil(LANES) {
        let rest = &order[LANES * first..];
        let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
        let mut pads = Pads::covers(keys, "seed-engine/cover-bits", these, r, view, len);
        for k in 0..these.len() {
            let at = LANES * first + k;
            pads.add(k, &mut sum, true);
            if let (Part::Bytes(x), true) =
                (&mut sum, at + 1 == order.len() || weights[at + 1] != weights[at])
            {
                read(x, points, &mut planes);
                e.add_scaled(out, &planes, w, weights[at]);
                x.fill(0);
            }
        }
    }
    planes.zeroize();
}

/// Planes of words from planes of bytes.
fn read(bytes: &[u8], points: usize, planes: &mut [u64]) {
    let (w, each) = (points.div_ceil(64), points / 8);
    planes.fill(0);
    for c in 0..planes.len() / if w > 0 { w } else { 1 } {
        for i in 0..each {
            planes[c * w + i / 8] |= (bytes[c * each + i] as u64) << (8 * (i % 8));
        }
    }
}

/// Arithmetic modulo p if short is set, and else modulo q.
#[derive(Clone, Copy)]
struct Field {
    short: bool,
}

impl Field {
    fn ring(self) -> Ring {
        if self.short { Ring::Short } else { Ring::Residue }
    }

    #[inline(always)]
    fn add(self, a: u32, b: u32) -> u32 {
        if self.short { fp::add(a, b) } else { ring::add(a, b) }
    }

    #[inline(always)]
    fn sub(self, a: u32, b: u32) -> u32 {
        if self.short { fp::sub(a, b) } else { ring::sub(a, b) }
    }

    #[inline(always)]
    fn mul(self, a: u32, b: u32) -> u32 {
        if self.short { fp::mul(a, b) } else { ring::mul(a, b) }
    }

    fn inverse(self, a: u32) -> u32 {
        if self.short { fp::inverse(a) } else { fq::inverse(a) }
    }

    /// Adds a x to sum.
    fn add_scaled(self, sum: &mut [u32], x: &[u32], a: u32) {
        if self.short {
            for l in 0..x.len() {
                sum[l] = fp::reduce(a.wrapping_mul(x[l]).wrapping_add(sum[l]));
            }
        } else {
            for l in 0..x.len() {
                sum[l] = ring::add(sum[l], ring::mul(a, x[l]));
            }
        }
    }

    /// Adds a times the form of a place less its mask.
    fn add_form(self, sum: &mut [u32], store: &Store, step: &Step, a: u32) {
        self.add_scaled(sum, points_of(store, step).residues(), a);
        if let Some(mask) = step.mask {
            self.add_scaled(sum, store.point(mask).residues(), self.sub(0, a));
        }
    }

    /// The product of x - a over the slots but one and over the holders outside a set.
    fn zeros(self, terms: &Terms, x: u32, but: usize, crew: Set) -> u32 {
        let mut out = 1;
        for s in 0..terms.slots {
            if s != but {
                out = self.mul(out, self.add(x, s as u32));
            }
        }
        for l in 0..terms.n {
            if (crew >> l) & 1 == 0 {
                out = self.mul(out, self.sub(x, l as u32 + 1));
            }
        }
        out
    }
}

/// Adds the values of a pad times a weight, and clears the pad.
fn add_pad(field: Field, sum: &mut [u32], part: &mut Part, weight: u32) {
    if let Part::Values(pad) | Part::Short(pad) = part {
        field.add_scaled(sum, pad, weight);
        pad.fill(0);
    }
}

/// Adds the cover of this holder to a bundle of residues.
fn cover_residues(keys: &Keys, r: usize, view: &Digest, field: Field, sum: &mut [u32]) {
    let (terms, points, x, mut order) = (&keys.terms, sum.len(), keys.me as u32 + 1, Vec::new());
    let mut part = if field.short { Part::Short(vec![0; points]) } else { Part::Values(vec![0; points]) };
    for i in 0..keys.crews.len() {
        order.push(i);
    }
    for first in 0..order.len().div_ceil(LANES) {
        let rest = &order[LANES * first..];
        let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
        let mut pads = if field.short {
            Pads::covers(keys, "seed-engine/cover-short", these, r, view, 4 * points + 1024)
        } else {
            Pads::covers(keys, "seed-engine/cover-residues", these, r, view, 4 * points + 1024)
        };
        for k in 0..these.len() {
            pads.add(k, &mut part, true);
            add_pad(field, sum, &mut part, field.zeros(terms, x, terms.slots, keys.crews[these[k]]));
        }
    }
}

/// Appends this holder's bundle of residues modulo q or p.
fn send_residues(
    keys: &Keys,
    plan: &Plan,
    store: &Store,
    (r, field): (usize, Field),
    view: Option<&Digest>,
    out: &mut Vec<u8>,
) {
    let (terms, points, x) = (&keys.terms, plan.bundle(r, field.ring()), keys.me as u32 + 1);
    if points == 0 {
        return;
    }
    let (mut sum, mut at) = (vec![0u32; points], vec![0; terms.slots]);
    for i in 0..plan.rounds[r - 1].len() {
        let step = &plan.steps[plan.rounds[r - 1][i]];
        if let (Some(s), true) = (step.packed, step.ring == field.ring()) {
            let there = field.inverse(field.zeros(terms, field.sub(0, s as u32), s, Set::MAX));
            let factor = field.mul(field.zeros(terms, x, s, Set::MAX), there);
            field.add_form(&mut sum[at[s]..], store, step, factor);
            at[s] += step.count;
        }
    }
    if let Some(view) = view {
        cover_residues(keys, r, view, field, &mut sum);
    }
    wire::put_values(out, &sum, if field.short { 10 } else { 23 });
    sum.zeroize();
}

/// Appends this holder's bundles of bits and of residues in round r. Tests may leave the covers out.
pub fn send(keys: &Keys, plan: &Plan, store: &Store, r: usize, view: Option<&Digest>, out: &mut Vec<u8>) {
    send_bits(keys, plan, store, r, view, out);
    send_residues(keys, plan, store, (r, Field { short: false }), view, out);
    send_residues(keys, plan, store, (r, Field { short: true }), view, out);
}

fn send_bits(keys: &Keys, plan: &Plan, store: &Store, r: usize, view: Option<&Digest>, out: &mut Vec<u8>) {
    let (terms, points) = (&keys.terms, plan.bundle(r, Ring::Bit));
    if points == 0 {
        return;
    }
    let (e, w) = (terms.small(), points.div_ceil(64));
    let (mut sum, mut blocks) = (vec![0u64; e.m * w], vec![0u64; e.m * e.m * w]);
    for s in 0..terms.slots {
        let mut at = 0;
        blocks.fill(0);
        for i in 0..plan.rounds[r - 1].len() {
            let step = &plan.steps[plan.rounds[r - 1][i]];
            if step.packed == Some(s) && step.ring == Ring::Bit {
                let mut x = form(e, store, step);
                lay(&mut blocks, &x, e.m, at, step.count, points);
                x.zeroize();
                at += step.count;
            }
        }
        let mut factor = indicator(terms, s, keys.me as u8 + 1);
        for b in 0..e.m {
            e.add_scaled(&mut sum, &blocks[b * e.m * w..(b + 1) * e.m * w], w, factor);
            factor = e.double(factor);
        }
    }
    if let Some(view) = view {
        cover(keys, r, view, points, &mut sum);
    }
    for c in 0..e.m {
        wire::put_bits(out, &sum[c * w..(c + 1) * w], points);
    }
    sum.zeroize();
    blocks.zeroize();
}

/// The values on each slot of the bundles of a round: planes of bits, and residues modulo q and modulo p.
struct Slots {
    bits: Vec<Vec<u64>>,
    residues: Vec<Vec<u32>>,
    short: Vec<Vec<u32>>,
}

/// Adds the bundles that open the message of holder j, with these numbers of points.
fn add_bundle(plan: &Plan, j: usize, message: &[u8], sizes: [usize; 3], to: &mut Slots) -> Result<(), Abort> {
    let (terms, all, e) = (&plan.terms, plan.parties.preparers, plan.terms.small());
    let (first, w) = (e.m * sizes[0] / 8, sizes[0].div_ceil(64));
    let second = first + Ring::Residue.bytes(sizes[1]);
    let values = wire::take_residues(&message[first..second], sizes[1])?;
    let others = fp::take(&message[second..second + Ring::Short.bytes(sizes[2])], sizes[2])?;
    let mut planes = vec![0u64; e.m * w];
    read(&message[..first], sizes[0], &mut planes);
    for s in 0..terms.slots {
        e.add_scaled(&mut to.bits[s], &planes, w, e.lagrange_at(all, j, terms.slot(s)));
        Field { short: false }.add_scaled(&mut to.residues[s], &values, fq::lagrange_at(all, j, s));
        Field { short: true }.add_scaled(&mut to.short[s], &others, fp::lagrange_at(all, j, s));
    }
    Ok(())
}

fn add_bundles(plan: &Plan, messages: &[Vec<u8>], sizes: [usize; 3], to: &mut Slots) -> Result<(), Abort> {
    for j in 0..messages.len() {
        add_bundle(plan, j, &messages[j], sizes, to)?;
    }
    Ok(())
}

/// The count lanes from lane at on of the planes of a slot.
fn lanes_of(planes: &[u64], at: usize, count: usize, points: usize) -> Vec<u64> {
    let (parts, w, mut words) = (runs(at, count, points), points.div_ceil(64), vec![0; count.div_ceil(64)]);
    for k in 0..parts.len() {
        let part = parts[k];
        wire::copy_bits(&mut words, part[2], &planes[part[0] * w..(part[0] + 1) * w], part[1], part[3]);
    }
    words
}

/// The reply to a packed place of bits or residues. at holds the lanes that earlier places of its slot took.
fn reply(step: &Step, slots: &Slots, points: usize, at: &mut [[usize; 3]]) -> Vec<u8> {
    let mut out = Vec::new();
    if let Some(s) = step.packed {
        if step.ring == Ring::Bit {
            wire::put_bits(&mut out, &lanes_of(&slots.bits[s], at[s][0], step.count, points), step.count);
            at[s][0] += step.count;
        } else if step.ring == Ring::Short {
            wire::put_values(&mut out, &slots.short[s][at[s][2]..at[s][2] + step.count], 10);
            at[s][2] += step.count;
        } else if step.ring == Ring::Residue {
            wire::put_values(&mut out, &slots.residues[s][at[s][1]..at[s][1] + step.count], 23);
            at[s][1] += step.count;
        }
    }
    out
}

/// The replies to the packed places of bits and of residues in round r, and nothing for other places.
pub fn open(plan: &Plan, r: usize, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let (count, places) = (plan.terms.slots, &plan.rounds[r - 1]);
    let sizes = [plan.bundle(r, Ring::Bit), plan.bundle(r, Ring::Residue), plan.bundle(r, Ring::Short)];
    let mut slots = Slots {
        bits: vec![vec![0; plan.terms.small().m * sizes[0].div_ceil(64)]; count],
        residues: vec![vec![0; sizes[1]]; count],
        short: vec![vec![0; sizes[2]]; count],
    };
    add_bundles(plan, messages, sizes, &mut slots)?;
    let (mut at, mut out) = (vec![[0; 3]; count], Vec::with_capacity(places.len()));
    for i in 0..places.len() {
        out.push(reply(&plan.steps[places[i]], &slots, sizes[0], &mut at));
    }
    Ok(out)
}

/// The product of x - a over the points a of a list, in the Galois ring.
fn ring_zeros(e: Small, x: u8, at: &[u8]) -> gr::Element {
    let mut out = gr::ONE;
    for i in 0..at.len() {
        out = gr::mul(e, &out, &gr::sub(&gr::lift(x), &gr::lift(at[i])));
    }
    out
}

/// The points of all slots but one.
fn other_slots(terms: &Terms, s: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for t in 0..terms.slots {
        if t != s {
            out.push(terms.slot(t));
        }
    }
    out
}

/// The weight of a set in the cover: on_slots times the factors off[l] of the holders outside it.
fn ring_word(e: Small, on_slots: &gr::Element, off: &[gr::Element], crew: Set) -> gr::Element {
    let mut out = *on_slots;
    for l in 0..off.len() {
        if (crew >> l) & 1 == 0 {
            out = gr::mul(e, &out, &off[l]);
        }
    }
    out
}

/// Adds the values of a pad times a weight.
fn add_ring_pad(e: Small, sum: &mut [u64], part: &Part, weight: &gr::Element) {
    if let Part::Wide(w, n) = part {
        gr::add_scaled(e, sum, w, weight, *n);
    }
}

/// Adds the next pads of stream k to the planes of the bundles, times a weight.
fn add_ring_pads(
    e: Small,
    pads: &mut Pads,
    k: usize,
    bundles: &[(usize, usize)],
    weight: &gr::Element,
    sums: &mut [Vec<u64>],
) {
    for b in 0..bundles.len() {
        let mut points = Part::Wide(vec![0; sums[b].len()], bundles[b].0);
        pads.add(k, &mut points, true);
        add_ring_pad(e, &mut sums[b], &points, weight);
    }
}

/// The bytes of the bundles.
fn ring_bytes(e: Small, bundles: &[(usize, usize)]) -> usize {
    let mut len = 0;
    for b in 0..bundles.len() {
        len += wire::bytes(e.m * bundles[b].1, bundles[b].0);
    }
    len
}

/// Adds the covers of this holder to the planes of the bundles.
fn ring_cover(keys: &Keys, r: usize, view: &Digest, bundles: &[(usize, usize)], sums: &mut [Vec<u64>]) {
    let (e, x) = (keys.terms.small(), keys.me as u8 + 1);
    let (on_slots, len) = (ring_zeros(e, x, &other_slots(&keys.terms, usize::MAX)), ring_bytes(e, bundles));
    let (mut order, mut off) = (Vec::new(), Vec::new());
    for l in 0..keys.terms.n {
        off.push(ring_zeros(e, x, &[l as u8 + 1]));
    }
    for i in 0..keys.crews.len() {
        order.push(i);
    }
    for first in 0..order.len().div_ceil(LANES) {
        let rest = &order[LANES * first..];
        let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
        let mut pads = Pads::covers(keys, "seed-engine/cover-ring", these, r, view, len);
        for k in 0..these.len() {
            let weight = ring_word(e, &on_slots, &off, keys.crews[these[k]]);
            add_ring_pads(e, &mut pads, k, bundles, &weight, sums);
        }
    }
}

/// Appends this holder's bundles of values modulo 2^n in round r. Tests may leave the covers out.
pub fn send_rings(
    keys: &Keys,
    plan: &Plan,
    store: &mut Store,
    r: usize,
    view: Option<&Digest>,
    out: &mut Vec<u8>,
) {
    let bundles = plan.ring_bundles(r);
    if !bundles.is_empty() {
        send_these(keys, plan, store, (r, &bundles), view, out);
    }
}

/// For each slot s, the columns of the product with I_s at this holder's point.
fn ring_factors(keys: &Keys) -> Vec<[gr::Element; 8]> {
    let (e, mut out) = (keys.terms.small(), Vec::new());
    for s in 0..keys.terms.slots {
        let others = other_slots(&keys.terms, s);
        let under = gr::inverse(e, &ring_zeros(e, keys.terms.slot(s), &others));
        out.push(gr::columns(e, &gr::mul(e, &ring_zeros(e, keys.me as u8 + 1, &others), &under)));
    }
    out
}

/// The same as lay, for values modulo 2^n.
fn lay_ring(blocks: &mut [u64], x: &[u64], m: usize, at: usize, count: usize, points: usize) {
    let parts = runs(at, count, points);
    for k in 0..parts.len() {
        let part = parts[k];
        for c in 0..m {
            let into = &mut blocks[(part[0] * m + c) * points + part[1]..][..part[3]];
            into.copy_from_slice(&x[c * count + part[2]..][..part[3]]);
        }
    }
}

/// Fills the blocks of slot s from the places modulo 2^n of round r, and gives the number of their lanes.
fn ring_blocks(
    e: Small,
    plan: &Plan,
    store: &mut Store,
    (r, s): (usize, usize),
    (n, points): (usize, usize),
    blocks: &mut [u64],
) -> usize {
    let mut at = 0;
    for i in 0..plan.rounds[r - 1].len() {
        let step = &plan.steps[plan.rounds[r - 1][i]];
        if step.packed == Some(s) && step.ring == Ring::Z(n) {
            let mut x = terms::ring_form(e, store, step, n);
            lay_ring(blocks, &x, e.m, at, step.count, points);
            x.zeroize();
            at += step.count;
        }
    }
    at
}

/// Adds the first count blocks, each times its factor.
fn add_blocks(e: Small, sum: &mut [u64], blocks: &[u64], factors: &[gr::Element; 8], count: usize, n: usize) {
    let len = sum.len();
    for d in 0..count {
        gr::add_scaled(e, sum, &blocks[d * len..(d + 1) * len], &factors[d], n);
    }
}

/// The planes of the bundle modulo 2^n, before its cover.
fn ring_bundle(
    e: Small,
    plan: &Plan,
    store: &mut Store,
    r: usize,
    (n, points): (usize, usize),
    factors: &[[gr::Element; 8]],
) -> Vec<u64> {
    let (mut sum, mut blocks) = (vec![0u64; e.m * points], vec![0u64; e.m * e.m * points]);
    for s in 0..factors.len() {
        blocks.fill(0);
        let lanes = ring_blocks(e, plan, store, (r, s), (n, points), &mut blocks);
        add_blocks(e, &mut sum, &blocks, &factors[s], e.m * (lanes > 0) as usize, n);
    }
    blocks.zeroize();
    sum
}

fn send_these(
    keys: &Keys,
    plan: &Plan,
    store: &mut Store,
    (r, bundles): (usize, &[(usize, usize)]),
    view: Option<&Digest>,
    out: &mut Vec<u8>,
) {
    let (e, factors, mut sums) = (keys.terms.small(), ring_factors(keys), Vec::new());
    for b in 0..bundles.len() {
        sums.push(ring_bundle(e, plan, store, r, bundles[b], &factors));
    }
    if let Some(view) = view {
        ring_cover(keys, r, view, bundles, &mut sums);
    }
    for b in 0..bundles.len() {
        wire::put_wide(out, &sums[b], bundles[b].0);
    }
    sums.zeroize();
}

/// Writes the replies to the packed places modulo 2^n of round r. Their bundles start at byte from of each message.
pub fn open_rings(
    plan: &Plan,
    r: usize,
    messages: &[Vec<u8>],
    from: usize,
    out: &mut [Vec<u8>],
) -> Result<(), Abort> {
    let bundles = plan.ring_bundles(r);
    if bundles.is_empty() { Ok(()) } else { open_these(plan, r, &bundles, messages, from, out) }
}

/// The weight of holder j at slot s, at j slots + s.
fn ring_weights(plan: &Plan) -> Vec<gr::Element> {
    let (terms, mut out) = (&plan.terms, Vec::new());
    let e = terms.small();
    for i in 0..terms.n * terms.slots {
        out.push(gr::lagrange(e, plan.parties.preparers, i / terms.slots, terms.slot(i % terms.slots)));
    }
    out
}

/// Adds the planes that these bytes hold to each slot, times the weights of their holder.
fn add_ring(
    e: Small,
    part: &[u8],
    (n, points): (usize, usize),
    weights: &[gr::Element],
    slots: &mut [Vec<u64>],
) -> Result<(), Abort> {
    let planes = wire::take_wide(part, e.m * points, n)?;
    for s in 0..slots.len() {
        gr::add_scaled(e, &mut slots[s], &planes, &weights[s], n);
    }
    Ok(())
}

/// The same for the bundles of all holders, which start at byte from of their messages.
fn add_rings(
    terms: &Terms,
    messages: &[Vec<u8>],
    from: usize,
    (n, points): (usize, usize),
    weights: &[gr::Element],
    slots: &mut [Vec<u64>],
) -> Result<(), Abort> {
    let e = terms.small();
    let len = wire::bytes(e.m * points, n);
    for j in 0..terms.n {
        add_ring(e, &messages[j][from..from + len], (n, points), &weights[j * terms.slots..], slots)?;
    }
    Ok(())
}

/// Appends its lanes to the reply to a place, if it is packed modulo 2^n. at holds the lanes that earlier places took.
fn ring_reply(step: &Step, n: usize, slots: &[Vec<u64>], at: &mut [usize], out: &mut Vec<u8>) {
    if let (Some(s), true) = (step.packed, step.ring == Ring::Z(n)) {
        wire::put_wide(out, &slots[s][at[s]..at[s] + step.count], n);
        at[s] += step.count;
    }
}

/// Opens one bundle.
fn open_ring(
    plan: &Plan,
    (r, from): (usize, usize),
    (n, points): (usize, usize),
    weights: &[gr::Element],
    messages: &[Vec<u8>],
    out: &mut [Vec<u8>],
) -> Result<(), Abort> {
    let (terms, places) = (&plan.terms, &plan.rounds[r - 1]);
    let (mut slots, mut at) = (vec![vec![0u64; terms.small().m * points]; terms.slots], vec![0; terms.slots]);
    add_rings(terms, messages, from, (n, points), weights, &mut slots)?;
    for i in 0..places.len() {
        ring_reply(&plan.steps[places[i]], n, &slots, &mut at, &mut out[i]);
    }
    Ok(())
}

fn open_these(
    plan: &Plan,
    r: usize,
    bundles: &[(usize, usize)],
    messages: &[Vec<u8>],
    mut from: usize,
    out: &mut [Vec<u8>],
) -> Result<(), Abort> {
    let (e, weights) = (plan.terms.small(), ring_weights(plan));
    for b in 0..bundles.len() {
        open_ring(plan, (r, from), bundles[b], &weights, messages, out)?;
        from += wire::bytes(e.m * bundles[b].1, bundles[b].0);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::{Long, sets};

    /// The rank of the words of all sets that miss the cheaters.
    fn rank(t: &Terms, cheaters: Set) -> usize {
        let (e, mut base) = (t.small(), Vec::<(usize, Vec<u8>)>::new());
        for crew in t.covers().into_iter().filter(|b| b & cheaters == 0) {
            let mut row: Vec<u8> = (0..t.n).map(|j| word(t, crew, j)).collect();
            for (at, other) in &base {
                let factor = e.mul(row[*at], e.inverse(other[*at]));
                row.iter_mut().zip(other).for_each(|(x, y)| *x ^= e.mul(factor, *y));
            }
            base.extend(row.iter().position(|&x| x != 0).map(|at| (at, row)));
        }
        base.len()
    }

    #[test]
    fn regions_share_blocks_only_with_their_copies() {
        use crate::program::{Family, Form, Parties, Program};
        let t = Terms { n: 7, f: 2, holders: [0; 64], long: Long::Aes, slots: 3 };
        let mut p =
            Program::new(&t, Parties { preparers: 127, outsiders: 0, wide: 127, narrow: 7, folds: false });
        for s in 0..3 {
            p.turn_to(s);
            let (x, (_, a), (_, b)) = (p.source(Family::All, Ring::Bit, 200), p.paired(9), p.paired(9));
            p.keep(Form::product(x, x, None), 127, 0);
            p.open(Form::product(a, b, None), 127, 0);
        }
        let all = p.finish().unwrap().regions;
        let end = |i: usize| all[i].start + all[i].unit.blocks(all[i].len);
        let first = |i: usize| all[i].copy.unwrap_or(i);
        for (i, k) in (0..all.len()).flat_map(|i| (0..i).map(move |k| (i, k))) {
            let meet = all[i].stream == all[k].stream && all[i].start < end(k) && all[k].start < end(i);
            assert_eq!(meet, first(i) == first(k));
        }
        assert!(all.iter().filter(|r| r.copy.is_some()).count() >= 8);
    }

    #[test]
    fn hidden_covers_span_all_words_that_are_zero_at_the_cheaters() {
        let terms = |f| Terms { n: 3 * f + 1, f, holders: [0; 64], long: Long::Aes, slots: f + 1 };
        assert_eq!([2, 3, 4, 8].map(|f| terms(f).covers().len()), [17, 52, 176, 11792]);
        assert_eq!([0, 1].map(|j| terms(8).covers_of(j).len()), [6380, 2915]);
        for t in [1, 2, 3, 4].map(terms) {
            assert!(sets(t.n, t.f, 0).into_iter().all(|c| rank(&t, c) == t.n - t.f - t.slots));
            assert!(
                sets(t.n, t.f + 1, 0).into_iter().any(|c| rank(&t, c) < t.n - t.f - 1 - t.slots || t.f == 1)
            );
        }
    }
}
