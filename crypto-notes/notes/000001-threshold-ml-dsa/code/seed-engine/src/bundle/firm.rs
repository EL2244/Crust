//! The vectors of firm messages: bundles on sets of slots among any senders, and whole points of bits.
use super::*;
use crate::firm::crew::Crew;
use crate::firm::pads;
use crate::firm::pads::Class;
use crate::firm::pads::Label;
use crate::firm::words::Ask;
use crate::gr::Element;
use crate::lam;
use crate::program::Form;
use crate::program::firm::Carry;
use crate::program::firm::Load;
use crate::program::members;
use crate::store::Data;

/// The product of x - a at the point x of holder j, over the slots of a range but one and over a set of holders.
pub(crate) fn zeros(
    terms: &Terms,
    class: Class,
    j: usize,
    slots: (usize, usize),
    but: usize,
    holders: Set,
) -> u32 {
    let (e, field, list, mut out) =
        (terms.small(), Field { short: class == Class::Short }, members(holders), 1);
    for s in slots.0..slots.0 + slots.1 {
        if s != but && class == Class::Bits {
            out = e.mul(out as u8, (j as u8 + 1) ^ terms.slot(s)) as u32;
        } else if s != but {
            out = field.mul(out, (j + 1 + s) as u32);
        }
    }
    for i in 0..list.len() {
        if class == Class::Bits {
            out = e.mul(out as u8, (j as u8 + 1) ^ (list[i] as u8 + 1)) as u32;
        } else {
            out = field.mul(out, field.sub(j as u32 + 1, list[i] as u32 + 1));
        }
    }
    out
}

/// I_s at the point of holder j: 1 at slot s, and zero at the other slots of the range.
pub(crate) fn indicator(terms: &Terms, class: Class, j: usize, slots: (usize, usize), s: usize) -> u32 {
    let (e, field, mut under) = (terms.small(), Field { short: class == Class::Short }, 1);
    for t in slots.0..slots.0 + slots.1 {
        if t != s && class == Class::Bits {
            under = e.mul(under as u8, terms.slot(s) ^ terms.slot(t)) as u32;
        } else if t != s {
            under = field.mul(under, field.sub(t as u32, s as u32));
        }
    }
    let over = zeros(terms, class, j, slots, s, 0);
    if class == Class::Bits {
        e.mul(over as u8, e.inverse(under as u8)) as u32
    } else {
        field.mul(over, field.inverse(under))
    }
}

/// The weight of sender j over a panel at a slot.
pub(crate) fn weight(terms: &Terms, class: Class, panel: Set, j: usize, s: usize) -> u32 {
    match class {
        Class::Bits => terms.small().lagrange_at(panel, j, terms.slot(s)) as u32,
        Class::Long => fq::lagrange_at(panel, j, s),
        Class::Short => fp::lagrange_at(panel, j, s),
        _ => 0,
    }
}

/// Adds a times x to sum, for planes of elements of E or for residues.
pub(crate) fn add_scaled(terms: &Terms, class: Class, sum: &mut Data, x: &Data, a: u32) {
    match sum {
        Data::Words(sum) => {
            let e = terms.small();
            e.add_scaled(sum, x.words(), x.words().len() / e.m, a as u8)
        }
        Data::Residues(sum) => Field { short: class == Class::Short }.add_scaled(sum, x.residues(), a),
        _ => {}
    }
}

/// Zeros in the form of a vector.
fn nought(terms: &Terms, load: &Load) -> Data {
    if load.ask.class == Class::Bits {
        Data::Words(vec![0; terms.small().m * load.ask.count.div_ceil(64)])
    } else {
        Data::Residues(vec![0; load.ask.count])
    }
}

/// Lays the points of lanes out by their coordinates: lane at + l goes to point i of block b, for at + l = b points + i.
fn lay(e: Small, blocks: &mut [u64], x: &[u64], (at, count): (usize, usize), points: usize) {
    let (parts, each, w) = (runs(at, count, points), count.div_ceil(64), points.div_ceil(64));
    for k in 0..parts.len() {
        let [b, first, from, len] = parts[k];
        for c in 0..e.m {
            wire::copy_bits(
                &mut blocks[(b * e.m + c) * w..][..w],
                first,
                &x[c * each..(c + 1) * each],
                from,
                len,
            );
        }
    }
}

/// Adds the sum of factor z^b times block b, and clears the blocks.
fn gather(e: Small, sum: &mut [u64], blocks: &mut [u64], mut factor: u8) {
    let w = sum.len() / e.m;
    for b in 0..e.m {
        e.add_scaled(sum, &blocks[b * e.m * w..(b + 1) * e.m * w], w, factor);
        factor = e.double(factor);
    }
    blocks.fill(0);
}

/// A packed place: its number, its slot and its first lane there.
type Packed = (usize, usize, usize);

/// Adds a times x to residues.
fn add_residues(field: Field, sum: &mut Data, x: &[u32], a: u32) {
    if let Data::Residues(sum) = sum {
        field.add_scaled(sum, x, a);
    }
}

/// The points of the form of a place on residues, less its mask.
fn residue_part(store: &Store, step: &Step) -> Data {
    let (field, mut out) = (Field { short: step.ring == Ring::Short }, points_of(store, step));
    if let Some(mask) = step.mask {
        add_residues(field, &mut out, store.point(mask).residues(), field.sub(0, 1));
    }
    out
}

/// The points of the form of a place on bits or residues, less its mask.
pub(crate) fn part(plan: &Plan, store: &Store, step: &Step) -> Data {
    match step.ring {
        Ring::Z(n) => Data::Wide(wide_part(plan.terms.small(), store, step, n)),
        Ring::Bit => Data::Words(form(plan.terms.small(), store, step)),
        _ => residue_part(store, step),
    }
}

/// The term of holder me at a plain place on bits of a run.
fn plain_term(plan: &Plan, store: &Store, step: &Step, points: usize, me: usize) -> Vec<u64> {
    let (terms, w) = (plan.terms(), points.div_ceil(64));
    let e = terms.small();
    let (mut sum, mut blocks) = (vec![0u64; e.m * w], vec![0u64; e.m * (e.m * w)]);
    lay(e, &mut blocks, part(plan, store, step).words(), (0, step.count), points);
    gather(e, &mut sum, &mut blocks, weight(terms, Class::Bits, step.senders, me, step.slot) as u8);
    for k in 0..step.parts.len() {
        let a = weight(terms, Class::Bits, step.senders, me, plan.nodes[step.parts[k].0].slot);
        lay(e, &mut blocks, store.point(step.parts[k]).words(), (0, step.count), points);
        gather(e, &mut sum, &mut blocks, a as u8);
    }
    sum
}

/// Lays out the places on bits in slot s.
fn lay_slot(plan: &Plan, store: &Store, steps: &[Packed], (s, points): (usize, usize), blocks: &mut [u64]) {
    for i in 0..steps.len() {
        if steps[i].1 == s {
            let step = &plan.steps[steps[i].0];
            let x = part(plan, store, step);
            lay(plan.terms.small(), blocks, x.words(), (steps[i].2, step.count), points);
        }
    }
}

/// The term of holder me in a bundle of bits.
fn bit_term(plan: &Plan, store: &Store, steps: &[Packed], ask: Ask, me: usize) -> Vec<u64> {
    let (terms, w) = (plan.terms(), ask.count.div_ceil(64));
    let e = terms.small();
    let (mut sum, mut blocks) = (vec![0u64; e.m * w], vec![0u64; e.m * (e.m * w)]);
    for s in ask.slots.0..ask.slots.0 + ask.slots.1 {
        let factor = indicator(terms, Class::Bits, me, ask.slots, s);
        lay_slot(plan, store, steps, (s, ask.count), &mut blocks);
        gather(e, &mut sum, &mut blocks, factor as u8);
    }
    sum
}

/// Adds factor times the places on residues in slot s.
fn add_slot(
    plan: &Plan,
    store: &Store,
    steps: &[Packed],
    (s, field, factor): (usize, Field, u32),
    sum: &mut [u32],
) {
    for i in 0..steps.len() {
        if steps[i].1 == s {
            let x = part(plan, store, &plan.steps[steps[i].0]);
            field.add_scaled(&mut sum[steps[i].2..], x.residues(), factor);
        }
    }
}

/// The term of holder me in a bundle of residues.
fn residue_term(plan: &Plan, store: &Store, steps: &[Packed], ask: Ask, me: usize) -> Vec<u32> {
    let (field, mut sum) = (Field { short: ask.class == Class::Short }, vec![0; ask.count]);
    for s in ask.slots.0..ask.slots.0 + ask.slots.1 {
        let factor = indicator(plan.terms(), ask.class, me, ask.slots, s);
        add_slot(plan, store, steps, (s, field, factor), &mut sum);
    }
    sum
}

/// The term of holder me in a bundle, or at a plain place on bits of a run, before its cover or word.
pub(crate) fn term(plan: &Plan, store: &Store, load: &Load, me: usize) -> Data {
    let (ask, bits) = (load.ask, load.ask.class == Class::Bits);
    if ask.class == Class::Wide {
        return Data::Wide(wide_term(plan, store, load, me));
    }
    match &load.carry {
        Carry::Packed(steps) if bits => Data::Words(bit_term(plan, store, steps, ask, me)),
        Carry::Packed(steps) => Data::Residues(residue_term(plan, store, steps, ask, me)),
        Carry::Plain(at) if bits => Data::Words(plain_term(plan, store, &plan.steps[*at], ask.count, me)),
        _ => nought(&plan.terms, load),
    }
}

/// The m planes of count elements from bytes that hold them one plane after another.
fn planes(m: usize, bytes: &[u8], count: usize) -> Vec<u64> {
    let (w, mut all) = (count.div_ceil(64), vec![0u64; bytes.len().div_ceil(8)]);
    let mut out = vec![0u64; m * w];
    for i in 0..bytes.len() {
        all[i / 8] |= (bytes[i] as u64) << (8 * (i % 8));
    }
    for c in 0..m {
        wire::copy_bits(&mut out[c * w..(c + 1) * w], 0, &all, c * count, count);
    }
    all.zeroize();
    out
}

/// The numbers of the keys for covers, for bits in the order of their weights at holder me, and these weights.
fn ordered(terms: &Terms, crew: &Crew, me: usize, ask: Ask) -> (Vec<usize>, Vec<u32>) {
    let (bits, mut order, mut weights) = (ask.class == Class::Bits, Vec::new(), Vec::new());
    let mut by_weight = vec![Vec::new(); if bits { 256 } else { 1 }];
    for i in 0..crew.sets.len() {
        let a = zeros(terms, ask.class, me, ask.slots, usize::MAX, crew.preparers & !crew.sets[i]);
        weights.push(a);
        by_weight[if bits { a as usize } else { 0 }].push(i);
    }
    for a in 0..by_weight.len() {
        order.extend_from_slice(&by_weight[a]);
    }
    (order, weights)
}

/// Adds a stream of bits to those of its weight a. After the last of them it adds a times their sum to the term.
fn add_held(
    (terms, points): (&Terms, usize),
    (bytes, a, last): (&[u8], u32, bool),
    held: &mut [u8],
    sum: &mut Data,
) {
    for i in 0..held.len() {
        held[i] ^= bytes[i];
    }
    if last {
        add_scaled(terms, Class::Bits, sum, &Data::Words(planes(terms.small().m, held, points)), a);
        held.fill(0);
    }
}

/// Adds the streams of the keys from number first on in the order.
fn add_streams(
    (terms, ask): (&Terms, Ask),
    (order, weights, first): (&[usize], &[u32], usize),
    (bytes, values): (&[Vec<u8>], &[Vec<u32>]),
    held: &mut [u8],
    sum: &mut Data,
) {
    let bits = ask.class == Class::Bits;
    for k in 0..if bits { bytes.len() } else { values.len() } {
        let (at, a) = (first + k, weights[order[first + k]]);
        if bits {
            let last = at + 1 == order.len() || weights[order[at + 1]] != a;
            add_held((terms, ask.count), (&bytes[k], a, last), held, sum);
        } else {
            add_residues(Field { short: ask.class == Class::Short }, sum, &values[k], a);
        }
    }
}

/// Adds the cover of holder me to its term in a bundle. The streams are read from their start. For bits they
/// have the form of the message, and the streams of keys with one weight are summed first.
pub(crate) fn cover(terms: &Terms, crew: &Crew, me: usize, label: &Label, load: &Load, sum: &mut Data) {
    let (ask, bits) = (load.ask, load.ask.class == Class::Bits);
    let ((order, weights), count) =
        (ordered(terms, crew, me, ask), if bits { load.bytes } else { ask.count });
    let mut held = vec![0u8; if bits { count } else { 0 }];
    let (mut keys, mut sets) = ([[0u8; 32]; LANES], [0; LANES]);
    for first in 0..order.len().div_ceil(LANES) {
        let rest = &order[LANES * first..];
        let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
        for k in 0..these.len() {
            (keys[k], sets[k]) = (crew.covers[these[k]], crew.sets[these[k]]);
        }
        let (mut bytes, mut values) = pads::streams(label, &keys[..these.len()], &sets[..these.len()], count);
        add_streams((terms, ask), (&order, &weights, LANES * first), (&bytes, &values), &mut held, sum);
        bytes.zeroize();
        values.zeroize();
    }
    keys.zeroize();
}

/// Appends elements of E, one plane after another with no fill between them, or residues.
pub(crate) fn put(terms: &Terms, load: &Load, x: &Data, out: &mut Vec<u8>) {
    let (m, count) = (terms.small().m, load.ask.count);
    if load.ask.class == Class::Bits {
        let (w, mut all) = (count.div_ceil(64), vec![0u64; (m * count).div_ceil(64)]);
        for c in 0..m {
            wire::copy_bits(&mut all, c * count, &x.words()[c * w..(c + 1) * w], 0, count);
        }
        wire::put_bits(out, &all, m * count);
        all.zeroize();
    } else if load.ask.class == Class::Wide {
        wire::put_wide(out, x.wide(), bits(load));
    } else {
        wire::put_values(out, x.residues(), if load.ask.class == Class::Short { 10 } else { 23 });
    }
}

/// The elements of a bundle, of bare points or of a plain place on bits of a run, from the bytes of one sender.
pub(crate) fn take(terms: &Terms, load: &Load, bytes: &[u8]) -> Result<Data, Abort> {
    let (m, count) = (terms.small().m, load.ask.count);
    match load.ask.class {
        Class::Bits => {
            wire::take_bits(bytes, m * count)?;
            Ok(Data::Words(planes(m, bytes, count)))
        }
        Class::Long => Ok(Data::Residues(wire::take_residues(bytes, count)?)),
        Class::Short => Ok(Data::Residues(fp::take(bytes, count)?)),
        _ => Ok(Data::Wide(wire::take_wide(bytes, m * count, bits(load))?)),
    }
}

/// The reply to one place, from the elements in its slot.
fn reply(step: &Step, sum: &Data, at: usize, points: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(step.size());
    if step.ring == Ring::Bit {
        let (parts, mut words) = (runs(at, step.count, points), vec![0; step.count.div_ceil(64)]);
        let w = points.div_ceil(64);
        for k in 0..parts.len() {
            let [b, first, from, len] = parts[k];
            wire::copy_bits(&mut words, from, &sum.words()[b * w..(b + 1) * w], first, len);
        }
        wire::put_bits(&mut out, &words, step.count);
    } else {
        let bits = if step.ring == Ring::Short { 10 } else { 23 };
        wire::put_values(&mut out, &sum.residues()[at..at + step.count], bits);
    }
    out
}

/// The weighted sum of the elements of all senders at slot s.
fn slot_sum(terms: &Terms, load: &Load, sent: &[Data], s: usize) -> Data {
    let (mut sum, list, class) = (nought(terms, load), members(load.senders), load.ask.class);
    let plain = matches!(load.carry, Carry::Plain(_));
    for j in 0..list.len() {
        let a = if plain { 1 } else { weight(terms, class, load.senders, list[j], s) };
        add_scaled(terms, class, &mut sum, &sent[j], a);
    }
    sum
}

/// Whether one of these places lies in slot s.
fn in_slot(steps: &[Packed], s: usize) -> bool {
    let mut out = false;
    for i in 0..steps.len() {
        out |= steps[i].1 == s;
    }
    out
}

/// Appends the replies to the places in slot s.
fn replies(plan: &Plan, steps: &[Packed], (s, points): (usize, usize), sum: &Data, out: &mut Replies) {
    for i in 0..steps.len() {
        if steps[i].1 == s {
            out.push((steps[i].0, reply(&plan.steps[steps[i].0], sum, steps[i].2, points)));
        }
    }
}

/// The places of a vector.
fn places(plan: &Plan, load: &Load) -> Vec<Packed> {
    match &load.carry {
        Carry::Packed(steps) => steps.clone(),
        Carry::Plain(at) | Carry::Bare(at) | Carry::List(at) => vec![(*at, plan.steps[*at].slot, 0)],
    }
}

fn narrow_open(plan: &Plan, load: &Load, sent: &[Data]) -> Replies {
    let (terms, steps, mut out) = (plan.terms(), places(plan, load), Vec::new());
    for s in 0..plan.terms().slots {
        if in_slot(&steps, s) {
            replies(plan, &steps, (s, load.ask.count), &slot_sum(terms, load, sent, s), &mut out);
        }
    }
    out
}

/// Replies with the numbers of their places.
type Replies = Vec<(usize, Vec<u8>)>;

/// The replies to the places of such a vector, with their numbers, from the elements of all its senders.
pub(crate) fn open(plan: &Plan, load: &Load, sent: &[Data]) -> Replies {
    if load.ask.class == Class::Wide { wide_open(plan, load, sent) } else { narrow_open(plan, load, sent) }
}

/// The bits of the values of a vector modulo 2^n.
pub(crate) fn bits(load: &Load) -> usize {
    if let Ring::Z(n) | Ring::L(n) = load.ring { n } else { 0 }
}

/// As zeros, in the Galois ring and at any point.
pub(crate) fn wide_zeros(terms: &Terms, x: u8, slots: (usize, usize), but: usize, holders: Set) -> Element {
    let (list, mut at) = (members(holders), Vec::new());
    for s in slots.0..slots.0 + slots.1 {
        if s != but {
            at.push(terms.slot(s));
        }
    }
    for i in 0..list.len() {
        at.push(list[i] as u8 + 1);
    }
    ring_zeros(terms.small(), x, &at)
}

/// As indicator, in the Galois ring.
pub(crate) fn wide_indicator(terms: &Terms, j: usize, slots: (usize, usize), s: usize) -> Element {
    let (e, under) = (terms.small(), wide_zeros(terms, terms.slot(s), slots, s, 0));
    gr::mul(e, &wide_zeros(terms, j as u8 + 1, slots, s, 0), &gr::inverse(e, &under))
}

/// The points of a star, which come from the store if they are there.
fn star(e: Small, store: &Store, (x, s): (Wire, Wire), count: usize, n: usize) -> Vec<u64> {
    if store.star((x, s)).is_empty() {
        return lam::star(e, store.point(x).wide(), store.point(s).wide(), n);
    }
    let mut out = vec![0u64; e.m * count];
    out.copy_from_slice(store.star((x, s)));
    out
}

/// The points of a form on count values modulo 2^n.
fn wide_form(e: Small, store: &Store, form: &Form, count: usize, n: usize) -> Vec<u64> {
    let mut out = match form.star {
        Some(wires) => star(e, store, wires, count, n),
        None => vec![0u64; e.m * count],
    };
    for t in 0..form.products.len() {
        let (x, y) = (store.point(form.products[t].0).wide(), store.point(form.products[t].1).wide());
        lam::add_product(e, &mut out, x, y, n);
    }
    if let Some(a) = form.linear {
        let x = store.point(a).wide();
        for i in 0..out.len() {
            out[i] = out[i].wrapping_add(x[i]);
        }
    }
    out
}

/// The points of the form of an open place modulo 2^n.
fn wide_part(e: Small, store: &Store, step: &Step, n: usize) -> Vec<u64> {
    match &step.form {
        Some(form) => wide_form(e, store, form, step.count, n),
        None => vec![0u64; e.m * step.count],
    }
}

/// As lay, for values modulo 2^n.
fn lay_wide(e: Small, blocks: &mut [u64], x: &[u64], (at, count): (usize, usize), points: usize) {
    let parts = runs(at, count, points);
    for k in 0..parts.len() {
        let [d, first, from, len] = parts[k];
        for c in 0..e.m {
            blocks[(d * e.m + c) * points + first..][..len].copy_from_slice(&x[c * count + from..][..len]);
        }
    }
}

/// Lays out the places modulo 2^n in slot s.
fn lay_wide_slot(
    plan: &Plan,
    store: &Store,
    steps: &[Packed],
    (s, points, n): (usize, usize, usize),
    blocks: &mut [u64],
) {
    for i in 0..steps.len() {
        if steps[i].1 == s {
            let (e, step) = (plan.terms.small(), &plan.steps[steps[i].0]);
            let mut x = wide_part(e, store, step, n);
            lay_wide(e, blocks, &x, (steps[i].2, step.count), points);
            x.zeroize();
        }
    }
}

/// The term of holder me in a bundle modulo 2^n.
fn wide_bundle(plan: &Plan, store: &Store, steps: &[Packed], (ask, n): (Ask, usize), me: usize) -> Vec<u64> {
    let (terms, points) = (plan.terms(), ask.count);
    let e = terms.small();
    let (mut sum, mut blocks) = (vec![0u64; e.m * points], vec![0u64; e.m * e.m * points]);
    for s in ask.slots.0..ask.slots.0 + ask.slots.1 {
        let factors = gr::columns(e, &wide_indicator(terms, me, ask.slots, s));
        blocks.fill(0);
        lay_wide_slot(plan, store, steps, (s, points, n), &mut blocks);
        for d in 0..if in_slot(steps, s) { e.m } else { 0 } {
            gr::add_scaled(e, &mut sum, &blocks[d * e.m * points..(d + 1) * e.m * points], &factors[d], n);
        }
    }
    blocks.zeroize();
    sum
}

fn wide_term(plan: &Plan, store: &Store, load: &Load, me: usize) -> Vec<u64> {
    match &load.carry {
        Carry::Packed(steps) => wide_bundle(plan, store, steps, (load.ask, bits(load)), me),
        _ => vec![0u64; plan.terms.small().m * load.ask.count],
    }
}

/// Room for the covers of the bundles modulo 2^n, the most values of one, and their slots.
fn wide_room(m: usize, loads: &[Load]) -> (Vec<Data>, usize, (usize, usize)) {
    let (mut out, mut most, mut slots) = (Vec::new(), 0, (0, 0));
    for i in 0..loads.len() {
        let packed = matches!(loads[i].carry, Carry::Packed(_));
        if packed && matches!(loads[i].ring, Ring::Z(_)) {
            let len = m * loads[i].ask.count;
            out.push(Data::Wide(vec![0; len]));
            (most, slots) = (if len > most { len } else { most }, loads[i].ask.slots);
        } else {
            out.push(Data::None);
        }
    }
    (out, most, slots)
}

/// Adds a times the first values of a stream to a cover modulo 2^n, and gives the units that it has read.
fn add_cover((e, n): (Small, usize), units: &[u32], a: &Element, pad: &mut [u64], sum: &mut [u64]) -> usize {
    let len = sum.len();
    for l in 0..len {
        pad[l] = pads::value(units, n, l, len);
    }
    gr::add_scaled(e, sum, &pad[..len], a, n);
    pads::units(n) * len
}

/// The same for a vector that has such a cover, from an offset on.
fn cover_load(
    (e, n): (Small, usize),
    (units, at): (&[u32], usize),
    a: &Element,
    pad: &mut [u64],
    cover: &mut Data,
) -> usize {
    if let Data::Wide(sum) = cover { add_cover((e, n), &units[at..], a, pad, sum) } else { 0 }
}

/// Adds one stream to all covers.
fn cover_all(e: Small, loads: &[Load], (units, a): (&[u32], &Element), pad: &mut [u64], out: &mut [Data]) {
    let mut at = 0;
    for i in 0..loads.len() {
        at += cover_load((e, bits(&loads[i])), (units, at), a, pad, &mut out[i]);
    }
}

/// The covers of holder me for all bundles modulo 2^n of a round of a batch, by the numbers of the vectors.
pub(crate) fn wide_covers(plan: &Plan, crew: &Crew, me: usize, label: &Label, loads: &[Load]) -> Vec<Data> {
    let (terms, count) = (plan.terms(), plan.cover_at(loads, loads.len()));
    let e = terms.small();
    let (mut out, most, slots) = wide_room(e.m, loads);
    let (mut keys, mut sets, mut pad) = ([[0u8; 32]; LANES], [0; LANES], vec![0u64; most]);
    for first in 0..if count > 0 { crew.sets.len().div_ceil(LANES) } else { 0 } {
        let here = LANES.min(crew.sets.len() - LANES * first);
        keys[..here].copy_from_slice(&crew.covers[LANES * first..][..here]);
        sets[..here].copy_from_slice(&crew.sets[LANES * first..][..here]);
        let mut values = pads::streams(label, &keys[..here], &sets[..here], count).1;
        for k in 0..here {
            let a = wide_zeros(terms, me as u8 + 1, slots, usize::MAX, crew.preparers & !sets[k]);
            cover_all(e, loads, (&values[k], &a), &mut pad, &mut out);
        }
        values.zeroize();
    }
    keys.zeroize();
    pad.zeroize();
    out
}

/// The weighted sum of the values of all senders at slot s.
fn wide_sum(terms: &Terms, load: &Load, sent: &[Data], s: usize) -> Vec<u64> {
    let (e, list, n) = (terms.small(), members(load.senders), bits(load));
    let mut sum = vec![0u64; e.m * load.ask.count];
    for j in 0..list.len() {
        let a = gr::lagrange(e, load.senders, list[j], terms.slot(s));
        gr::add_scaled(e, &mut sum, sent[j].wide(), &a, n);
    }
    sum
}

/// As replies, modulo 2^n.
fn wide_replies(plan: &Plan, steps: &[Packed], (s, n): (usize, usize), sum: &[u64], out: &mut Replies) {
    for i in 0..steps.len() {
        if steps[i].1 == s {
            let mut bytes = Vec::new();
            wire::put_wide(&mut bytes, &sum[steps[i].2..][..plan.steps[steps[i].0].count], n);
            out.push((steps[i].0, bytes));
        }
    }
}

fn wide_slots(plan: &Plan, load: &Load, (first, len): (usize, usize), sent: &[Data]) -> Replies {
    let (steps, mut out) = (places(plan, load), Vec::new());
    for s in first..first + len {
        wide_replies(plan, &steps, (s, bits(load)), &wide_sum(plan.terms(), load, sent, s), &mut out);
    }
    out
}

fn wide_open(plan: &Plan, load: &Load, sent: &[Data]) -> Replies {
    let packed = matches!(load.carry, Carry::Packed(_));
    if packed { wide_slots(plan, load, load.ask.slots, sent) } else { Vec::new() }
}
