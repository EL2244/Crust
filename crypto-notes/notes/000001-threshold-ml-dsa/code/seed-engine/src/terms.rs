//! Sums of bits, the terms that a sender weighs, and the wires that replies give.
pub mod dot;
pub mod large;

use crate::Set;
use crate::fp;
use crate::fp::P;
use crate::fq;
use crate::fq::DEGREE;
use crate::fq::F;
use crate::gr;
use crate::k::K;
use crate::k::Wide;
use crate::keys::Terms;
use crate::lam;
use crate::lam::Lam;
use crate::pick;
use crate::prime;
use crate::prime::Six;
use crate::program::Form;
use crate::program::Op;
use crate::program::Picks;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Step;
use crate::program::Wire;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use crate::wire;
use mldsa::ring;
use zeroize::Zeroize;

/// Adds one to each of count lanes.
fn flip_all(words: &mut [u64], count: usize) {
    for i in 0..count / 64 {
        words[i] = !words[i];
    }
    if !count.is_multiple_of(64) {
        words[count / 64] ^= (1 << (count % 64)) - 1;
    }
}

fn xor_into(into: &mut [u64], x: &[u64]) {
    for i in 0..x.len() {
        into[i] ^= x[i];
    }
}

/// The sum that an operation gives, on vectors of m planes: points, or values for m = 1.
fn linear(plan: &Plan, of: &[Data], publics: &[Data], at: usize, m: usize) -> Vec<u64> {
    let (count, w) = (plan.nodes[at].count, plan.nodes[at].count.div_ceil(64));
    match &plan.nodes[at].op {
        Op::Xor(a, b) => {
            let mut out = of[a.0].words().to_vec();
            xor_into(&mut out, of[b.0].words());
            out
        }
        Op::Not(a) => {
            let mut out = of[a.0].words().to_vec();
            flip_all(&mut out, count);
            out
        }
        Op::And(a, p) => {
            let (mut out, bits) = (of[a.0].words().to_vec(), publics[p.0].words());
            for c in 0..m {
                let plane = &mut out[c * w..(c + 1) * w];
                for i in 0..w {
                    plane[i] &= bits[i];
                }
            }
            out
        }
        Op::Flip(a, p) => {
            let mut out = of[a.0].words().to_vec();
            xor_into(&mut out, publics[p.0].words());
            out
        }
        Op::Sum(parts, one) => {
            let mut out = of[parts[0].0].words().to_vec();
            for i in 1..parts.len() {
                xor_into(&mut out, of[parts[i].0].words());
            }
            if *one {
                flip_all(&mut out, count);
            }
            out
        }
        Op::Low(a) => {
            let (mut out, x) = (vec![0; m * w], of[a.0].wide());
            for c in 0..m {
                for i in 0..count {
                    out[c * w + i / 64] |= (x[c * count + i] & 1) << (i % 64);
                }
            }
            out
        }
        Op::Concat(parts) => {
            let (mut out, mut to) = (vec![0; m * w], 0);
            for i in 0..parts.len() {
                let (a, from, len) = parts[i];
                let (source, step) = (of[a.0].words(), plan.nodes[a.0].count.div_ceil(64));
                for c in 0..m {
                    let plane = &source[c * step..(c + 1) * step];
                    wire::copy_bits(&mut out[c * w..(c + 1) * w], to, plane, from, len);
                }
                to += len;
            }
            out
        }
        Op::Pick(from, by) => pick::lanes(plan, of, from, publics[by.0.0].residues(), m),
        Op::Zero => vec![0; m * w],
        _ => Vec::new(),
    }
}

/// The wires that an operation reads.
pub fn operands(op: &Op) -> Vec<Wire> {
    match op {
        Op::Xor(a, b) => vec![*a, *b],
        Op::Not(a) | Op::And(a, _) | Op::Flip(a, _) | Op::Low(a) => vec![*a],
        Op::Sum(parts, _) => parts.clone(),
        Op::Concat(parts) => {
            let mut out = Vec::with_capacity(parts.len());
            for i in 0..parts.len() {
                out.push(parts[i].0);
            }
            out
        }
        Op::Pick(from, _) => from.clone(),
        _ => Vec::new(),
    }
}

/// Forms the points of a sum of bits or of a value of a set, and its values if this party knows them. False if an
/// operand is not there yet.
pub fn form(plan: &Plan, store: &mut Store, at: usize, e: Small, me: usize) -> bool {
    let node = &plan.nodes[at];
    let (knows, w) = ((node.known >> me) & 1 == 1, node.count.div_ceil(64));
    if let Op::OfSet(set) = node.op {
        if knows && !store.values[at].is_some() {
            return false;
        }
        let (mut out, phi) = (vec![0; e.m * w], e.phi_at(set, me, plan.terms.slot(node.slot)));
        for c in 0..e.m {
            if (phi >> c) & 1 == 1 {
                out[c * w..(c + 1) * w].copy_from_slice(store.values[at].words());
            }
        }
        store.points[at] = Data::Words(out);
        return true;
    }
    let (reads, mut there) = (operands(&node.op), true);
    for i in 0..reads.len() {
        there &= store.points[reads[i].0].is_some() && (!knows || store.values[reads[i].0].is_some());
    }
    if let Op::And(_, p) | Op::Flip(_, p) | Op::Pick(_, Picks(p)) = node.op {
        there &= store.publics[p.0].is_some();
    }
    if there {
        store.points[at] = Data::Words(linear(plan, &store.points, &store.publics, at, e.m));
        if knows {
            store.values[at] = Data::Words(linear(plan, &store.values, &store.publics, at, 1));
        }
    }
    there
}

/// A sender's part of a place before its pads: bytes for bits and for K, and residues otherwise.
pub enum Part {
    /// Bytes, which add by XOR.
    Bytes(Vec<u8>),
    /// Residues, or coefficients of elements of F.
    Values(Vec<u32>),
    /// Values modulo 2^n, or coefficients of elements of the check ring, with n.
    Wide(Vec<u64>, usize),
    /// Residues modulo P, or coefficients of elements of their check ring.
    Primes(Vec<u64>),
    /// Residues modulo p, or coefficients of elements over them.
    Short(Vec<u32>),
    /// Residues modulo the large prime, or coefficients of elements over them.
    Large(Vec<u64>),
}

impl Part {
    /// Bytes of its pad, if no string is refused.
    pub fn pad_bytes(&self) -> usize {
        match self {
            Part::Bytes(x) => x.len(),
            Part::Values(x) => 3 * x.len(),
            Part::Wide(x, n) => wire::bytes(x.len(), *n),
            Part::Primes(x) => 8 * x.len(),
            Part::Short(x) => 2 * x.len(),
            Part::Large(x) => 8 * x.len(),
        }
    }

    /// Adds a part of the same kind and length. It takes Bytes, Values and Short (and Wide in firm programs), and panics
    /// on other kinds.
    pub fn join(&mut self, other: &Part) {
        match (self, other) {
            (Part::Bytes(x), Part::Bytes(y)) => {
                for i in 0..x.len() {
                    x[i] ^= y[i];
                }
            }
            (Part::Values(x), Part::Values(y)) => {
                for i in 0..x.len() {
                    x[i] = ring::add(x[i], y[i]);
                }
            }
            (Part::Short(x), Part::Short(y)) => {
                for i in 0..x.len() {
                    x[i] = fp::add(x[i], y[i]);
                }
            }
            #[cfg(feature = "firm")]
            (Part::Wide(x, _), Part::Wide(y, _)) => join_wide(x, y),
            _ => panic!("parts of two kinds"),
        }
    }
}

#[cfg(feature = "firm")]
fn join_wide(x: &mut [u64], y: &[u64]) {
    for i in 0..x.len() {
        x[i] = x[i].wrapping_add(y[i]);
    }
}

impl Drop for Part {
    fn drop(&mut self) {
        match self {
            Part::Bytes(x) => x.zeroize(),
            Part::Values(x) | Part::Short(x) => x.zeroize(),
            Part::Wide(x, _) | Part::Primes(x) | Part::Large(x) => x.zeroize(),
        }
    }
}

/// Words that a term of bits takes at a time.
const RUN: usize = 32;

/// Adds pr(L x) for the planes of x, where bit k of h is pr(L z^k).
fn add_plain(out: &mut [u64], x: &[u64], h: u32, m: usize) {
    let w = out.len();
    for c in 0..m {
        if (h >> c) & 1 == 1 {
            xor_into(out, &x[c * w..(c + 1) * w]);
        }
    }
}

/// Adds pr(L x y): plane a of x meets the sum of the planes b of y with pr(L z^(a + b)) = 1.
fn add_product(out: &mut [u64], x: &[u64], y: &[u64], h: u32, m: usize) {
    let w = out.len();
    let mut from = 0;
    while from < w {
        let len = if w - from < RUN { w - from } else { RUN };
        for a in 0..m {
            let mut sum = [0u64; RUN];
            for b in 0..m {
                if (h >> (a + b)) & 1 == 1 {
                    xor_into(&mut sum, &y[b * w + from..b * w + from + len]);
                }
            }
            let (plane, into) = (&x[a * w + from..a * w + from + len], &mut out[from..from + len]);
            for i in 0..len {
                into[i] ^= plane[i] & sum[i];
            }
        }
        from += len;
    }
}

fn bits(store: &Store, step: &Step, form: &Form, m: usize, h: u32) -> Vec<u8> {
    let mut out = vec![0u64; step.count.div_ceil(64)];
    if let Some(d) = &step.dot {
        dot::bits(store, d, m, &[h], &mut out);
    }
    for t in 0..form.products.len() {
        let (a, b) = form.products[t];
        add_product(&mut out, store.point(a).words(), store.point(b).words(), h, m);
    }
    if let Some(a) = form.linear {
        add_plain(&mut out, store.point(a).words(), h, m);
    }
    if let Some(mask) = step.mask {
        add_plain(&mut out, store.point(mask).words(), h, m);
    }
    let mut bytes = Vec::with_capacity(8 * out.len());
    wire::put_bits(&mut bytes, &out, step.count);
    out.zeroize();
    bytes
}

/// The points of a form modulo q or p, or over K, F or P26.
pub fn evaluate(store: &Store, ring: Ring, count: usize, form: &Form) -> Data {
    if ring == Ring::Short {
        let mut out = vec![0; count];
        if let Some(a) = form.linear {
            out.copy_from_slice(store.point(a).residues());
        }
        for t in 0..form.products.len() {
            let (a, b) =
                (store.point(form.products[t].0).residues(), store.point(form.products[t].1).residues());
            for i in 0..count {
                out[i] = fp::reduce(a[i].wrapping_mul(b[i]).wrapping_add(out[i]));
            }
        }
        return Data::Residues(out);
    }
    if ring == Ring::P26 {
        let mut out = vec![P::ZERO; count];
        if let Some(a) = form.linear {
            out.copy_from_slice(store.point(a).p());
        }
        for t in 0..form.products.len() {
            let (a, b) = (store.point(form.products[t].0).p(), store.point(form.products[t].1).p());
            for i in 0..count {
                out[i] = out[i].plus(&a[i].times(&b[i]));
            }
        }
        return Data::P(out);
    }
    if ring == Ring::Residue {
        let mut out = vec![0; count];
        if let Some(a) = form.linear {
            out.copy_from_slice(store.point(a).residues());
        }
        for t in 0..form.products.len() {
            let (a, b) =
                (store.point(form.products[t].0).residues(), store.point(form.products[t].1).residues());
            for i in 0..count {
                out[i] = ring::add(out[i], ring::mul(a[i], b[i]));
            }
        }
        return Data::Residues(out);
    }
    if ring == Ring::K {
        let mut out = vec![K::ZERO; count];
        if let Some(a) = form.linear {
            out.copy_from_slice(store.point(a).k());
        }
        for t in 0..form.products.len() {
            let (a, b) = (store.point(form.products[t].0).k(), store.point(form.products[t].1).k());
            for i in 0..count {
                out[i] = out[i].plus(&a[i].times(&b[i]));
            }
        }
        return Data::K(out);
    }
    let mut out = vec![F::ZERO; count];
    if let Some(a) = form.linear {
        out.copy_from_slice(store.point(a).f());
    }
    for t in 0..form.products.len() {
        let (a, b) = (store.point(form.products[t].0).f(), store.point(form.products[t].1).f());
        for i in 0..count {
            out[i] = out[i].plus(&a[i].times(&b[i]));
        }
    }
    Data::F(out)
}

/// The points of the form of a place modulo q or p, or over K, F or P26.
pub fn points_of(store: &Store, step: &Step) -> Data {
    let Some(form) = &step.form else { return Data::None };
    let mut out = evaluate(store, step.ring, step.count, form);
    if let (Some(d), Data::Residues(x)) = (&step.dot, &mut out) {
        let mut sums = dot::shorts(store, d, step.inner.as_ref());
        add_short(x, &sums);
        sums.zeroize();
    }
    out
}

/// (x - mask) times a weight modulo p, for residues modulo p or elements over them.
fn weigh_short(x: &Data, mask: &Data, weight: u32) -> Part {
    let mut out = Vec::with_capacity(x.residues().len() + fp::DEGREE * x.p().len());
    out.extend_from_slice(x.residues());
    for i in 0..x.p().len() {
        out.extend_from_slice(&x.p()[i].0);
    }
    for i in 0..mask.residues().len() {
        out[i] = fp::sub(out[i], mask.residues()[i]);
    }
    for i in 0..fp::DEGREE * mask.p().len() {
        out[i] = fp::sub(out[i], mask.p()[i / fp::DEGREE].0[i % fp::DEGREE]);
    }
    for i in 0..out.len() {
        out[i] = fp::mul(out[i], weight);
    }
    Part::Short(out)
}

/// (x - mask) times the weight, modulo q or p or over K, F or P26. An absent mask counts as zero.
pub fn weighed(ring: Ring, x: &Data, mask: &Data, w: &Weight) -> Part {
    if ring == Ring::Short || ring == Ring::P26 {
        weigh_short(x, mask, w.short)
    } else {
        weigh(x, mask, &w.k, w.residue)
    }
}

/// (x - mask) times a weight in E or modulo q, for vectors of residues, K or F. An absent mask counts as zero.
fn weigh(x: &Data, mask: &Data, small: &K, residue: u32) -> Part {
    match x {
        Data::K(x) => {
            let (mut out, mask) = (Vec::with_capacity(32 * x.len()), mask.k());
            for i in 0..x.len() {
                let value = if mask.is_empty() { x[i] } else { x[i].plus(&mask[i]) };
                value.times(small).encode(&mut out);
            }
            Part::Bytes(out)
        }
        Data::F(x) => {
            let (mut out, mask) = (Vec::with_capacity(DEGREE * x.len()), mask.f());
            for i in 0..x.len() {
                let value = if mask.is_empty() { x[i] } else { x[i].minus(&mask[i]) };
                out.extend_from_slice(&value.scale(residue).0);
            }
            Part::Values(out)
        }
        _ => {
            let (mut out, mask) = (x.residues().to_vec(), mask.residues());
            for i in 0..mask.len() {
                out[i] = ring::sub(out[i], mask[i]);
            }
            for i in 0..out.len() {
                out[i] = ring::mul(out[i], residue);
            }
            Part::Values(out)
        }
    }
}

/// A sender's weight over a panel, in each ring but those over large::P.
#[derive(Clone, Copy)]
pub struct Weight {
    /// The panel.
    pub panel: Set,
    /// The slot.
    pub slot: usize,
    m: usize,
    /// Bit k is pr(L z^k).
    row: u32,
    /// L in K.
    pub k: K,
    /// L modulo q.
    pub residue: u32,
    /// L in the Galois ring.
    pub ring: gr::Element,
    /// L modulo P.
    pub prime: u64,
    /// L modulo p.
    pub short: u32,
    /// Zeros in the place of padding, which a copy could fill with bytes of the stack.
    _fill: [u64; 3],
}

impl Weight {
    /// For party me, in interpolation at a slot. The weight prime is always that at slot 0.
    pub fn new(terms: &Terms, panel: Set, me: usize, slot: usize) -> Weight {
        let e = terms.small();
        let (weight, mut row) = (e.lagrange_at(panel, me, terms.slot(slot)), 0);
        let mut power = weight;
        for k in 0..2 * e.m - 1 {
            row |= (power as u32 & 1) << k;
            power = e.double(power);
        }
        let (residue, short) = (fq::lagrange_at(panel, me, slot), fp::lagrange_at(panel, me, slot));
        let (ring, prime) = (gr::lagrange(e, panel, me, terms.slot(slot)), prime::lagrange(panel, me));
        let k = K::embed(e, weight);
        Weight { panel, slot, m: e.m, row, k, residue, ring, prime, short, _fill: [0; 3] }
    }
}

/// Writes the points of a star modulo 2^n, and keeps them in the store for the check.
fn put_star(e: Small, store: &mut Store, star: Option<(Wire, Wire)>, n: usize, out: &mut [u64]) {
    if let Some((x, s)) = star {
        let points = lam::star(e, store.point(x).wide(), store.point(s).wide(), n);
        out.copy_from_slice(&points);
        store.stars.push(((x, s), Data::Wide(points)));
    }
}

fn add_ring_products(e: Small, store: &Store, form: &Form, n: usize, out: &mut [u64]) {
    for t in 0..form.products.len() {
        let (x, y) = (store.point(form.products[t].0).wide(), store.point(form.products[t].1).wide());
        lam::add_product(e, out, x, y, n);
    }
}

fn add_ring_wire(store: &Store, wire: Option<Wire>, out: &mut [u64]) {
    if let Some(a) = wire {
        let x = store.point(a).wide();
        for i in 0..out.len() {
            out[i] = out[i].wrapping_add(x[i]);
        }
    }
}

fn sub_ring_wire(store: &Store, wire: Option<Wire>, out: &mut [u64]) {
    if let Some(a) = wire {
        let x = store.point(a).wide();
        for i in 0..out.len() {
            out[i] = out[i].wrapping_sub(x[i]);
        }
    }
}

/// Writes the points of a form modulo 2^n over zeros.
fn put_ring_form(e: Small, store: &mut Store, form: &Option<Form>, n: usize, out: &mut [u64]) {
    if let Some(form) = form {
        put_star(e, store, form.star, n, out);
        add_ring_products(e, store, form, n, out);
        add_ring_wire(store, form.linear, out);
    }
}

/// The points of the form of a place modulo 2^n, less its mask. The points of a star stay in the store for the check.
pub fn ring_form(e: Small, store: &mut Store, step: &Step, n: usize) -> Vec<u64> {
    let mut out = vec![0u64; e.m * step.count];
    put_ring_form(e, store, &step.form, n, &mut out);
    sub_ring_wire(store, step.mask, &mut out);
    crate::lifts::cut(&mut out, n);
    out
}

/// (x - mask) times a weight, for elements of the check ring. An absent mask counts as zero.
pub fn weigh_l(x: &[Lam], mask: &[Lam], weight: &Lam, n: usize) -> Part {
    let mut out = Vec::with_capacity(256 * x.len());
    for i in 0..x.len() {
        let value = if mask.is_empty() { x[i] } else { x[i].minus(&mask[i], n) };
        out.extend_from_slice(&value.times(weight, n).0);
    }
    Part::Wide(out, n)
}

/// The term of a place modulo P from its form, or of the check ring over P from the points that were handed in.
fn primes(store: &Store, step: &Step, handed: &Data, mask: &Data, weight: u64) -> Vec<u64> {
    let Some(form) = &step.form else {
        let (x, mask, mut out) = (handed.six(), mask.six(), Vec::with_capacity(6 * step.count));
        for i in 0..x.len() {
            let value = if mask.is_empty() { x[i] } else { x[i].minus(&mask[i]) };
            out.extend_from_slice(&value.scale(weight).0);
        }
        return out;
    };
    let mut out = match form.star {
        Some((x, s)) => prime::star(store.point(x).wide(), store.point(s).wide(), step.count),
        None => vec![0; step.count],
    };
    for t in 0..form.products.len() {
        let (a, b) = (store.point(form.products[t].0).wide(), store.point(form.products[t].1).wide());
        for i in 0..step.count {
            out[i] = prime::add(out[i], prime::mul(a[i], b[i]));
        }
    }
    if let Some(a) = form.linear {
        for i in 0..step.count {
            out[i] = prime::add(out[i], store.point(a).wide()[i]);
        }
    }
    for i in 0..mask.wide().len() {
        out[i] = prime::sub(out[i], mask.wide()[i]);
    }
    for i in 0..step.count {
        out[i] = prime::mul(out[i], weight);
    }
    out
}

/// The term of a kept, open or loose place, from its form or from the points that were handed in.
pub fn term(store: &Store, step: &Step, handed: &Data, w: &Weight) -> Part {
    let mask = match step.mask {
        Some(mask) => store.point(mask),
        None => &Data::None,
    };
    match &step.form {
        _ if step.ring == Ring::P || step.ring == Ring::Six => {
            Part::Primes(primes(store, step, handed, mask, w.prime))
        }
        Some(form) if step.ring == Ring::Bit => Part::Bytes(bits(store, step, form, w.m, w.row)),
        Some(_) => weighed(step.ring, &points_of(store, step), mask, w),
        None => weighed(step.ring, handed, mask, w),
    }
}

/// The term of a further linear part of a place, with the weight at the slot of this part.
pub fn further(store: &Store, step: &Step, part: Wire, w: &Weight) -> Part {
    if step.ring != Ring::Bit {
        return weighed(step.ring, store.point(part), &Data::None, w);
    }
    let (mut sum, mut out) = (vec![0u64; step.count.div_ceil(64)], Vec::with_capacity(step.count / 8 + 8));
    add_plain(&mut sum, store.point(part).words(), w.row, w.m);
    wire::put_bits(&mut out, &sum, step.count);
    sum.zeroize();
    Part::Bytes(out)
}

/// The list of an input: the values less the mask.
pub fn list(values: &Data, mask: &Data, count: usize) -> Part {
    if let Data::Words(x) = values {
        let (mut words, mut out) = (x.clone(), Vec::with_capacity(8 * x.len()));
        xor_into(&mut words, mask.words());
        wire::put_bits(&mut out, &words, count);
        words.zeroize();
        return Part::Bytes(out);
    }
    weigh(values, mask, &K::ONE, 1)
}

fn add_q(x: &mut [u32], y: &[u32]) {
    for i in 0..x.len() {
        x[i] = ring::add(x[i], y[i]);
    }
}

fn add_short(x: &mut [u32], y: &[u32]) {
    for i in 0..x.len() {
        x[i] = fp::add(x[i], y[i]);
    }
}

fn add_primes(x: &mut [u64], y: &[u64]) {
    for i in 0..x.len() {
        x[i] = prime::add(x[i], y[i]);
    }
}

fn add_numbers(x: &mut [u64], y: &[u64], n: usize) {
    for i in 0..y.len() {
        x[i] = x[i].wrapping_add(y[i]) & gr::mask(n);
    }
}

fn add_k(x: &mut [K], y: &[K]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i]);
    }
}

fn add_f(x: &mut [F], y: &[F]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i]);
    }
}

fn add_p(x: &mut [P], y: &[P]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i]);
    }
}

fn add_six(x: &mut [Six], y: &[Six]) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i]);
    }
}

fn add_l(x: &mut [Lam], y: &[Lam], n: usize) {
    for i in 0..x.len() {
        x[i] = x[i].plus(&y[i], n);
    }
}

/// Adds a public reply to the points of a mask.
pub fn shift(points: &mut Data, reply: &Data, ring: Ring) {
    let n = if let Ring::Z(n) | Ring::L(n) = ring { n } else { 0 };
    match points {
        Data::None => {}
        Data::Words(x) => xor_into(x, reply.words()),
        Data::Residues(x) => {
            if ring == Ring::Short {
                add_short(x, reply.residues())
            } else {
                add_q(x, reply.residues())
            }
        }
        Data::Wide(x) => {
            if ring == Ring::P {
                add_primes(x, reply.wide())
            } else if ring == Ring::Large {
                large::add_residues(x, reply.wide())
            } else {
                add_numbers(x, reply.wide(), n)
            }
        }
        Data::K(x) => add_k(x, reply.k()),
        Data::F(x) => add_f(x, reply.f()),
        Data::P(x) => add_p(x, reply.p()),
        Data::Six(x) => add_six(x, reply.six()),
        Data::L(x) => add_l(x, reply.l(), n),
        Data::Large(x) => large::add_elements(x, reply.large()),
    }
}

/// The sum of blinds times tested wires over K.
pub fn blinded_k(blinds: &[K], tested: &[K]) -> K {
    let mut sum = Wide::default();
    for i in 0..tested.len() {
        sum.add_product(&blinds[i], &tested[i]);
    }
    sum.reduce()
}

/// The sum of blinds times tested wires over F.
pub fn blinded_f(blinds: &[F], tested: &[F]) -> F {
    let mut sum = F::ZERO;
    for i in 0..tested.len() {
        sum = sum.plus(&blinds[i].times(&tested[i]));
    }
    sum
}

#[cfg(test)]
mod tests;
