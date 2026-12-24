//! Nonces on shared coins, on half integers and through adders.
use super::Batch;
use super::Builder;
use super::Lift;
use super::Nonces;
use super::Sum;
use super::add;
use super::add_after;
use super::add_number;
use super::joined;
use crate::Abort;
use crate::levers::ADDERS;
use crate::levers::HALF;
use crate::levers::SHARED;
use crate::profile::BOTH;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::tables;
use crate::tables::Gates;
use crate::tables::levers::COINS;
use crate::tables::levers::GROUP;
use crate::tables::levers::Lanes;
use seed_engine::gr;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroizing;

impl Lanes for Builder {
    type Shown = Public;

    fn join(&mut self, parts: &[(Wire, usize, usize)]) -> Wire {
        self.program.concat(parts)
    }

    fn open(&mut self, x: Wire) -> Public {
        self.program.open(Form::linear(x), self.all, 0)
    }

    fn times(&mut self, x: Wire, by: Public) -> Wire {
        self.program.and(x, by)
    }
}

/// What adders read and open for a part, or nothing.
#[derive(Default)]
pub struct Added {
    /// The sources of the places and of the coins, and the sign that adders read.
    #[cfg(feature = "lab")]
    pub fair: [Vec<Wire>; 3],
    /// The bits of the pieces, column by column and then by set.
    pub pieces: Vec<Wire>,
    /// The opened bits.
    pub shown: Vec<Public>,
}

/// The bits w of a magnitude of part a.
fn width(a: usize) -> usize {
    4 + a
}

/// The bits of the ring into which part a is lifted.
fn ring(p: &Profile, a: usize) -> usize {
    p.ring(a) - p.pulls(HALF) as usize
}

impl Builder {
    /// The sources of the magnitudes of part a: those of the places, and those of the coins.
    fn fair(&mut self, p: &Profile, short: bool, a: usize, lanes: usize) -> [Vec<Wire>; 2] {
        if !p.pulls(SHARED) {
            return [self.bits(width(a) + tables::constants(p.row).cells[a].bits, lanes), Vec::new()];
        }
        let k = tables::levers::tables(p.row, p.pulls(HALF));
        if short {
            return [self.bits(width(a) + k[a].cells.bits, lanes), Vec::new()];
        }
        let own = self.bits(k[a].own_bits(), lanes);
        [own, self.bits(k[a].coin_bits(), COINS * lanes / GROUP)]
    }

    /// The forms of their bits.
    fn forms(&mut self, p: &Profile, short: bool, a: usize, fair: &[Vec<Wire>; 2]) -> Vec<Sum<Wire>> {
        if !p.pulls(SHARED) {
            return self.magnitude(p, short, a, &fair[0]);
        }
        let (k, w) = (tables::levers::tables(p.row, p.pulls(HALF)), width(a));
        if short {
            return tables::alias(self, &k[a].cells, &tables::digits(w), &fair[0][..w], &fair[0][w..]);
        }
        let groups = self.program.count(fair[0][0]) / GROUP;
        tables::levers::shared(self, &k[a], (&fair[0], &fair[1]), groups)
    }

    /// The lifts of part a by squares, and the round of their last reply.
    fn squared(
        &mut self,
        p: &Profile,
        (short, a): (bool, usize),
        lanes: usize,
        without: u64,
        _out: &mut Added,
    ) -> (Vec<Lift>, usize) {
        let (fair, w) = (self.fair(p, short, a, lanes), width(a));
        let less = !rule::holds(without, rule::SIGN) as usize;
        #[cfg(feature = "lab")]
        _out.fair[..2].clone_from_slice(&fair);
        let mut lifts = self.lifts(ring(p, a), w, lanes);
        lifts.push(self.lift(ring(p, a) - w * p.pulls(HALF) as usize - less, lanes));
        let sums = self.forms(p, short, a, &fair);
        let sign = self.program.low(lifts[w].drawn);
        let ready = self.under(sums, Some(sign), &mut lifts, 0);
        (lifts, ready)
    }

    /// The bits of the pieces, column by column.
    fn pieces(&mut self, p: &Profile, columns: usize, lanes: usize, without: u64) -> Vec<Wire> {
        let mut out = Vec::with_capacity(columns * p.n);
        for k in 0..columns * p.n {
            out.push(self.program.source(Family::One(1 << (k % p.n)), Ring::Bit, lanes));
        }
        for k in 0..if rule::holds(without, rule::PIECES) { 0 } else { p.n } {
            let top = out[(columns - 1) * p.n + k];
            out[(columns - 1) * p.n + k] = self.sum(&[top, top], false);
        }
        out
    }

    /// The bits of x^+.
    fn signed(&mut self, bits: &[Wire], sign: Wire) -> Vec<Wire> {
        let mut out = Vec::with_capacity(bits.len() + 1);
        for i in 0..bits.len() {
            out.push(self.sum(&[bits[i], sign], false));
        }
        out.push(self.sum(&[sign], true));
        out
    }

    /// The lifts of the sum and the carries above the columns of part a, and the round of their last reply.
    fn added(
        &mut self,
        p: &Profile,
        a: usize,
        lanes: usize,
        without: u64,
        out: &mut Added,
    ) -> (Vec<Lift>, usize) {
        let (fair, sign, above) =
            (self.fair(p, false, a, lanes), self.bits(1, lanes), ring(p, a) - width(a) - 1);
        #[cfg(feature = "lab")]
        out.fair.clone_from_slice(&[fair[0].clone(), fair[1].clone(), sign.clone()]);
        out.pieces = self.pieces(p, width(a) + 1, lanes, without);
        let sums = self.forms(p, false, a, &fair);
        let bits = tables::levers::kept(self, sums);
        let (x, first) = (self.signed(&bits, sign[0]), if p.pulls(HALF) { Vec::new() } else { sign });
        let (shown, top) = tables::levers::adders(self, &x, &out.pieces, first);
        let mut lifts = vec![self.lift(above, lanes)];
        for _ in 1..top.len() {
            lifts.push(self.lift(above - 1, lanes));
        }
        out.shown = shown;
        let ready = self.under(top, None, &mut lifts, 0);
        (lifts, ready)
    }

    /// Part a by the program that the request names.
    fn either(
        &mut self,
        p: &Profile,
        (short, a): (bool, usize),
        lanes: usize,
        without: u64,
        out: &mut Added,
    ) -> (Vec<Lift>, usize) {
        if p.pulls(ADDERS) && !short {
            self.added(p, a, lanes, without, out)
        } else {
            self.squared(p, (short, a), lanes, without, out)
        }
    }

    /// The nonces of one slot.
    pub(super) fn levered(&mut self, p: &Profile, short: bool, count: usize, without: u64) -> Nonces {
        let mut added = [Added::default(), Added::default()];
        let (first, early) = self.either(p, (short, 0), PLACES[0] * count, without, &mut added[0]);
        let (second, late) = self.either(p, (short, 1), PLACES[1] * count, without, &mut added[1]);
        let ring = Ring::Z(p.ring(0));
        let x = self.program.given(ring, BOTH * count, early.max(late), 0);
        let key = self.program.given(ring, BOTH, 0, 0);
        let minus = self.program.given(ring, 256 * count, 0, 0);
        let form = Form { products: Vec::new(), linear: Some(minus), star: Some((x, key)) };
        Nonces { lifts: [first, second], x, key, minus, shown: self.program.open(form, self.all, 0), added }
    }
}

/// Adds weight times the bits of a word to 64 lanes.
#[inline(always)]
fn add_word(to: &mut [u64], word: u64, weight: u64) {
    for i in 0..64 {
        to[i] = to[i].wrapping_add(((word >> i) & 1).wrapping_mul(weight));
    }
}

/// The same for all words. Lanes come in multiples of 64.
fn add_bits(to: &mut [u64], bits: &[u64], weight: u64) {
    assert!(to.len().is_multiple_of(64));
    for k in 0..to.len() / 64 {
        add_word(&mut to[64 * k..64 * k + 64], bits[k], weight);
    }
}

/// Adds a constant.
fn add_fixed(to: &mut [u64], value: u64) {
    for i in 0..to.len() {
        to[i] = to[i].wrapping_add(value);
    }
}

/// Adds the bits times a weight of the ring, plane by plane.
fn add_planes(to: &mut [u64], bits: &[u64], m: usize, weight: &gr::Element, factor: u64) {
    let count = to.len() / m;
    for c in 0..m {
        add_bits(&mut to[count * c..count * (c + 1)], bits, weight[c].wrapping_mul(factor));
    }
}

/// Subtracts factor times the ring forms of all pieces that holder me knows.
fn sub_pieces(run: &Run, p: &Profile, (me, slot): (usize, usize), x: &Added, factor: u64, to: &mut [u64]) {
    for k in 0..x.pieces.len() {
        if k % p.n != me {
            let weight = gr::phi(p.small(), 1 << (k % p.n), me as u8 + 1, p.slot(slot));
            let factor = (factor << (k / p.n)).wrapping_neg();
            add_planes(to, run.known_bits(x.pieces[k]), p.small().m, &weight, factor);
        }
    }
}

/// Adds factor times the opened number and the lifted bits above it.
fn add_sum(run: &Run, x: &Added, top: &[Lift], m: usize, factor: u64, to: &mut [u64]) -> Result<(), Abort> {
    let (count, above, mut result) = (to.len() / m, factor << x.shown.len(), Ok(()));
    for i in 0..x.shown.len() {
        add_bits(&mut to[..count], run.public_bits(x.shown[i]), factor << i);
    }
    for i in 0..top.len() {
        result = add_after(result, run, &top[i], if i == 0 { above } else { 2 * above }, to);
    }
    result
}

/// The points of part a of the nonces of a slot: x, or x' on half integers.
fn form(
    run: &Run,
    p: &Profile,
    at: (usize, usize),
    (n, a): (&Nonces, usize),
    to: &mut [u64],
) -> Result<(), Abort> {
    let (half, w, m) = (p.pulls(HALF) as u64, width(a), p.small().m);
    let (count, factor) = (to.len() / m, 1 + half);
    if n.added[a].shown.is_empty() {
        add_number(run, &n.lifts[a][..w], factor, to)?;
        add(run, &n.lifts[a][w], (1 - half).wrapping_sub(factor << w), to)?;
        add_fixed(&mut to[..count], half);
    } else {
        add_sum(run, &n.added[a], &n.lifts[a], m, factor, to)?;
        sub_pieces(run, p, at, &n.added[a], factor, to);
        add_fixed(&mut to[..count], half.wrapping_sub(factor << w));
    }
    Ok(())
}

/// From lanes by place in the group to lanes by group, in each of m planes.
fn by_group(x: &[u64], m: usize) -> Vec<u64> {
    let (count, mut out) = (x.len() / m, vec![0; x.len()]);
    for k in 0..x.len() {
        let (plane, lane) = (k / count, k % count);
        out[k] = x[count * plane + count / GROUP * (lane % GROUP) + lane / GROUP];
    }
    out
}

impl Batch {
    /// Forms and gives the nonces of slot s.
    fn form_levered(&mut self, p: &Profile, me: usize, s: usize) -> Result<(), Abort> {
        let (m, n) = (p.small().m, &self.layout.nonces[s]);
        let runs = m * (self.run.plan().count(n.minus) / 256);
        let mut first = Zeroizing::new(vec![0; runs * PLACES[0]]);
        let mut second = Zeroizing::new(vec![0; runs * PLACES[1]]);
        form(&self.run, p, (me, s), (n, 0), &mut first)?;
        form(&self.run, p, (me, s), (n, 1), &mut second)?;
        if p.pulls(SHARED) && !self.order.short && rule::holds(self.without, rule::GROUPS) {
            (first, second) = (Zeroizing::new(by_group(&first, m)), Zeroizing::new(by_group(&second, m)));
        }
        self.run.give_wide(n.x, joined(&first, &second, runs));
        self.x.push([core::mem::take(&mut first), core::mem::take(&mut second)]);
        Ok(())
    }

    /// The same for each slot whose nonces are due, up to a refusal.
    pub(super) fn levered(&mut self, p: &Profile, me: usize) -> Result<(), Abort> {
        let mut result = Ok(());
        for s in 0..self.layout.nonces.len() {
            if result.is_ok() && self.run.done() == self.run.plan().ready(self.layout.nonces[s].x) {
                result = self.form_levered(p, me, s);
            }
        }
        result
    }
}
