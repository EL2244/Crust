//! The engine that makes the coins of a pool on dealt bits (section 3.2 of proofs/pingo-wider-check.md).
//!
//! Values. For n attempts in B blocks each signer owns 13 n + 13 B + 160 bits. The drawn bits are the fair bits, wire by
//! wire in the order of the base's stream coin-draw, and then one mask for each kept place in the order of sending, n
//! bits each. The drawn elements of L take 51 whole values each, lowest coefficient first: the masks of the levels in
//! order, five for x_0, five for y_0 (each five read by the other index, as in a last list), and the blind of the test of
//! form. Module supply has the dealing, and module check the weights and the batch.
//!
//! Names. g_0 = pid, and g_r is the first 64 bytes of H(dealt-chain; r, g_(r-1), sums of round r, list of round r), after
//! which the coins of round r follow. The sums are empty in round 1. The list holds the T notes in round 2 and the T
//! points in round 4, and is empty else. The MAC from j for v is 32 bytes of H(label; k_jv, i, name, j, v, words), with
//! i in one byte: Join has the label dealt-join, i = 0, pid and no words, an echo dealt-echo and a list dealt-list. MACs
//! go toward the other places in order, and the reply to v ends in their exclusive or. Terms take the exclusive or of the
//! first bytes of Stream(dealt-pad; k_jl, {j, l}, r | g_(r-1)) for each other signer l, and the bits that hold no value
//! are cleared. A list in a reply holds the entries of the other places, and the signer puts its own in.
//!
//! | round | message | reply |
//! | 1 | dealing, MACs of Join | slices, sum of MACs |
//! | 2 | terms, note (32) | sums, notes |
//! | 3 | terms, echo 1 on g_2 and the slice of the sender's bits | sums, sum of MACs |
//! | 4 | terms, point (32), list 1 on g_3 and the point | sums, points, sum of MACs |
//! | 5 to 26 | terms | sums |
//! | 26 + i | 2 b_i - 2 elements of L | sums |
//! | next | echo 2 on g, the digest of the last level | sum of MACs |
//! | last | 11 elements of L, list 2 on g and these | lists, sum of MACs |
//!
//! A note is 32 bytes of H(dealt-note; the 32 bytes that the caller draws). The term of a place and attempt is bit 0 of L_j (form + mask),
//! place by place and attempt by attempt. The coins of round 2 weigh the bits of each owner, the drawn bits and all whole
//! values but the last 51, as lists in this order, and the point of round 4 is this sum plus the blind. The coins of
//! round 26 weigh the rows, and the first 32 bytes of those of a level are its coin.
mod check;
mod circuit;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
mod supply;
mod wire;

use crate::Abort;
use crate::Layout;
use crate::STACK;
use crate::dealt::gf;
use crate::dealt::gf::Big;
use crate::dealt::gf::DEGREE;
use crate::dealt::gf::SMALL;
use crate::dealt::gf::Sum;
use crate::dealt::groups::Groups;
use check::Batch;
use check::Claim;
use check::Line;
use check::Weights;
use circuit::Circuit;
use circuit::Output;
use circuit::ROUNDS;
use core::hint::black_box;
use mldsa::keccak::Stream;
use pingo::engine::Coins;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::hash::number;
use pingo::memory::Wiped;
use pingo::params::Derived;
use pingo::params::Row;
use pingo::params::SCORE_BITS;
use pingo::stream;
use pingo::wire::Reader;
use supply::Points;
use supply::Shape;
use wire::Wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

const JOIN: &str = "pingo/dealt-join";
const ECHO: &str = "pingo/dealt-echo";
const LIST: &str = "pingo/dealt-list";
/// Elements of a last list.
const LAST: usize = 11;

/// The parts of a key that the engine reads.
#[derive(Clone, Copy)]
pub struct Parts<'a> {
    /// The row and its numbers.
    pub d: &'a Derived,
    /// The keys of this signer's groups.
    pub keys: &'a Groups,
}

/// The bits that each signer owns in a pool.
pub fn owned(layout: Layout) -> usize {
    SCORE_BITS * (layout.count() + layout.blocks) + super::link::TESTS
}

/// The blocks of each level of the check.
pub fn levels(row: &Row, layout: Layout) -> Vec<usize> {
    check::plan(circuit::products(row) * layout.count() + 3)
}

/// The places and the products of an attempt.
#[cfg(feature = "lab")]
pub fn counts(row: &Row) -> (usize, usize) {
    (circuit::places(row), circuit::products(row))
}

/// The masks of all levels.
fn kept(plan: &[usize]) -> usize {
    let mut out = 0;
    for i in 0..plan.len() {
        out += 2 * plan[i] - 2;
    }
    out
}

fn shape(row: &Row, a: usize, layout: Layout) -> Shape {
    let plain = (circuit::fair(row) + circuit::places(row) - SCORE_BITS) * layout.count();
    Shape::new(row.t, row.f, a, [owned(layout), plain, DEGREE * (kept(&levels(row, layout)) + LAST)])
}

/// The bits of the terms of round r, the bytes of an entry of its list, and whether it has MACs.
fn fields(row: &Row, layout: Layout, r: usize) -> (usize, usize, bool) {
    let plan = levels(row, layout);
    if r == 1 {
        (0, 0, true)
    } else if r <= ROUNDS + 1 {
        let bits = circuit::outputs(row, r - 1) * layout.count();
        (bits, if r == 2 || r == 4 { 32 } else { 0 }, r == 3 || r == 4)
    } else if r <= ROUNDS + 1 + plan.len() {
        (256 * (2 * plan[r - ROUNDS - 2] - 2), 0, false)
    } else {
        (0, if r == ROUNDS + 2 + plan.len() { 0 } else { 32 * LAST }, true)
    }
}

/// The digest of round r, and the stream of its coins.
pub fn chain(r: usize, before: &Digest, sums: &[u8], list: &[u8]) -> (Digest, Stream) {
    let (mut coins, mut g) = (hash::xof("pingo/dealt-chain", &[&number(r), before, sums, list]), [0u8; 64]);
    coins.squeeze(&mut g);
    (g, coins)
}

/// The masked coins from their bits.
fn masked(shown: &[Vec<u64>], count: usize) -> Vec<u16> {
    let mut out = vec![0u16; count];
    for l in 0..SCORE_BITS {
        for k in 0..count {
            out[k] |= ((shown[l][k / 64] >> (k % 64)) as u16 & 1) << l;
        }
    }
    out
}

/// The elements of L in a string of whole elements, unless one has its last bit set.
fn elements(bytes: &[u8]) -> Result<Vec<Big>, Abort> {
    let (mut out, mut fine) = (Vec::with_capacity(bytes.len() / 32), true);
    for m in 0..bytes.len() / 32 {
        let mut b = [0u8; 32];
        b.copy_from_slice(&bytes[32 * m..32 * m + 32]);
        fine &= Big::decode(&b).is_some();
        out.push(Big::of_stream(&b));
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

/// The values at x of the polynomials through the lists of the first f + 1 places, each of width elements.
fn through(f: usize, lists: &[Big], width: usize, x: u8) -> Vec<Big> {
    let (mut xs, mut out) = (Vec::with_capacity(f + 1), vec![Big::ZERO; width]);
    for p in 0..f + 1 {
        xs.push(p as u8 + 1);
    }
    let weights = gf::weights(&xs, x);
    for i in 0..(f + 1) * width {
        out[i % width] = out[i % width].plus(&lists[i].scale(weights[i / width]));
    }
    out
}

/// Whether all lists lie on these polynomials.
fn fits(f: usize, lists: &[Big], width: usize) -> bool {
    let mut fine = true;
    for p in f + 1..lists.len() / width {
        fine &= through(f, lists, width, p as u8 + 1)[..] == lists[p * width..(p + 1) * width];
    }
    fine
}

impl Parts<'_> {
    /// The MAC from one place for another, one of them this signer's.
    fn mac(self, label: &str, i: u8, name: &Digest, from: usize, to: usize, words: &[u8]) -> [u8; 32] {
        let (key, set) = (self.keys.pair(from + to - self.keys.me).0, &self.keys.set);
        hash::bytes(label, &[key, &[i], name, &number(set[from]), &number(set[to]), words])
    }

    /// Appends the MACs toward all other places. words holds one string for each place, or one for all.
    fn send(self, label: &str, i: u8, name: &Digest, words: &[Vec<u8>], out: &mut Vec<u8>) {
        for v in 0..self.keys.t() {
            if v != self.keys.me {
                let mac = self.mac(label, i, name, self.keys.me, v, &words[v % words.len()]);
                out.extend_from_slice(&ct::open(mac));
            }
        }
    }

    /// Whether sum adds the MACs of all other places, with no early exit. The answer is opened.
    fn hears(self, label: &str, i: u8, name: &Digest, words: &[Vec<u8>], sum: &[u8]) -> bool {
        let (mut gap, mut differs) = ([0u8; 32], 0);
        gap.copy_from_slice(sum);
        for j in 0..self.keys.t() {
            if j != self.keys.me {
                let mac = self.mac(label, i, name, j, self.keys.me, &words[j % words.len()]);
                for b in 0..32 {
                    gap[b] ^= mac[b];
                }
            }
        }
        for b in 0..32 {
            differs |= gap[b];
        }
        gap.zeroize();
        ct::open(black_box(differs) == 0)
    }

    /// Adds the pads of round r.
    fn pad(self, r: usize, g: &Digest, message: &mut [u8]) {
        let (mut pad, mut input) = (Zeroizing::new(vec![0u8; message.len()]), number(r).to_vec());
        input.extend_from_slice(g);
        for l in 0..self.keys.t() {
            if l != self.keys.me {
                let (key, pair) = self.keys.pair(l);
                stream::one("pingo/dealt-pad", key, pair, &input).squeeze(&mut pad);
                for i in 0..pad.len() {
                    message[i] ^= pad[i];
                }
            }
        }
    }
}

/// What a signer keeps when it passes.
pub struct Passed {
    /// The masked coins and the digest of the run.
    pub coins: Coins,
    /// Its own bits, 0 or 1: 13 for each attempt, 13 twins for each block, and 160 twins.
    pub own: Vec<u8>,
    /// For each owner by place, its point in B of each of these bits.
    pub points: Vec<Vec<u8>>,
}

impl Drop for Passed {
    fn drop(&mut self) {
        self.own.zeroize();
        self.points.zeroize();
    }
}

/// What a signer has sent last.
enum Stage {
    /// Its dealing.
    Deal,
    /// A round of the circuit, whose outputs wait for their replies beside their masks.
    Circuit { circuit: Circuit, waiting: Vec<(Output, Wire)>, lines: Vec<Line> },
    /// A level, the second echo or the last list.
    Check(Claim),
    /// Nothing that a reply can answer.
    Spent,
}

/// The box of the stage. The smaller stages leave unset bytes, which a move of the engine would copy, so it is wiped whole.
type Room = Wiped<Stage>;

/// A signer's state between two rounds. Its secrets lie on the heap.
pub struct Engine {
    layout: Layout,
    round: usize,
    g: Digest,
    points: Points,
    own: Zeroizing<Vec<u64>>,
    /// The slices of the own bits by receiver, and those of the others' bits by owner, until the first echo.
    given: Vec<Vec<u8>>,
    taken: Vec<Vec<u8>>,
    /// The point of the test of form, from the reply to round 2 on.
    form: Zeroizing<Vec<u8>>,
    /// The own entry in the list of this round.
    entry: Vec<u8>,
    /// The next drawn bit in the circuit, then the first mask of the level last sent.
    at: usize,
    masked: Vec<u16>,
    stage: Room,
    #[cfg(feature = "lab")]
    without: u32,
}

/// What a step gives.
#[allow(clippy::large_enum_variant)]
pub enum Next {
    /// The next state and message.
    Send(Engine, Vec<u8>),
    /// The signer has passed.
    Pass(Passed),
}

impl Engine {
    /// Starts on the name of a pool, and gives the message of round 1. The caller has tested that the name holds its
    /// fresh bytes, that the layout has an attempt, and that the row has T = T' = 2f + 1 signers and a <= f.
    pub fn start(p: Parts, pid: &Digest, layout: Layout) -> (Engine, Vec<u8>) {
        ct::wiped!(STACK, { Engine::begin(p, pid, layout, [0; 2]) })
    }

    /// The same, with some rules left out, and with bits added to the first owned and the first plain value.
    #[cfg(feature = "lab")]
    pub fn start_without(
        p: Parts,
        pid: &Digest,
        layout: Layout,
        rules: u32,
        lie: [u8; 2],
    ) -> (Engine, Vec<u8>) {
        let (mut e, out) = Engine::begin(p, pid, layout, lie);
        e.without = rules;
        (e, out)
    }

    /// The points of the drawn bits, which a cheater knows.
    #[cfg(feature = "lab")]
    pub fn drawn(&self, count: usize) -> Vec<u8> {
        (0..count).map(|k| self.points.plain.at(k)).collect()
    }

    #[cfg(feature = "lab")]
    fn holds(&self, rule: u32) -> bool {
        self.without & rule == 0
    }

    #[cfg(not(feature = "lab"))]
    fn holds(&self, _rule: u32) -> bool {
        true
    }

    fn begin(p: Parts, pid: &Digest, layout: Layout, lie: [u8; 2]) -> (Engine, Vec<u8>) {
        let shape = shape(&p.d.row, p.keys.a, layout);
        let mut out = Vec::with_capacity(shape.message_len() + 32 * p.keys.t());
        let (points, own, given) = shape.start(p.keys, pid, lie, &mut out);
        p.send(JOIN, 0, pid, &[Vec::new()], &mut out);
        let e = Engine {
            layout,
            round: 1,
            g: *pid,
            points,
            own,
            given,
            taken: Vec::new(),
            form: Zeroizing::new(Vec::with_capacity(32)),
            entry: Vec::new(),
            at: 0,
            masked: Vec::new(),
            stage: Room::new(Stage::Deal),
            #[cfg(feature = "lab")]
            without: 0,
        };
        (e, out)
    }

    /// Whether the last message was the last list, so that the next reply ends the engine.
    pub fn at_last(&self) -> bool {
        self.entry.len() == 32 * LAST
    }

    /// Takes the coordinator's reply to the last message. It reads the bytes behind its note as it sends round 2. It
    /// gives Own if the memory for the long vectors of the check is refused, and any other shortfall ends the process.
    pub fn step(self, p: Parts, reply: &[u8], fresh: &Seed) -> Result<Next, Abort> {
        ct::wiped!(STACK, { self.take(p, reply, fresh) })
    }

    /// The drawn element of L with this number.
    fn element(&self, m: usize) -> Big {
        let mut out = Big::ZERO;
        for c in 0..SMALL {
            out.0[c] = wire::word(self.points.whole.plane(c), DEGREE * m) & wire::low(DEGREE);
        }
        out
    }

    /// The list of this round by place, with the own entry among those of the reply.
    fn list(&self, p: Parts, others: &[u8]) -> Vec<Vec<u8>> {
        let (width, mut out) = (self.entry.len(), Vec::with_capacity(p.keys.t()));
        for j in 0..p.keys.t() {
            let at = width * (j - usize::from(j > p.keys.me));
            out.push(if j == p.keys.me { self.entry.clone() } else { others[at..at + width].to_vec() });
        }
        out
    }

    /// Adds a reply to the view, and gives the coins of its round.
    fn advance(&mut self, rule: u32, sums: &[u8], list: &[u8]) -> Stream {
        let (g, mut coins) = chain(self.round, &self.g, sums, list);
        if !self.holds(rule) {
            coins = chain(self.round, &self.g, &[], &[]).1;
        }
        (self.g, self.round) = (g, self.round + 1);
        coins
    }

    fn take(mut self, p: Parts, reply: &[u8], fresh: &Seed) -> Result<Next, Abort> {
        let (bits, width, macs) = fields(&p.d.row, self.layout, self.round);
        let mut r = Reader::new(reply);
        let slices = r.take(if self.round == 1 { reply.len().saturating_sub(32) } else { 0 })?;
        let (sums, others) = (r.take(bits.div_ceil(8))?, r.take(width * (p.keys.t() - 1))?);
        let sum = r.take(if macs { 32 } else { 0 })?;
        r.done()?;
        let list = self.list(p, others);
        match core::mem::replace(&mut *self.stage, Stage::Spent) {
            Stage::Deal => self.dealt(p, slices, sum, fresh),
            Stage::Circuit { circuit, waiting, lines } => {
                let shown = wire::take(sums, bits)?;
                self.heard(p, &list, sum)?;
                self.gates(p, circuit, waiting, lines, (sums, &shown), &list.concat())
            }
            Stage::Check(claim) if bits > 0 => self.level(p, claim, sums),
            Stage::Check(claim) if width == 0 => self.echoed(p, claim, sum),
            Stage::Check(_) => self.last(p, &list, sum),
            Stage::Spent => Err(Abort::Refused),
        }
    }

    /// The reply to round 1, with test (M1).
    fn dealt(mut self, p: Parts, slices: &[u8], sum: &[u8], fresh: &Seed) -> Result<Next, Abort> {
        let (row, count) = (&p.d.row, self.layout.count());
        self.taken = shape(row, p.keys.a, self.layout).take(p.keys.me, slices, &mut self.points)?;
        if self.holds(rule::JOIN) && !p.hears(JOIN, 0, &self.g, &[Vec::new()], sum) {
            return Err(Abort::Test);
        }
        self.advance(0, &[], &[]);
        let (mut fair, mut masks) = (Vec::new(), Vec::new());
        for i in 0..circuit::fair(row) {
            fair.push(self.points.plain.span(i * count, count));
        }
        for i in 0..row.t * SCORE_BITS {
            let (from, mut to) = (&self.points.owned[i / SCORE_BITS], Wire::zero(count.div_ceil(64)));
            for k in 0..count {
                to.add_span(k, from, SCORE_BITS * k + i % SCORE_BITS, 1);
            }
            masks.push(to);
        }
        self.at = fair.len() * count;
        let circuit = Circuit::new(row, p.d.far as usize / 256, count.div_ceil(64), fair, masks);
        let mut out = self.send_circuit(p, circuit, Vec::new());
        self.entry = ct::open(hash::bytes::<32>("pingo/dealt-note", &[fresh])).to_vec();
        out.extend_from_slice(&self.entry);
        Ok(Next::Send(self, out))
    }

    /// The terms of a round of the circuit. lines holds the places of the rounds before.
    fn send_circuit(&mut self, p: Parts, mut circuit: Circuit, lines: Vec<Line>) -> Vec<u8> {
        let (count, weight) = (self.layout.count(), gf::lagrange(p.keys.t(), p.keys.me));
        let all = fields(&p.d.row, self.layout, self.round).0;
        let (mut words, mut bits) = (Zeroizing::new(vec![0u64; all.div_ceil(64)]), 0);
        let mut waiting = Vec::new();
        for output in circuit.round(self.round - 1) {
            let mut mask = Wire::zero(count.div_ceil(64));
            if output.out.is_some() {
                mask = self.points.plain.span(self.at, count);
                self.at += count;
            }
            let mut term = output.linear.plus(&mask);
            for t in 0..output.products.len() {
                term.add_product(&output.products[t].0, &output.products[t].1);
            }
            wire::add_span(&mut words, bits, &Zeroizing::new(term.bit_times(weight)), 0, count);
            bits += count;
            waiting.push((output, mask));
        }
        let mut out = Vec::with_capacity(bits.div_ceil(8) + 32 * p.keys.t());
        wire::put(&words, bits, &mut out);
        p.pad(self.round, &self.g, &mut out);
        if !bits.is_multiple_of(8) {
            out[bits / 8] &= (1 << (bits % 8)) - 1;
        }
        ct::open_slice(&out);
        *self.stage = Stage::Circuit { circuit, waiting, lines };
        out
    }

    /// The words of the first echo.
    fn words(&self, slices: &[Vec<u8>]) -> Vec<Vec<u8>> {
        if self.holds(rule::WORDS) { slices.to_vec() } else { vec![Vec::new()] }
    }

    /// The tests of rounds 3 and 4, (M2) to (M4).
    fn heard(&self, p: Parts, list: &[Vec<u8>], sum: &[u8]) -> Result<(), Abort> {
        let mut fine = true;
        if self.round == 3 {
            fine = !self.holds(rule::FIRST_ECHO) || p.hears(ECHO, 1, &self.g, &self.words(&self.taken), sum);
        } else if self.round == 4 {
            let points = elements(&list.concat())?;
            fine = !self.holds(rule::FORM_MACS) || p.hears(LIST, 1, &self.g, list, sum);
            fine = fine && (!self.holds(rule::FORM_DEGREE) || fits(p.d.row.f, &points, 1));
        }
        if fine { Ok(()) } else { Err(Abort::Test) }
    }

    /// The point of the test of form.
    fn weigh(&mut self, row: &Row, coins: Stream) {
        let (mut weights, mut sum) = (Weights::new(coins), Zeroizing::new(Sum::ZERO));
        for i in 0..row.t {
            weights.add_form(&self.points.owned[i], owned(self.layout), &mut sum);
        }
        let plain = (circuit::fair(row) + circuit::places(row) - SCORE_BITS) * self.layout.count();
        let blind = kept(&levels(row, self.layout)) + LAST - 1;
        weights.add_form(&self.points.plain, plain, &mut sum);
        weights.add_form(&self.points.whole, DEGREE * blind, &mut sum);
        sum.reduce().plus(&self.element(blind)).encode(&mut self.form);
    }

    /// The reply to a round of the circuit, once its tests have passed.
    fn gates(
        mut self,
        p: Parts,
        mut circuit: Circuit,
        waiting: Vec<(Output, Wire)>,
        mut lines: Vec<Line>,
        reply: (&[u8], &[u64]),
        list: &[u8],
    ) -> Result<Next, Abort> {
        let (count, r, mut bits) = (self.layout.count(), self.round, 0);
        for (output, mut mask) in waiting {
            let mut shown = vec![0u64; count.div_ceil(64)];
            wire::add_span(&mut shown, 0, reply.1, bits, count);
            bits += count;
            let rest = output.linear.plus(&mask);
            mask.add_bits(&shown);
            match &output.out {
                Some(wire) => circuit.set(**wire, mask),
                None => circuit.shown.push(shown.clone()),
            }
            let holds = self.holds(if output.out.is_some() { rule::KEPT } else { rule::OPEN });
            lines.push(Line { products: output.products, rest, shown, holds });
        }
        let coins = self.advance(if r > ROUNDS { rule::WEIGHTS } else { 0 }, reply.0, list);
        self.entry.clear();
        if r > ROUNDS {
            self.masked = masked(&circuit.shown, count);
            let claim = self.batch(p, &lines, coins)?;
            return Ok(self.send_level(p, claim));
        }
        let mut out = self.send_circuit(p, circuit, lines);
        if r == 2 {
            self.weigh(&p.d.row, coins);
            p.send(ECHO, 1, &self.g, &self.words(&self.given), &mut out);
        } else if r == 3 {
            (self.given, self.taken) = (Vec::new(), Vec::new());
            ct::open_slice(&self.form);
            self.entry = self.form.to_vec();
            out.extend_from_slice(&self.entry);
            p.send(LIST, 1, &self.g, &[self.entry.clone()], &mut out);
        }
        Ok(Next::Send(self, out))
    }

    /// The claim on all rows.
    fn batch(&mut self, p: Parts, lines: &[Line], coins: Stream) -> Result<Claim, Abort> {
        let first = kept(&levels(&p.d.row, self.layout));
        let mut last = Zeroizing::new([[Big::ZERO; SMALL]; 2]);
        for i in 0..2 * SMALL {
            if self.holds([rule::MASK_X, rule::MASK_Y][i / SMALL]) {
                last[i / SMALL][i % SMALL] = self.element(first + i);
            }
        }
        *last = [check::flip(&last[0]), check::flip(&last[1])];
        let owners = (&self.points.owned[..], owned(self.layout), self.holds(rule::OWNED));
        let drawn = (&self.points.plain, self.at, self.holds(rule::DRAWN));
        let (count, weight) = (self.layout.count(), gf::lagrange(p.keys.t(), p.keys.me));
        let batch = Batch::new(lines, count, Weights::new(coins), owners, drawn, &last, weight)?;
        self.at = 0;
        Ok(Claim::Bits(Box::new(batch)))
    }

    /// The message of a level, or the second echo after the last level.
    fn send_level(mut self, p: Parts, claim: Claim) -> Next {
        let (plan, level) = (levels(&p.d.row, self.layout), self.round - ROUNDS - 2);
        let mut out = Vec::with_capacity(32 * p.keys.t().max(14));
        if level < plan.len() {
            let weight = gf::lagrange(p.keys.t(), p.keys.me);
            let values = Zeroizing::new(claim.values(plan[level], weight));
            for m in 0..values.len() {
                values[m].plus(&self.element(self.at + m).scale(weight)).encode(&mut out);
            }
            p.pad(self.round, &self.g, &mut out);
            for m in 0..values.len() {
                out[32 * m + 31] &= 127;
            }
            ct::open_slice(&out);
        } else {
            p.send(ECHO, 2, &self.g, &[Vec::new()], &mut out);
        }
        *self.stage = Stage::Check(claim);
        Next::Send(self, out)
    }

    /// The reply to a level, with (M5).
    fn level(mut self, p: Parts, claim: Claim, sums: &[u8]) -> Result<Next, Abort> {
        let mut kept = Zeroizing::new(elements(sums)?);
        let coin = Big::draw(&mut self.advance(rule::COINS, sums, &[]));
        let coin = if self.holds(rule::HASHED_COIN) { coin } else { Big::small(14) };
        if check::is_node(&coin) {
            return Err(Abort::Test);
        }
        for m in 0..kept.len() {
            kept[m] = kept[m].plus(&self.element(self.at + m));
        }
        self.at += kept.len();
        let next = claim.fold(kept.len() / 2 + 1, &kept, &coin)?;
        Ok(self.send_level(p, next))
    }

    /// The reply to the second echo, with (M6).
    fn echoed(mut self, p: Parts, claim: Claim, sum: &[u8]) -> Result<Next, Abort> {
        if self.holds(rule::SECOND_ECHO) && !p.hears(ECHO, 2, &self.g, &[Vec::new()], sum) {
            return Err(Abort::Test);
        }
        let list = Zeroizing::new(claim.list());
        self.entry.reserve_exact(32 * LAST);
        for m in 0..list.len() {
            list[m].encode(&mut self.entry);
        }
        ct::open_slice(&self.entry);
        let mut out = self.entry.clone();
        p.send(LIST, 2, &self.g, &[self.entry.clone()], &mut out);
        (self.round, *self.stage) = (self.round + 1, Stage::Check(claim));
        Ok(Next::Send(self, out))
    }

    /// The reply to the last list, with (M7) to (M9).
    fn last(self, p: Parts, list: &[Vec<u8>], sum: &[u8]) -> Result<Next, Abort> {
        let (points, f) = (elements(&list.concat())?, p.d.row.f);
        let v = through(f, &points, LAST, 0);
        let true_product = check::trace(1, &check::flip(&v[..5]), &check::flip(&v[5..10])) == v[10];
        if (self.holds(rule::LAST_MACS) && !p.hears(LIST, 2, &self.g, list, sum))
            || (self.holds(rule::LAST_DEGREE) && !fits(f, &points, LAST))
            || (self.holds(rule::TRACE) && !true_product)
        {
            return Err(Abort::Test);
        }
        let (count, coins) = (owned(self.layout), Coins { masked: self.masked, digest: self.g });
        let mut out = Passed { coins, own: vec![0; count], points: vec![vec![0; count]; p.keys.t()] };
        for k in 0..count {
            out.own[k] = (self.own[k / 64] >> (k % 64)) as u8 & 1;
            for i in 0..p.keys.t() {
                out.points[i][k] = self.points.owned[i].at(k);
            }
        }
        Ok(Next::Pass(out))
    }
}

/// The coordinator's part.
pub struct Relay {
    row: Row,
    a: usize,
    layout: Layout,
    round: usize,
    g: Digest,
    shown: Vec<Vec<u64>>,
}

/// What the coordinator sends next, one reply for each place.
pub enum Replies {
    /// The engine goes on.
    Each(Vec<Vec<u8>>),
    /// The last replies, with the masked coins and the digest.
    Last(Vec<Vec<u8>>, Coins),
}

impl Relay {
    /// For a pool.
    pub fn new(d: &Derived, a: usize, pid: &Digest, layout: Layout) -> Relay {
        Relay { row: d.row, a, layout, round: 1, g: *pid, shown: Vec::new() }
    }

    /// The slices of each place, from the heads of the messages of round 1.
    fn slices(&self, shape: &Shape, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let mut listed = Vec::with_capacity(messages.len());
        for j in 0..messages.len() {
            listed.push(shape.read(&messages[j][..shape.message_len()])?);
        }
        Ok(shape.relay(&listed))
    }

    /// Takes the messages of all signers, by place.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Replies, Abort> {
        let (t, r, count) = (self.row.t, self.round, self.layout.count());
        let last = ROUNDS + 3 + levels(&self.row, self.layout).len();
        if messages.len() != t || r > last {
            return Err(Abort::Refused);
        }
        let (shape, (bits, width, macs)) =
            (shape(&self.row, self.a, self.layout), fields(&self.row, self.layout, r));
        let head = if r == 1 { shape.message_len() } else { bits.div_ceil(8) };
        let (mut fine, mut sums, mut list) = (true, vec![0u8; bits.div_ceil(8)], Vec::new());
        for j in 0..t {
            fine &= messages[j].len() == head + width + if macs { 32 * (t - 1) } else { 0 };
        }
        if !fine {
            return Err(Abort::Malformed);
        }
        for j in 0..t {
            for i in 0..sums.len() {
                sums[i] ^= messages[j][i];
            }
            list.extend_from_slice(&messages[j][head..head + width]);
        }
        let all = wire::take(&sums, bits)?;
        let mut out = if r == 1 { self.slices(&shape, messages)? } else { vec![sums.clone(); t] };
        for v in 0..t {
            out[v].extend_from_slice(&list[..width * v]);
            out[v].extend_from_slice(&list[width * (v + 1)..]);
            let mut sum = vec![0u8; if macs { 32 } else { 0 }];
            for j in 0..t {
                let at = head + width + 32 * (v - usize::from(v > j));
                for b in 0..if j == v { 0 } else { sum.len() } {
                    sum[b] ^= messages[j][at + b];
                }
            }
            out[v].extend_from_slice(&sum);
        }
        if circuit::FIRST_OPEN < r && r <= ROUNDS + 1 {
            let mut shown = vec![0u64; count.div_ceil(64)];
            wire::add_span(&mut shown, 0, &all, bits - count, count);
            self.shown.push(shown);
        }
        if r + 1 < last {
            self.g = chain(r, &self.g, &sums, &list).0;
        }
        self.round += 1;
        if r < last {
            return Ok(Replies::Each(out));
        }
        Ok(Replies::Last(out, Coins { masked: masked(&self.shown, count), digest: self.g }))
    }
}
