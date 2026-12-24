//! The engine that makes the coins of a pool on shared bits (proofs/pingo-coin.md).
//!
//! A set seed gives three kinds of streams. The stream coin-draw, on pid, holds all values that no reply bears on: a row
//! of whole words for each fair bit and then for each masked output of the circuit, one bit for each attempt, and four
//! words for each mask of a level and for the last mask. The streams of the bits of the masks of scores are those of
//! module seeds. The stream coin-blind, on the last digest, holds 32 bytes for each place. A pair key gives coin-pad, on
//! the round and the digest before it, and coin-verdict, on the last digest and the target.
mod check;
mod circuit;
mod draw;
#[cfg(feature = "dealer")]
pub mod ext;
#[cfg(not(feature = "dealer"))]
mod ext;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
mod small;

use crate::Abort;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Seed;
use crate::key::Key;
use crate::memory::Wiped;
use crate::params::Derived;
use crate::params::Row;
use crate::params::SCORE_BITS;
use crate::seeds::Seeds;
use crate::stream;
use check::Claim;
use check::Line;
use circuit::Circuit;
use circuit::Output;
use circuit::ROUNDS;
use core::hint::black_box;
use draw::Order;
use draw::Planes;
use ext::Ext;
use mldsa::keccak::Stream;
use small::Wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The layout of a pool: block b has the active signers of turn b mod turns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Blocks.
    pub blocks: usize,
    /// Attempts of a block.
    pub attempts: usize,
}

impl Layout {
    /// All attempts.
    pub fn count(&self) -> usize {
        self.blocks * self.attempts
    }

    /// Whether it has 1 to 2^16 attempts over all blocks, so that two bytes name each block.
    #[cfg(feature = "parts")]
    fn allowed(&self) -> bool {
        match self.blocks.checked_mul(self.attempts) {
            Some(count) => 1 <= count && count <= crate::params::MOST_ATTEMPTS,
            None => false,
        }
    }
}

/// What a signer keeps when it passes.
pub struct Coins {
    /// The masked coin of each attempt, block by block.
    pub masked: Vec<u16>,
    /// The digest of the run.
    pub digest: Digest,
}

/// The parts of a key that the engine reads.
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "parts"), non_exhaustive)]
pub struct Parts<'a> {
    /// The row and its numbers.
    pub d: &'a Derived,
    /// The signer set.
    pub set: &'a [usize],
    /// This signer's place.
    pub place: usize,
    /// Its set seeds.
    pub seeds: &'a Seeds,
    /// Its pair keys, by place.
    pub pairs: &'a [Seed],
}

impl Parts<'_> {
    /// Of a key.
    pub(crate) fn of(key: &Key) -> Parts<'_> {
        Parts { d: &key.group.d, set: &key.set, place: key.place, seeds: &key.seeds, pairs: &key.pairs }
    }

    /// Adds the pads with all other signers.
    fn pad(self, label: &str, input: &[u8], message: &mut [u8]) {
        let mut pad = vec![0u8; message.len()];
        for l in 0..self.set.len() {
            if l != self.place {
                let pair = (1 << self.set[self.place]) | (1 << self.set[l]);
                stream::one(label, &self.pairs[l], pair, input).squeeze(&mut pad);
                for i in 0..pad.len() {
                    message[i] ^= pad[i];
                }
            }
        }
        pad.zeroize();
    }
}

/// The digest of round r, and the stream of its coins.
pub fn chain(r: usize, before: &Digest, reply: &[u8]) -> (Digest, Stream) {
    let (mut coins, mut g) = (hash::xof("pingo/coin-chain", &[&hash::number(r), before, reply]), [0u8; 64]);
    coins.squeeze(&mut g);
    (g, coins)
}

fn element(s: &mut Stream) -> Ext {
    let mut b = [0u8; 32];
    s.squeeze(&mut b);
    Ext::decode(&b)
}

/// The blocks of each level of the check.
pub fn levels(row: &Row, layout: Layout) -> Vec<usize> {
    check::plan(circuit::products(row) * layout.count() + 1)
}

/// The bits of a message of round r, up to Open.
pub fn message_bits(row: &Row, layout: Layout, r: usize) -> usize {
    let plan = levels(row, layout);
    if r <= ROUNDS {
        circuit::outputs(row, r) * layout.count()
    } else if r <= ROUNDS + plan.len() {
        256 * (2 * plan[r - ROUNDS - 1] - 2)
    } else {
        256
    }
}

/// The number of products of each output of an attempt, in the order of the batch.
#[cfg(feature = "lab")]
pub fn shape(row: &Row) -> Vec<usize> {
    let zeros = |n: usize| (0..n).map(|_| Wire::zero(1)).collect();
    let mut c = Circuit::new(row, 0, 1, zeros(circuit::fair(row)), zeros(SCORE_BITS * row.active));
    c.shown = vec![vec![0]; SCORE_BITS];
    (1..ROUNDS + 1).flat_map(|r| c.round(r)).map(|p| p.products.len()).collect()
}

/// Whether bytes hold exactly this many bits, with zeros after them.
fn fits(bytes: &[u8], bits: usize) -> bool {
    bytes.len() == bits.div_ceil(8) && (bits.is_multiple_of(8) || bytes[bits / 8] >> (bits % 8) == 0)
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

/// Bytes of stack that a step overwrites when it ends, as a best effort. In a pool the calls of the session do so.
#[cfg(feature = "parts")]
const STACK: usize = 1 << 16;

/// What a signer has sent last. Secrets lie on the heap, where they are wiped in place, so a move leaves none behind.
enum Stage {
    /// A round of the circuit, whose outputs wait for their replies beside their masks.
    Circuit { circuit: Circuit, waiting: Vec<(Output, Wire)>, lines: Vec<Line> },
    /// A level of the check, or Open. A claim can have an unset word, so the whole box is wiped.
    Check(Wiped<Claim>),
    /// Verdict, with the message that it keeps.
    Verdict(Box<Zeroizing<Ext>>),
    /// Nothing that a reply can answer.
    Spent,
}

/// A signer's state between two rounds.
pub struct Engine {
    layout: Layout,
    order: Order,
    drawn: Planes,
    /// The next drawn word in the circuit, then the first mask of the level last sent, then the last mask.
    at: usize,
    round: usize,
    g: Digest,
    masked: Vec<u16>,
    /// The smaller stages leave unset bytes, which a move of the engine would copy, so the stage has a wiped box.
    stage: Wiped<Stage>,
    #[cfg(feature = "lab")]
    without: (u32, Digest),
}

/// What a step gives.
#[allow(clippy::large_enum_variant)]
pub enum Next {
    /// The next state and message.
    Send(Engine, Vec<u8>),
    /// The signer has passed.
    Pass(Coins),
}

impl Engine {
    /// Starts on the name of a pool, and gives the message of round 1. The caller has tested that the name holds its
    /// fresh bytes and hashes the layout, and that the layout has 1 to 2^16 attempts over all blocks, since a block is
    /// named in two bytes.
    pub(crate) fn start(key: &Key, pid: &Digest, layout: Layout) -> (Engine, Vec<u8>) {
        let p = Parts::of(key);
        let (e, circuit) = Engine::new(p, pid, layout);
        e.send_circuit(p, circuit, Vec::new())
    }

    /// Takes the coordinator's reply to the last message. It gives Own if the memory of the check is refused.
    pub(crate) fn step(self, key: &Key, reply: &[u8]) -> Result<Next, Abort> {
        self.take(Parts::of(key), reply)
    }

    /// Whether the last message was Verdict, so that the next reply ends the engine.
    pub fn at_verdict(&self) -> bool {
        matches!(*self.stage, Stage::Verdict(_))
    }

    /// The same as start, on parts and a name that the caller gives. It tests the count of attempts itself.
    #[cfg(feature = "parts")]
    pub fn start_on(p: &Parts, pid: &Digest, layout: Layout) -> Result<(Engine, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !layout.allowed() {
                return Err(Abort::Refused);
            }
            let (e, circuit) = Engine::new(*p, pid, layout);
            Ok(e.send_circuit(*p, circuit, Vec::new()))
        })
    }

    /// The same as step, on the parts of a key. Own says that memory was refused, and is no verdict.
    #[cfg(feature = "parts")]
    pub fn step_on(self, p: &Parts, reply: &[u8]) -> Result<Next, Abort> {
        ct::wiped!(STACK, { self.take(*p, reply) })
    }

    /// The same as start_on, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        p: &Parts,
        pid: &Digest,
        layout: Layout,
        rules: u32,
    ) -> Result<(Engine, Vec<u8>), Abort> {
        if !layout.allowed() {
            return Err(Abort::Refused);
        }
        let (mut e, circuit) = Engine::new(*p, pid, layout);
        e.without.0 = rules;
        Ok(e.send_circuit(*p, circuit, Vec::new()))
    }

    /// The message of Verdict that this signer keeps, which a cheater knows.
    #[cfg(feature = "lab")]
    pub fn kept(&self) -> Option<Ext> {
        if let Stage::Verdict(own) = &*self.stage { Some(***own) } else { None }
    }

    #[cfg(feature = "lab")]
    fn holds(&self, rule: u32) -> bool {
        self.without.0 & rule == 0
    }

    #[cfg(not(feature = "lab"))]
    fn holds(&self, _rule: u32) -> bool {
        true
    }

    /// The digest that the pads of a round read.
    fn view(&self) -> Digest {
        #[cfg(feature = "lab")]
        if !self.holds(rule::VIEW) {
            return self.without.1;
        }
        self.g
    }

    fn new(p: Parts, pid: &Digest, layout: Layout) -> (Engine, Circuit) {
        let (row, width, order) = (&p.d.row, layout.count().div_ceil(64), Order::new(p));
        let (mut rows, mut elements, plan) = (circuit::fair(row), 1, levels(row, layout));
        for r in 1..ROUNDS + 1 {
            rows += circuit::outputs(row, r);
        }
        for i in 0..plan.len() {
            elements += 2 * plan[i] - 2;
        }
        let words = (rows - SCORE_BITS) * width + 4 * elements;
        let drawn = Planes::draw(p, &order, "pingo/coin-draw", pid, words);
        let mut fair = Vec::with_capacity(circuit::fair(row));
        for i in 0..circuit::fair(row) {
            fair.push(drawn.wire(i * width, width));
        }
        let at = fair.len() * width;
        let circuit =
            Circuit::new(row, p.d.far as usize / 256, width, fair, draw::masks(p, &order, pid, layout));
        let e = Engine {
            layout,
            order,
            drawn,
            at,
            round: 1,
            g: *pid,
            masked: Vec::new(),
            stage: Wiped::new(Stage::Spent),
            #[cfg(feature = "lab")]
            without: (0, *pid),
        };
        (e, circuit)
    }

    /// Adds the pads of this round, and clears the bits past the last.
    fn hide(&self, p: Parts, mut message: Vec<u8>) -> Vec<u8> {
        if self.holds(rule::PADS) {
            let mut input = hash::number(self.round).to_vec();
            input.extend_from_slice(&self.view());
            p.pad("pingo/coin-pad", &input, &mut message);
        }
        let bits = message_bits(&p.d.row, self.layout, self.round);
        if !bits.is_multiple_of(8) {
            message[bits / 8] &= (1 << (bits % 8)) - 1;
        }
        ct::open_slice(&message);
        message
    }

    /// The message of a round of the circuit. lines holds the outputs of the rounds before.
    fn send_circuit(mut self, p: Parts, mut circuit: Circuit, lines: Vec<Line>) -> (Engine, Vec<u8>) {
        let (count, weight) = (self.layout.count(), small::lagrange(p.set.len(), p.place));
        let (width, mut bits) = (count.div_ceil(64), 0);
        let mut words = vec![0u64; message_bits(&p.d.row, self.layout, self.round).div_ceil(64)];
        let mut waiting = Vec::new();
        for output in circuit.round(self.round) {
            let mut mask = Wire::zero(width);
            if output.out.is_some() {
                mask = self.drawn.wire(self.at, width);
                self.at += width;
            }
            let mut term = output.linear.plus(&mask);
            for t in 0..output.products.len() {
                term.add_product(&output.products[t].0, &output.products[t].1);
            }
            let mut sent = term.bit_times(weight);
            small::put_bits(&mut words, bits, &sent, count);
            sent.zeroize();
            bits += count;
            waiting.push((output, mask));
        }
        let mut out = vec![0u8; bits.div_ceil(8)];
        for i in 0..out.len() {
            out[i] = (words[i / 8] >> (8 * (i % 8))) as u8;
        }
        words.zeroize();
        let out = self.hide(p, out);
        *self.stage = Stage::Circuit { circuit, waiting, lines };
        (self, out)
    }

    /// The message of a level, or of Open after the last level.
    fn send_check(&self, p: Parts, claim: &Claim) -> Vec<u8> {
        let (plan, level) = (levels(&p.d.row, self.layout), self.round - ROUNDS - 1);
        let (weight, mut out) = (small::lagrange(p.set.len(), p.place), Vec::with_capacity(32 * 14));
        if level < plan.len() {
            let mut values = claim.values(plan[level], 1 << (3 * (plan.len() - level - 1)));
            for m in 0..values.len() {
                values[m].plus(&self.drawn.element(self.at + 4 * m)).scale(weight).encode(&mut out);
            }
            values.zeroize();
        } else {
            claim.left().scale(weight).encode(&mut out);
        }
        self.hide(p, out)
    }

    /// The messages of Verdict toward all other places, and the one toward this signer, which it keeps.
    fn send_verdict(&self, p: Parts, error: &Ext) -> (Ext, Vec<u8>) {
        let t = p.set.len();
        let blinds = Planes::draw(p, &self.order, "pingo/coin-blind", &self.g, 4 * t);
        let (weight, mut own, mut out) = (small::lagrange(t, p.place), Ext::ZERO, Vec::with_capacity(32 * t));
        for v in 0..t {
            let mut blind = blinds.element(if self.holds(rule::BLIND_TARGET) { 4 * v } else { 0 });
            if !self.holds(rule::BLIND) {
                blind = Ext::small(1);
            }
            let (mut message, mut input) = (Vec::with_capacity(32), self.g.to_vec());
            blind.times(error).scale(weight).encode(&mut message);
            input.extend_from_slice(&hash::number(if self.holds(rule::PAD_TARGET) { v } else { 0 }));
            p.pad("pingo/coin-verdict", &input, &mut message);
            if v == p.place {
                own = Ext::decode(&message);
            } else {
                out.extend_from_slice(&message);
            }
            blind.zeroize();
            message.zeroize();
        }
        ct::open_slice(&out);
        (own, out)
    }

    /// Adds a reply to the view, and gives the coins of its round.
    fn advance(&mut self, rule: u32, reply: &[u8]) -> Stream {
        let (g, coins) = chain(self.round, &self.g, &reply[..if self.holds(rule) { reply.len() } else { 0 }]);
        (self.g, self.round) = (g, self.round + 1);
        coins
    }

    fn take(mut self, p: Parts, reply: &[u8]) -> Result<Next, Abort> {
        let (row, count, r) = (&p.d.row, self.layout.count(), self.round);
        if !fits(reply, message_bits(row, self.layout, r)) {
            return Err(Abort::Malformed);
        }
        let plan = levels(row, self.layout);
        let out = match core::mem::replace(&mut *self.stage, Stage::Spent) {
            Stage::Circuit { mut circuit, waiting, mut lines } => {
                let mut bits = 0;
                for (output, mut shown) in waiting {
                    let e = small::take_bits(reply, bits, count);
                    bits += count;
                    shown.add_bits(&e);
                    let line = Line { products: output.products, rest: output.linear.plus(&shown) };
                    if output.out.is_some() || self.holds(rule::OPEN_OUTPUTS) {
                        lines.push(line);
                    }
                    match output.out {
                        Some(wire) => circuit.set(*wire, shown),
                        None => circuit.shown.push(e),
                    }
                }
                let mut coins = self.advance(rule::WEIGHTS, reply);
                if r < ROUNDS {
                    let (next, out) = self.send_circuit(p, circuit, lines);
                    return Ok(Next::Send(next, out));
                }
                self.masked = masked(&circuit.shown, count);
                let mut last = self.at;
                for i in 0..plan.len() {
                    last += 4 * (2 * plan[i] - 2);
                }
                let last = if self.holds(rule::LAST_MASK) { self.drawn.element(last) } else { Ext::ZERO };
                let claim = Wiped::new(Claim::batch(&lines, count, &mut coins, &last)?);
                let out = self.send_check(p, &claim);
                *self.stage = Stage::Check(claim);
                out
            }
            Stage::Check(claim) => {
                let (coin, level) = (element(&mut self.advance(rule::COINS, reply)), r - ROUNDS - 1);
                if level < plan.len() {
                    let coin = if self.holds(rule::HASHED_COIN) { coin } else { Ext::small(14) };
                    if coin.is_node() {
                        return Err(Abort::Test);
                    }
                    let mut shown = Vec::with_capacity(reply.len() / 32);
                    for m in 0..reply.len() / 32 {
                        shown.push(Ext::decode(&reply[32 * m..]).plus(&self.drawn.element(self.at + 4 * m)));
                    }
                    self.at += 4 * shown.len();
                    let next = claim.fold(plan[level], 1 << (3 * (plan.len() - level - 1)), &shown, &coin);
                    shown.zeroize();
                    let next = next?;
                    let out = self.send_check(p, &next);
                    *self.stage = Stage::Check(Wiped::new(next));
                    out
                } else {
                    let mut error = claim.error(&Ext::decode(reply), &coin);
                    let (own, out) = self.send_verdict(p, &error);
                    error.zeroize();
                    *self.stage = Stage::Verdict(Box::new(Zeroizing::new(own)));
                    out
                }
            }
            Stage::Verdict(own) => {
                let (gap, mut differs) = (own.plus(&Ext::decode(reply)), 0);
                for c in 0..8 {
                    differs |= gap.0[c];
                }
                if ct::open(black_box(differs) != 0) {
                    return Err(Abort::Test);
                }
                return Ok(Next::Pass(Coins { masked: self.masked, digest: self.g }));
            }
            Stage::Spent => return Err(Abort::Refused),
        };
        Ok(Next::Send(self, out))
    }
}

/// The coordinator's part.
pub struct Relay {
    row: Row,
    layout: Layout,
    round: usize,
    g: Digest,
    shown: Vec<Vec<u64>>,
}

/// What the coordinator sends next.
pub enum Replies {
    /// One reply for all signers.
    All(Vec<u8>),
    /// The last replies, one for each place, with the masked coins and the digest.
    Last(Vec<Vec<u8>>, Coins),
}

impl Relay {
    /// For a pool.
    pub fn new(d: &Derived, pid: &Digest, layout: Layout) -> Relay {
        Relay { row: d.row, layout, round: 1, g: *pid, shown: Vec::new() }
    }

    /// Takes the messages of all signers, by place.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Replies, Abort> {
        let (t, r, count) = (self.row.t, self.round, self.layout.count());
        let verdict = ROUNDS + levels(&self.row, self.layout).len() + 2;
        if messages.len() != t || r > verdict {
            return Err(Abort::Refused);
        }
        let bits = if r == verdict { 256 * (t - 1) } else { message_bits(&self.row, self.layout, r) };
        for j in 0..t {
            if !fits(&messages[j], bits) {
                return Err(Abort::Malformed);
            }
        }
        self.round += 1;
        if r == verdict {
            let mut replies = vec![vec![0u8; 32]; t];
            for j in 0..t {
                for m in 0..t - 1 {
                    let v = if m < j { m } else { m + 1 };
                    for i in 0..32 {
                        replies[v][i] ^= messages[j][32 * m + i];
                    }
                }
            }
            return Ok(Replies::Last(replies, Coins { masked: masked(&self.shown, count), digest: self.g }));
        }
        let mut sum = vec![0u8; bits.div_ceil(8)];
        for j in 0..t {
            for i in 0..sum.len() {
                sum[i] ^= messages[j][i];
            }
        }
        if circuit::FIRST_OPEN <= r && r <= ROUNDS {
            self.shown.push(small::take_bits(&sum, bits - count, count));
        }
        self.g = chain(r, &self.g, &sum).0;
        Ok(Replies::All(sum))
    }
}
