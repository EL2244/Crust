//! Steps 4 and 5 for one pair: base transfers on values of the engine, and two runs of SoftSpokenOT [Roy, ePrint
//! 2022/192] on 27 trees of depth 8. The bytes are those inside a link. Turn t is round 11 + t of the set-up.
use super::links::pair_name;
use crate::draws::Draws;
use crate::error::{Abort, check};
use crate::lanes::{LANES, Prefix, Sponges, word};
use crate::pairs::Digest;
use crate::params::BASE;
use crate::trees::{self, Names, Node};
use core::hint::black_box;
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_core::pack::{Vector, write_values};
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// The depth of a tree of a run, and the count of trees.
const DEPTH: usize = 8;
const TREES: usize = BASE / DEPTH;
/// Weighted sums of the check, and the rows that mask them.
const SUMS: usize = 20;
const SPENT: usize = 8 * SUMS;
/// Words of the longest column, which lies in one block of a stream.
const WORDS: usize = 12;
/// Values of D.
const WIDE: usize = 5;
/// Bytes of the seed of a check, and of its answer.
const SEED: usize = 32;
const ANSWER: usize = SUMS * (TREES + 1);
/// Bytes of the stack that a turn overwrites.
const WIPE: usize = 1 << 15;

/// Twenty elements of GF(2^8), one in each byte of the first twenty.
type Sums = [u64; 3];

/// Whether party a is the grower of the base transfers toward b: of j < h, the holder is j if h - j is odd.
pub fn grows(a: usize, b: usize) -> bool {
    ((a ^ b) & 1 == 1) == (a > b)
}

/// Bytes of a column of run 1 or 2: the rows in use, filled to a whole byte, and then the masks.
fn column_bytes(run: usize, count: usize) -> usize {
    (count + if run == 1 { BASE } else { 0 }).div_ceil(8) + SPENT / 8
}

/// Bytes that the grower (or the holder) sends in a turn, for so many transfers for trees.
pub fn bytes(turn: usize, grower: bool, count: usize) -> usize {
    if grower != (turn % 2 == 1) {
        return 0;
    }
    match turn {
        0 => Vector::values(BASE).len(),
        1 | 4 => TREES * trees::message_bytes(DEPTH) + (TREES - 1) * column_bytes(1 + turn / 4, count),
        2 | 5 => SEED,
        3 | 6 => ANSWER,
        _ => 0,
    }
}

/// What step 1 left: K and D at a grower (five values a transfer, five for four transfers), a and z at a holder.
pub struct Handed {
    /// K or z.
    pub wide: Secret<Vec<Fp>>,
    /// D or a.
    pub other: Secret<Vec<Fp>>,
}

/// The names of one run.
struct Run {
    trees: Names,
    leaf: Prefix,
    bits: Prefix,
    out: Prefix,
    fields: Vec<u8>,
    /// Bytes of a column.
    size: usize,
}

impl Run {
    fn new(name: &Digest, chooser: usize, holder: usize, run: usize, count: usize) -> Run {
        let (trees, way) =
            (Names::new(name, chooser, holder, run as u8), [chooser as u8, holder as u8, run as u8]);
        let leaf = Prefix::new("glaze-lasting/run-leaf", &[name, &way]);
        let bits = Prefix::new("glaze-lasting/run-bits", &[name, &way]);
        let out = Prefix::new("glaze-lasting/run-out", &[name, &way]);
        let mut fields = name.to_vec();
        fields.extend_from_slice(&way);
        Run { trees, leaf, bits, out, fields, size: column_bytes(run, count) }
    }

    /// The sums of the streams of one tree's leaves: eight columns by the bits of their places, and then the sum of all.
    /// The leaf at place y has the number y XOR turn, and its stream reads a seed hashed from it. Place 0 enters the last
    /// sum alone.
    fn spread(&self, tree: usize, leaves: &[u8], turn: u16) -> Secret<Vec<u8>> {
        let (mut four, mut seeds) = (Sponges::<LANES>::empty(), Zeroizing::new([[0u64; LANES]; 4]));
        let mut heads = Zeroizing::new([0u64; LANES]);
        let mut sums = Zeroizing::new([[[0u64; LANES]; WORDS]; DEPTH + 1]);
        for group in 0..(1 << DEPTH) / LANES {
            for l in 0..LANES {
                let y = LANES * group + l;
                heads[l] = tree as u64 | ((y as u16 ^ turn) as u64) << 16;
                for w in 0..4 {
                    seeds[w][l] = word(leaves, 4 * y + w);
                }
            }
            four.start(&self.leaf, &heads, &seeds);
            seeds.copy_from_slice(&four.state[..4]);
            four.start(&self.bits, &heads, &seeds);
            for i in LANES.ilog2() as usize..DEPTH + 1 {
                if i == DEPTH || (LANES * group) >> i & 1 == 1 {
                    fold(&mut sums[i], &four.state);
                }
            }
        }
        // The low bits of a place are those of its lane.
        let mut out = Secret::new(vec![0u8; (DEPTH + 1) * self.size]);
        for i in 0..DEPTH + 1 {
            let low = 1 << i < LANES;
            for l in 0..LANES {
                if !low || l >> i & 1 == 1 {
                    let from = if low { DEPTH } else { i };
                    add_lane(&mut out[i * self.size..(i + 1) * self.size], &sums[from], l);
                }
            }
        }
        out
    }

    /// The weights of all rows: from the seed on the rows in use, and x^e in sum s on mask 8 s + e.
    fn weights(&self, seed: &[u8]) -> Zeroizing<Vec<Sums>> {
        let mut x = Xof::labelled(b"glaze-lasting/run-weights");
        x.absorb_string(&self.fields);
        x.absorb_string(seed);
        let (mut s, mut b) = (x.finish(), [0u8; SUMS]);
        let mut out = Zeroizing::new(Vec::with_capacity(8 * self.size));
        for _ in 0..8 * self.size - SPENT {
            s.squeeze(&mut b);
            out.push(read_sums(&b));
        }
        for m in 0..SPENT {
            let mut unit = [0u64; 3];
            unit[m / 64] = 1 << (m % 64);
            out.push(unit);
        }
        out
    }

    /// The string of row j: the hash of its 27 bytes, each with the like byte of shift added.
    fn string(&self, columns: &[u8], j: usize, shift: &[u16], out: &mut [u8]) {
        let mut row = Zeroizing::new([0u8; 32]);
        for c in 0..TREES * DEPTH {
            row[c / DEPTH] |= (columns[c * self.size + j / 8] >> (j % 8) & 1) << (c % DEPTH);
        }
        for b in 0..shift.len() {
            row[b] ^= shift[b] as u8;
        }
        self.out.squeeze(j as u64, &row, out);
    }
}

/// Adds the first words of each state to the sums.
fn fold(sums: &mut [[u64; LANES]; WORDS], state: &[[u64; LANES]; 25]) {
    for w in 0..WORDS {
        for l in 0..LANES {
            sums[w][l] ^= state[w][l];
        }
    }
}

/// Adds the bytes of lane l of the sums.
fn add_lane(out: &mut [u8], sums: &[[u64; LANES]; WORDS], l: usize) {
    for x in 0..out.len() {
        out[x] ^= (sums[x / 8][l] >> (8 * (x % 8))) as u8;
    }
}

/// Adds b to a under a mask.
fn add(a: &mut [u8], b: &[u8], mask: u8) {
    for i in 0..a.len() {
        a[i] ^= b[i] & mask;
    }
}

fn read_sums(b: &[u8]) -> Sums {
    let mut out = [0u64; 3];
    for i in 0..SUMS {
        out[i / 8] |= (b[i] as u64) << (8 * (i % 8));
    }
    out
}

fn write_sums(x: &Sums, out: &mut Vec<u8>) {
    for i in 0..SUMS {
        out.push((x[i / 8] >> (8 * (i % 8))) as u8);
    }
}

/// All ones if bit i of x is set.
fn bit_mask(x: u64, i: usize) -> u64 {
    black_box((x >> i & 1).wrapping_neg())
}

/// The sum of the weights of the rows whose bit is set.
fn weigh(column: &[u8], weights: &[Sums]) -> Sums {
    let mut out = [0u64; 3];
    for j in 0..weights.len() {
        let mask = bit_mask(column[j / 8] as u64, j % 8);
        for w in 0..3 {
            out[w] ^= weights[j][w] & mask;
        }
    }
    out
}

/// The sums over GF(2^8) = F_2[x]/(x^8 + x^4 + x^3 + x + 1) of the bytes of tree b, plus digit times more.
fn weigh_bytes(run: &Run, columns: &[u8], b: usize, weights: &[Sums], digit: u16, more: &Sums) -> Sums {
    const LOW: u64 = 0x0101_0101_0101_0101;
    let mut out = [0u64; 3];
    for k in 0..DEPTH {
        let i = DEPTH - 1 - k;
        let (at, mask) = ((DEPTH * b + i) * run.size, bit_mask(digit as u64, i));
        let bits = weigh(&columns[at..at + run.size], weights);
        for w in 0..3 {
            let times_x = (out[w] & (0x7f * LOW)) << 1 ^ (out[w] >> 7 & LOW).wrapping_mul(0x1b);
            out[w] = times_x ^ bits[w] ^ (more[w] & mask);
        }
    }
    out
}

/// The end of a run that knows all leaves, before its answer.
struct Chooser {
    run: Run,
    choices: Secret<Vec<u8>>,
    columns: Secret<Vec<u8>>,
}

/// The end that lacks one leaf of each tree, before the test of the answer.
struct Holder {
    run: Run,
    digits: Secret<Vec<u16>>,
    columns: Secret<Vec<u8>>,
    seed: Secret<Vec<u8>>,
}

/// Transfers at their receiver: a byte for each choice, and 32 bytes for each string.
type Picked = (Secret<Vec<u8>>, Secret<Vec<u8>>);

fn nodes(bytes: &[u8]) -> Zeroizing<Vec<Node>> {
    let mut out = Zeroizing::new(vec![[0u8; 32]; bytes.len() / 32]);
    for i in 0..out.len() {
        out[i].copy_from_slice(&bytes[32 * i..32 * (i + 1)]);
    }
    out
}

/// Both strings of the first count transfers.
pub(super) fn twins(strings: &[u8], count: usize) -> Zeroizing<Vec<[Node; 2]>> {
    let mut out = Zeroizing::new(vec![[[0u8; 32]; 2]; count]);
    for i in 0..2 * count {
        out[i / 2][i % 2].copy_from_slice(&strings[32 * i..32 * (i + 1)]);
    }
    out
}

impl Chooser {
    /// Grows the trees on both strings of 216 transfers. It gives their message and the corrections.
    fn grow(run: Run, roots: &[u8], strings: &[u8]) -> (Chooser, Vec<u8>) {
        let (size, roots, pairs) = (run.size, nodes(roots), twins(strings, BASE));
        let grown = trees::grow(&run.trees, DEPTH, &roots, &pairs);
        let mut out = Vec::with_capacity(grown.len() + (TREES - 1) * size);
        out.extend_from_slice(&grown);
        let (mut columns, mut choices) = (Secret::new(vec![0u8; BASE * size]), Secret::new(vec![0u8; size]));
        for b in 0..TREES {
            let mut nine = run.spread(b, &trees::leaves(&run.trees, DEPTH, b, &roots[b]), 0);
            columns[DEPTH * b * size..DEPTH * (b + 1) * size].copy_from_slice(&nine[..DEPTH * size]);
            if b == 0 {
                choices.copy_from_slice(&nine[DEPTH * size..]);
            } else {
                add(&mut nine[DEPTH * size..], &choices, 0xff);
                out.extend_from_slice(&nine[DEPTH * size..]);
            }
        }
        (Chooser { run, choices, columns }, out)
    }

    /// The one answer, and the first count transfers. The masks end here.
    fn answer(self, seed: &[u8], count: usize) -> (Picked, Vec<u8>) {
        let (weights, mut out) = (self.run.weights(seed), Vec::with_capacity(ANSWER));
        write_sums(&weigh(&self.choices, &weights), &mut out);
        for b in 0..TREES {
            write_sums(&weigh_bytes(&self.run, &self.columns, b, &weights, 0, &[0; 3]), &mut out);
        }
        let (mut choices, mut strings) = (Secret::new(vec![0u8; count]), Secret::new(vec![0u8; 32 * count]));
        for j in 0..count {
            choices[j] = self.choices[j / 8] >> (j % 8) & 1;
            self.run.string(&self.columns, j, &[], &mut strings[32 * j..32 * (j + 1)]);
        }
        ((choices, strings), out)
    }
}

impl Holder {
    /// Punctures the trees, tests them and takes the corrections.
    fn take(
        run: Run,
        message: &[u8],
        choices: &[u8],
        strings: &[u8],
        seed: [u8; SEED],
    ) -> Result<Holder, Abort> {
        let (size, cut) = (run.size, TREES * trees::message_bytes(DEPTH));
        let (held, failed) = trees::puncture(&run.trees, DEPTH, &message[..cut], choices, &nodes(strings));
        check(Abort::Transfer, failed == 0)?;
        let mut columns = Secret::new(vec![0u8; BASE * size]);
        for b in 0..TREES {
            let digit = held.digits[b];
            let mut nine = run.spread(b, &trees::turned_leaves(&run.trees, DEPTH, b, &held), digit);
            for i in 0..if b == 0 { 0 } else { DEPTH } {
                let correction = &message[cut + (b - 1) * size..cut + b * size];
                add(&mut nine[i * size..(i + 1) * size], correction, bit_mask(digit as u64, i) as u8);
            }
            columns[DEPTH * b * size..DEPTH * (b + 1) * size].copy_from_slice(&nine[..DEPTH * size]);
        }
        Ok(Holder {
            run,
            digits: Secret::new(held.digits.to_vec()),
            columns,
            seed: Secret::new(seed.to_vec()),
        })
    }

    /// Tests each column, and only then gives both strings of the first count transfers.
    fn test(self, answer: &[u8], count: usize) -> Result<Secret<Vec<u8>>, Abort> {
        let (weights, choices, mut off) = (self.run.weights(&self.seed), read_sums(answer), 0);
        for b in 0..TREES {
            let own = weigh_bytes(&self.run, &self.columns, b, &weights, self.digits[b], &choices);
            let sent = read_sums(&answer[SUMS * (b + 1)..]);
            off |= (own[0] ^ sent[0]) | (own[1] ^ sent[1]) | (own[2] ^ sent[2]);
        }
        check(Abort::Transfer, black_box(off) == 0)?;
        let mut out = Secret::new(vec![0u8; 64 * count]);
        for j in 0..count {
            self.run.string(&self.columns, j, &[], &mut out[64 * j..64 * j + 32]);
            self.run.string(&self.columns, j, &self.digits, &mut out[64 * j + 32..64 * (j + 1)]);
        }
        Ok(out)
    }
}

/// The string of base transfer t on five residues, six bytes each.
fn base_string(prefix: &Prefix, t: usize, value: &[Fp], out: &mut [u8]) {
    let mut seed = Zeroizing::new([0u8; 32]);
    for i in 0..6 * WIDE {
        seed[i] = (value[i / 6].value() >> (8 * (i % 6))) as u8;
    }
    prefix.squeeze(t as u64, &seed, out);
}

/// One end of a pair.
pub struct Pair {
    name: Digest,
    own: usize,
    partner: usize,
    grower: bool,
    count: usize,
    /// The next turn. A refusal sets it past the last one.
    next: usize,
    handed: Option<Handed>,
    /// The transfers on which this end punctures the trees of the next run.
    under: Option<Picked>,
    chooser: Option<Chooser>,
    holder: Option<Holder>,
    sending: Option<Secret<Vec<u8>>>,
    receiving: Option<Picked>,
}

fn due<T>(x: Option<T>) -> Result<T, Abort> {
    x.ok_or(Abort::State)
}

impl Pair {
    /// The end of party own toward partner, which wants count transfers for trees in each direction.
    pub fn new(sid: &Digest, own: usize, partner: usize, handed: Handed, count: usize) -> Pair {
        let (name, grower, handed) = (pair_name(sid, own, partner), grows(own, partner), Some(handed));
        let (under, chooser, holder, sending, receiving) = (None, None, None, None, None);
        Pair {
            name,
            own,
            partner,
            grower,
            count,
            next: 0,
            handed,
            under,
            chooser,
            holder,
            sending,
            receiving,
        }
    }

    /// Takes the partner's bytes of the turn before (none at turn 0) and gives its own. Turn 7 only reads. A refusal
    /// ends the pair and erases it.
    pub fn turn(&mut self, turn: usize, draws: &Draws, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(WIPE, {
            let out = self.step(turn, draws, incoming);
            if out.is_err() {
                (self.next, self.handed, self.under, self.chooser) = (usize::MAX, None, None, None);
                (self.holder, self.sending, self.receiving) = (None, None, None);
            }
            out
        })
    }

    fn step(&mut self, turn: usize, draws: &Draws, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        check(Abort::State, turn == self.next && turn < 8 && column_bytes(1, self.count) <= 8 * WORDS)?;
        self.next += 1;
        let size = if turn == 0 { 0 } else { bytes(turn - 1, !self.grower, self.count) };
        check(Abort::Form, incoming.len() == size)?;
        if self.grower != (turn % 2 == 1) {
            return Ok(Vec::new());
        }
        match turn {
            0 => self.choose(draws),
            1 => self.first(draws, incoming),
            2 | 5 => self.hold(1 + turn / 4, draws, incoming),
            3 => {
                let ((choices, strings), out) = due(self.chooser.take())?.answer(incoming, self.count + BASE);
                let (a, b) = (choices.split_at(self.count), strings.split_at(32 * self.count));
                self.receiving = Some((Secret::new(a.0.to_vec()), Secret::new(b.0.to_vec())));
                self.under = Some((Secret::new(a.1.to_vec()), Secret::new(b.1.to_vec())));
                Ok(out)
            }
            4 => {
                let strings = due(self.holder.take())?.test(incoming, self.count + BASE)?;
                self.sending = Some(Secret::new(strings[..64 * self.count].to_vec()));
                Ok(self.grow(2, draws, &strings[64 * self.count..]))
            }
            6 => {
                let (picked, out) = due(self.chooser.take())?.answer(incoming, self.count);
                self.receiving = Some(picked);
                Ok(out)
            }
            _ => {
                self.sending = Some(due(self.holder.take())?.test(incoming, self.count)?);
                Ok(Vec::new())
            }
        }
    }

    fn base(&self) -> Prefix {
        Prefix::new("glaze-lasting/base", &[&self.name])
    }

    /// Step 4 at the holder: bits b, the strings of z, and d = b - a.
    fn choose(&mut self, draws: &Draws) -> Result<Vec<u8>, Abort> {
        let (handed, prefix, mut bits) =
            (due(self.handed.take())?, self.base(), Zeroizing::new([0u8; BASE / 8]));
        check(Abort::State, handed.wide.len() == WIDE * BASE && handed.other.len() == BASE)?;
        draws.bytes("base-bit", self.partner, &mut bits[..]);
        let (mut choices, mut strings) = (Secret::new(vec![0u8; BASE]), Secret::new(vec![0u8; 32 * BASE]));
        let mut d = Secret::new(vec![Fp::ZERO; BASE]);
        for t in 0..BASE {
            choices[t] = bits[t / 8] >> (t % 8) & 1;
            d[t] = Fp::reduce(choices[t] as u64) - handed.other[t];
            base_string(&prefix, t, &handed.wide[WIDE * t..], &mut strings[32 * t..32 * (t + 1)]);
        }
        self.under = Some((choices, strings));
        Ok(write_values(&d))
    }

    /// Step 4 at the grower, and its first message of run 1. The residues d stay secret, and only their form shows.
    fn first(&mut self, draws: &Draws, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let (handed, prefix) = (due(self.handed.take())?, self.base());
        check(Abort::State, handed.wide.len() == WIDE * BASE && handed.other.len() == WIDE * BASE / 4)?;
        let (words, mut over) = (Secret::new(Vector::values(BASE).read_words(incoming)), 0);
        let (mut strings, mut value) = (Secret::new(vec![0u8; 64 * BASE]), Secret::new([Fp::ZERO; WIDE]));
        for t in 0..BASE {
            over |= (P - 1).wrapping_sub(words[t]) >> 63;
            let (d, key) = (Fp::reduce(words[t]), &handed.other[WIDE * (t / 4)..]);
            for i in 0..WIDE {
                value[i] = handed.wide[WIDE * t + i] - d * key[i];
            }
            base_string(&prefix, t, &value[..], &mut strings[64 * t..64 * t + 32]);
            for i in 0..WIDE {
                value[i] = value[i] + key[i];
            }
            base_string(&prefix, t, &value[..], &mut strings[64 * t + 32..64 * (t + 1)]);
        }
        check(Abort::Form, black_box(over) == 0)?;
        Ok(self.grow(1, draws, &strings))
    }

    fn grow(&mut self, run: usize, draws: &Draws, strings: &[u8]) -> Vec<u8> {
        let mut roots = Zeroizing::new([0u8; 32 * TREES]);
        draws.bytes("run-root", self.partner, &mut roots[..]);
        let run = Run::new(&self.name, self.own, self.partner, run, self.count);
        let (chooser, out) = Chooser::grow(run, &roots[..], strings);
        self.chooser = Some(chooser);
        out
    }

    /// The trees and corrections of a run. The seed leaves only after both.
    fn hold(&mut self, run: usize, draws: &Draws, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let ((choices, strings), mut seed) = (due(self.under.take())?, [0u8; SEED]);
        draws.bytes("run-seed", self.partner, &mut seed);
        let run = Run::new(&self.name, self.partner, self.own, run, self.count);
        self.holder = Some(Holder::take(run, incoming, &choices, &strings, ct::open(seed))?);
        Ok(seed.to_vec())
    }

    /// Both strings of the transfers that this end sends, once its run has ended here: after turn 4 at the holder, and
    /// after turn 7 at the grower. They are given once.
    pub fn sending(&mut self) -> Option<Secret<Vec<u8>>> {
        self.sending.take()
    }

    /// The choices and strings of the transfers that it receives, once it has answered. They are given once.
    pub fn receiving(&mut self) -> Option<Picked> {
        self.receiving.take()
    }
}
