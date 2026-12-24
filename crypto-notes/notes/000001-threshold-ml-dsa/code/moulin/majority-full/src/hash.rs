//! The hash functions of the protocol, on injectively encoded inputs. Section 1 of specs/moulin-majority.md names
//! them Hash (SHA3-512), XOF (cSHAKE256) and PRF (KMACXOF256). This file implements them as hash, g and prf.
//! The file also provides SHAKE for FIPS 204 and streams of field elements drawn by rejection.
use core::cell::Cell;
use std::sync::{Arc, Mutex};

use crate::field::Scalar;
use crate::secret::Secret;
use crate::{End, Test, check};

/// A 64-byte value: a digest, a run identifier, a name or a nonce.
pub type Digest = [u8; 64];

/// Evaluates the expression for each of the numbers 0 to 4 and collects the results in an array, written out
/// so that all indices and rotations are constants.
macro_rules! five {
    ($x:ident => $e:expr) => {
        five!($x => $e; 0 1 2 3 4)
    };
    ($x:ident => $e:expr; $($value:literal)*) => {
        [$({ let $x = $value; $e }),*]
    };
}

/// The rotation of each lane in a round of Keccak-f\[1600\].
const TURNS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The round constants, from the shift register of Algorithm 5 of FIPS 202.
const CONSTANTS: [u64; 24] = {
    let (mut constants, mut register, mut i) = ([0; 24], 1u8, 0);
    while i < 7 * 24 {
        constants[i / 7] |= (register as u64 & 1) << ((1 << (i % 7)) - 1);
        (register, i) = ((register << 1) ^ ((register >> 7) * 0x71), i + 1);
    }
    constants
};

/// Computes row y of the next value of state l from the column sums `d`, by the theta, rho, pi and chi steps.
#[inline(always)]
fn row<const STATES: usize>(a: &[u64], d: &[u64; 5], next: &mut [u64], l: usize, y: usize) {
    let from = five!(x => (x + 3 * y) % 5 + 5 * x);
    let b = five!(x => (a[STATES * from[x] + l] ^ d[from[x] % 5]).rotate_left(TURNS[from[x]]));
    five!(x => next[STATES * (x + 5 * y) + l] = b[x] ^ !b[(x + 1) % 5] & b[(x + 2) % 5]);
}

/// The XOR of column x of state l, for the theta step.
#[inline(always)]
fn column<const STATES: usize>(a: &[u64], l: usize, x: usize) -> u64 {
    let at = STATES * x + l;
    a[at] ^ a[at + 5 * STATES] ^ a[at + 10 * STATES] ^ a[at + 15 * STATES] ^ a[at + 20 * STATES]
}

/// One round of Keccak-f\[1600\] on state l with this round constant.
#[inline(always)]
fn turn<const STATES: usize>(a: &[u64], next: &mut [u64], l: usize, constant: u64) {
    let c = five!(x => column::<STATES>(a, l, x));
    let d = five!(x => c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
    five!(y => row::<STATES>(a, &d, next, l, y));
    next[l] ^= constant;
}

#[inline(always)]
fn round<const STATES: usize>(a: &[u64], next: &mut [u64], constant: u64) {
    for l in 0..STATES {
        turn::<STATES>(a, next, l, constant);
    }
}

/// Keccak-f\[1600\] of FIPS 202 on several states side by side. Lane (x, y) of state l lies at place
/// `STATES * (x + 5y) + l`, so that the loop over the states can use vector instructions. The rounds alternate between `states`
/// and `between`, so each round writes to the other buffer.
fn permute<const STATES: usize>(states: &mut [u64], between: &mut [u64]) {
    assert!(states.len() == 25 * STATES && between.len() == 25 * STATES);
    for i in 0..12 {
        round::<STATES>(states, between, CONSTANTS[2 * i]);
        round::<STATES>(between, states, CONSTANTS[2 * i + 1]);
    }
}

/// The eight bytes from this position on as a little-endian word.
#[inline(always)]
fn word_at(bytes: &[u8], from: usize) -> u64 {
    let mut word = [0; 8];
    word.copy_from_slice(&bytes[from..from + 8]);
    u64::from_le_bytes(word)
}

/// A Keccak sponge with this rate in bytes. Its state lies on the heap and is wiped on drop, so that a sponge
/// that moves leaves no copy behind.
struct Sponge {
    state: Secret<Vec<u64>>,
    rate: usize,
    at: usize,
}

impl Sponge {
    fn new(rate: usize) -> Self {
        Self { state: Secret::new(vec![0; 25]), rate, at: 0 }
    }

    fn permute(&mut self) {
        let mut between = Secret::new([0; 25]);
        permute::<1>(&mut self.state, &mut between[..]);
        self.at = 0;
    }

    /// Absorbs a word at this position if the sponge's position is word-aligned and eight bytes remain, and
    /// else one byte. Returns the number of bytes absorbed.
    #[inline(always)]
    fn take(&mut self, bytes: &[u8], from: usize) -> usize {
        let count = if self.at % 8 == 0 && bytes.len() - from >= 8 { 8 } else { 1 };
        if count == 8 {
            self.state[self.at / 8] ^= word_at(bytes, from);
        } else {
            self.state[self.at / 8] ^= (bytes[from] as u64) << (8 * (self.at % 8));
        }
        self.at += count;
        if self.at == self.rate {
            self.permute();
        }
        count
    }

    fn absorb(&mut self, bytes: &[u8]) {
        let mut from = 0;
        while from < bytes.len() {
            from += self.take(bytes, from);
        }
    }

    /// Absorbs the parts from index `from` on, one after another.
    fn absorb_all(&mut self, parts: &[&[u8]], from: usize) {
        if from < parts.len() {
            self.absorb(parts[from]);
            self.absorb_all(parts, from + 1);
        }
    }

    /// Absorbs the bytes by encode_string of SP 800-185.
    fn string(&mut self, bytes: &[u8]) {
        self.absorb(&prefix(bytes.len()));
        self.absorb(bytes);
    }

    /// Absorbs the parts from index `from` on, each by encode_string.
    fn strings(&mut self, parts: &[&[u8]], from: usize) {
        if from < parts.len() {
            self.string(parts[from]);
            self.strings(parts, from + 1);
        }
    }

    /// Absorbs these strings under bytepad of SP 800-185, with the rate as width.
    fn block(&mut self, strings: &[&[u8]]) {
        self.absorb(&left_encode(self.rate as u64));
        self.strings(strings, 0);
        if self.at != 0 {
            self.permute();
        }
    }

    /// Writes the state to one of four interleaved lanes. Only an unread stream of rate 136 can be joined.
    fn lay(&self, states: &mut [u64], lane: usize) {
        assert!(self.at == 136, "only unread streams of rate 136 can be joined");
        for i in 0..25 {
            states[4 * i + lane] = self.state[i];
        }
    }

    /// Pads the input with the domain bits of the function and the final bit, and turns the sponge into an
    /// output stream.
    fn finish(mut self, domain: u8) -> Stream {
        self.state[self.at / 8] ^= (domain as u64) << (8 * (self.at % 8));
        self.state[self.rate / 8 - 1] ^= 0x80 << 56;
        // The position stays at the end of the block until the first output is read, so the first read
        // permutes.
        self.at = self.rate;
        let held = Secret::new(vec![0; self.rate]);
        Stream::new(self, held)
    }
}

/// left_encode of SP 800-185.
fn left_encode(x: u64) -> Vec<u8> {
    let skip = (x.leading_zeros() as usize / 8).min(7);
    let mut out = Vec::with_capacity(9);
    out.push(8 - skip as u8);
    out.extend_from_slice(&x.to_be_bytes()[skip..]);
    out
}

/// The prefix that encode_string writes before a part of this many bytes.
fn prefix(length: usize) -> Vec<u8> {
    left_encode(8 * length as u64)
}

/// The capacity for the parts from this index on, each with its longest prefix of 9 bytes.
fn room(parts: &[&[u8]], first: usize) -> usize {
    if first < parts.len() { parts[first].len() + 9 + room(parts, first + 1) } else { 0 }
}

/// Appends the parts from this index on, each by encode_string.
fn append(out: &mut Secret<Vec<u8>>, parts: &[&[u8]], first: usize) {
    if first < parts.len() {
        out.extend_from_slice(&prefix(parts[first].len()));
        out.extend_from_slice(parts[first]);
        append(out, parts, first + 1);
    }
}

/// Encodes parts, each by encode_string. This is the injective encoding of a task, a signing request, a
/// stored share and a report.
pub fn encode(parts: &[&[u8]]) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::with_capacity(room(parts, 0)));
    append(&mut out, parts, 0);
    out
}

/// The same on a list of parts of varying length. Such a list is freed without wiping, so it must hold no
/// secret.
pub fn encode_owned(parts: &[Vec<u8>]) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::new());
    for i in 0..parts.len() {
        out.extend_from_slice(&prefix(parts[i].len()));
        out.extend_from_slice(&parts[i]);
    }
    out
}

/// Where a part lies in the bytes that `encode` gave.
#[derive(Clone, Copy, Debug)]
pub struct Span {
    start: usize,
    end: usize,
}

impl Span {
    /// The part, within the bytes that gave this span.
    pub fn of(self, bytes: &[u8]) -> &[u8] {
        &bytes[self.start..self.end]
    }
}

/// The number of at most 8 bytes, big-endian.
fn number(digits: &[u8]) -> u64 {
    let mut x = 0;
    for i in 0..digits.len() {
        x = x << 8 | digits[i] as u64;
    }
    x
}

/// The part whose prefix starts at this position, if the prefix is the canonical encoding of a whole number
/// of bytes and the part lies within the bytes.
fn part_at(bytes: &[u8], place: usize) -> Option<Span> {
    let width = bytes[place] as usize;
    if width > 8 || width > bytes.len() - place - 1 {
        return None;
    }
    let start = place + 1 + width;
    let digits = &bytes[place + 1..start];
    let bits = number(digits);
    if bits % 8 != 0 || left_encode(bits)[1..] != *digits || bits / 8 > (bytes.len() - start) as u64 {
        return None;
    }
    Some(Span { start, end: start + (bits / 8) as usize })
}

/// The spans of the parts that `encode` gave, or `None` if the bytes are no such encoding or hold more than
/// `most` parts.
pub fn spans_most(bytes: &[u8], most: usize) -> Option<Vec<Span>> {
    let (mut spans, mut place) = (Vec::new(), 0);
    while place < bytes.len() {
        if spans.len() >= most {
            return None;
        }
        let span = part_at(bytes, place)?;
        spans.push(span);
        place = span.end;
    }
    Some(spans)
}

/// The length of parts of these lengths, each with its prefix.
fn encoded_length(lengths: &[usize]) -> usize {
    let mut sum = 0;
    for i in 0..lengths.len() {
        sum += prefix(lengths[i]).len() + lengths[i];
    }
    sum
}

/// Zero exactly if these bytes stand at this position. It does not branch on any byte.
fn differs(due: &[u8], bytes: &[u8], place: usize) -> u8 {
    let mut differ = 0;
    for i in 0..due.len() {
        differ |= due[i] ^ bytes[place + i];
    }
    differ
}

/// The spans of the parts that `encode` gave, if the parts have these lengths. It reads no byte as a length
/// and tests all prefixes in one comparison that does not branch on the bytes, since where two forms have one
/// length, a prefix of one can lie on a secret part of the other.
pub fn spans_as(bytes: &[u8], lengths: &[usize]) -> Option<Vec<Span>> {
    if bytes.len() != encoded_length(lengths) {
        return None;
    }
    let (mut spans, mut place, mut differ) = (Vec::new(), 0, 0);
    for i in 0..lengths.len() {
        let due = prefix(lengths[i]);
        differ |= differs(&due, bytes, place);
        let start = place + due.len();
        place = start + lengths[i];
        spans.push(Span { start, end: place });
    }
    if core::hint::black_box(differ) == 0 { Some(spans) } else { None }
}

/// The spans of the parts that `encode` gave, if there are exactly `count` parts.
pub fn spans(bytes: &[u8], count: usize) -> Option<Vec<Span>> {
    let spans = spans_most(bytes, count)?;
    if spans.len() == count { Some(spans) } else { None }
}

/// The digest that a part holds, if it has 64 bytes.
pub fn digest(part: &[u8]) -> Option<Digest> {
    Digest::try_from(part).ok()
}

/// The prefix of every label.
const PREFIX: &[u8] = b"moulin-m/1/";

/// The label with the common prefix.
fn label(label: &str) -> Vec<u8> {
    let mut out = core::hint::black_box(PREFIX).to_vec();
    out.extend_from_slice(label.as_bytes());
    out
}

fn sha3(label: &[u8], parts: &[&[u8]]) -> Digest {
    let mut sponge = Sponge::new(72);
    sponge.string(label);
    sponge.strings(parts, 0);
    sponge.finish(0x06).bytes()
}

/// Hash(label, parts), which is SHA3-512 over the label and the parts, each by encode_string.
pub fn hash(name: &str, parts: &[&[u8]]) -> Digest {
    sha3(&label(name), parts)
}

/// Hash(label, parts) on a list of parts of varying length. Such a list is freed without wiping, so it must
/// hold no secret.
pub fn hash_owned(name: &str, parts: &[Vec<u8>]) -> Digest {
    let mut sponge = Sponge::new(72);
    sponge.string(&label(name));
    for i in 0..parts.len() {
        sponge.string(&parts[i]);
    }
    sponge.finish(0x06).bytes()
}

/// XORs a block of 136 bytes into one of four interleaved states.
#[inline(always)]
fn add_block(state: &mut [u64; 100], lane: usize, block: &[u8]) {
    for i in 0..17 {
        state[4 * i + lane] ^= word_at(block, 8 * i);
    }
}

/// The first 64 bytes of four SHAKE256 sponges, interleaved word by word. The sponges take the blocks of
/// these rounds in turn.
fn lanes(bytes: &[u8], rounds: usize) -> Vec<u8> {
    let (mut state, mut between) = ([0; 100], [0; 100]);
    for block in 0..4 * rounds {
        add_block(&mut state, block % 4, &bytes[136 * block..136 * block + 136]);
        if block % 4 == 3 {
            permute::<4>(&mut state, &mut between);
        }
    }
    for lane in 0..4 {
        state[lane] ^= 0x1f;
        state[64 + lane] ^= 0x80 << 56;
    }
    permute::<4>(&mut state, &mut between);
    let mut out = Vec::with_capacity(256);
    for i in 0..32 {
        out.extend_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// A hash of long public bytes, by which the coordinator compares messages. Four SHAKE256 sponges take the
/// blocks in turn, and Hash joins their outputs with the bytes that fill no round of four blocks.
pub fn hash_long(name: &str, bytes: &[u8]) -> Digest {
    let rounds = bytes.len() / (4 * 136);
    hash(name, &[&lanes(bytes, rounds), &bytes[4 * 136 * rounds..]])
}

/// Hash(label, parts) on parts that `encode` has joined, absorbed as they stand without parsing.
pub fn hash_encoded(name: &str, encoded: &[u8]) -> Digest {
    let mut sponge = Sponge::new(72);
    sponge.string(&label(name));
    sponge.absorb(encoded);
    sponge.finish(0x06).bytes()
}

/// G(label, parts), the XOF of the specification, which is cSHAKE256.
pub fn g(name: &str, parts: &[&[u8]]) -> Stream {
    cshake(name, parts).finish(0x04)
}

fn cshake(name: &str, parts: &[&[u8]]) -> Sponge {
    let mut sponge = Sponge::new(136);
    sponge.block(&[b"", &label(name)]);
    sponge.strings(parts, 0);
    sponge
}

/// Prf(key; label, parts), which is KMACXOF256.
pub fn prf(key: &[u8], name: &str, parts: &[&[u8]]) -> Stream {
    under(true, key, name, parts)
}

/// G(label, key, parts), whose first part is a secret key.
pub fn g_under(key: &[u8], name: &str, parts: &[&[u8]]) -> Stream {
    under(false, key, name, parts)
}

fn cshake_under(key: &[u8], name: &str, parts: &[&[u8]]) -> Sponge {
    let mut sponge = cshake(name, &[key]);
    sponge.strings(parts, 0);
    sponge
}

fn kmac(key: &[u8], name: &str, parts: &[&[u8]]) -> Sponge {
    let mut sponge = Sponge::new(136);
    sponge.block(&[b"KMAC", &label(name)]);
    sponge.block(&[key]);
    sponge.strings(parts, 0);
    // right_encode(0) asks for output of any length, as KMACXOF256 requires.
    sponge.absorb(&[0, 1]);
    sponge
}

/// The stream of Prf if `mac` holds, and else of G with the key as its first part.
fn under(mac: bool, key: &[u8], name: &str, parts: &[&[u8]]) -> Stream {
    keyed(mac, key, name, parts)
}

fn keyed(mac: bool, key: &[u8], name: &str, parts: &[&[u8]]) -> Stream {
    if mac { kmac(key, name, parts).finish(0x04) } else { cshake_under(key, name, parts).finish(0x04) }
}

/// SHAKE128 (rate 168) or SHAKE256 (rate 136) of the parts in a row, for FIPS 204.
pub fn shake(rate: usize, parts: &[&[u8]]) -> Stream {
    let mut sponge = Sponge::new(rate);
    sponge.absorb_all(parts, 0);
    sponge.finish(0x1f)
}

/// Four streams of G or Prf, squeezed side by side for speed. Its state is wiped as a sponge's is.
pub struct Four {
    /// The four states and the room between their rounds, from position `start` on. That position lies at a
    /// multiple of 32 bytes in memory, so that no row of the four states spans two cache lines.
    room: Secret<Vec<u64>>,
    start: usize,
    at: usize,
}

/// The first index of this room at a multiple of 32 bytes in memory, which is below 4.
fn aligned(room: &[u64]) -> usize {
    room.as_ptr().addr().wrapping_neg() % 32 / 8
}

/// The stream for a lane that nothing reads.
fn idle() -> Stream {
    shake(136, &[])
}

impl Four {
    /// Joins four streams of G or Prf from which nothing has been read.
    pub fn new(streams: [Stream; 4]) -> Self {
        Self::join(&streams)
    }

    /// The same on at most four streams. A lane with no stream runs SHAKE256 of no bytes.
    pub fn of(streams: Vec<Stream>) -> Self {
        assert!(streams.len() <= 4, "the sponge has four lanes");
        Self::join(&streams)
    }

    fn join(streams: &[Stream]) -> Self {
        let mut room = Secret::new(vec![0; 203]);
        let start = aligned(&room);
        for lane in 0..streams.len() {
            streams[lane].sponge.lay(&mut room[start..start + 100], lane);
        }
        for lane in streams.len()..4 {
            idle().sponge.lay(&mut room[start..start + 100], lane);
        }
        Self { room, start, at: 17 }
    }

    #[inline(never)]
    fn permute(&mut self) {
        self.at = 0;
        let (state, between) = self.room[self.start..self.start + 200].split_at_mut(100);
        permute::<4>(state, between);
    }

    /// Fills `out` with the next 8 bytes of each stream, one word of each stream per row, for as many rows of
    /// four words as `out` holds.
    pub fn words(&mut self, out: &mut [u64]) {
        let mut done = 0;
        while done < out.len() / 4 {
            done += self.part(out, done);
        }
    }

    /// Fills `out` from row `done` on with rows of one block, and returns their count.
    #[inline]
    fn part(&mut self, out: &mut [u64], done: usize) -> usize {
        if self.at == 17 {
            self.permute();
        }
        let (wanted, left, from) = (out.len() / 4 - done, 17 - self.at, self.start + 4 * self.at);
        let count = if wanted < left { wanted } else { left };
        out[4 * done..4 * (done + count)].copy_from_slice(&self.room[from..from + 4 * count]);
        self.at += count;
        count
    }
}

/// Three blocks of a stream are 51 words, and three words hold four samples of six bytes or eight of three.
const WORDS: usize = 51;

/// The bits of one sample for this field: its width rounded up to whole bytes.
#[inline(always)]
fn width<F: Scalar>() -> usize {
    8 * ((F::BITS as usize + 7) / 8)
}

/// The sample that starts at this bit of three words, masked to the field's width. A zero word follows the
/// three.
#[inline(always)]
fn word_from<F: Scalar>(own: &[u64; 4], at: usize) -> u64 {
    let x = own[at / 64] >> (at % 64) | own[at / 64 + 1] << 1 << (63 - at % 64);
    x & (u64::MAX >> (64 - F::BITS))
}

/// Appends to `kept` the samples in three words that lie below the modulus. These samples have the numbers
/// from `read` on, and those from `room` on are refused. Returns the new count of kept values.
#[inline(always)]
fn keep<F: Scalar>(own: &[u64; 4], read: usize, room: usize, kept: &mut [F], mut held: usize) -> usize {
    for i in 0..192 / width::<F>() {
        // A refused sample stays at the next position until a later sample overwrites it, so the writes do
        // not branch on the verdict.
        let x = word_from::<F>(own, i * width::<F>());
        kept[held] = F::residue(x);
        held += opened!((x.wrapping_sub(F::MODULUS) >> 63) as usize) & (read + i < room) as usize;
    }
    held
}

/// The values that the first samples of a lane keep over three blocks, from at most `room` samples. Returns
/// their count.
#[inline(always)]
fn kept_of<F: Scalar>(words: &[u64], lane: usize, room: usize, kept: &mut [F]) -> usize {
    let mut held = 0;
    for three in 0..WORDS / 3 {
        let at = 12 * three + lane;
        let own = [words[at], words[at + 4], words[at + 8], 0];
        held = keep(&own, three * (192 / width::<F>()), room, kept, held);
    }
    held
}

#[inline(always)]
fn signed<F: Scalar>(x: F, y: F, adds: bool) -> F {
    if adds { x + y } else { x - y }
}

/// Adds the values to `into`, position by position, or subtracts them.
#[inline(always)]
fn add<F: Scalar>(into: &mut [F], values: &[F], adds: bool) {
    assert!(into.len() == values.len());
    for i in 0..values.len() {
        into[i] = signed(into[i], values[i], adds);
    }
}

/// The draws that a lane still owes. After its last words it owes none, and it marks the draw as spent if it
/// still lacks a value.
fn owed(lacks: usize, last: bool) -> usize {
    if last && lacks > 0 {
        spend();
        return 0;
    }
    lacks
}

/// Draws `count` field elements from each of up to four unread streams of G or Prf, side by side, as
/// `Stream::value` draws them, but within the bound that Test::StreamLeft enforces: a spent stream adds
/// nothing more and leaves the mark that `unspent` reads. Stream l adds its values to `into` from position
/// `starts[l]` on if `adds[l]` holds, and else subtracts them. The time and the positions written show which
/// samples were refused, which says nothing of the values kept.
pub fn draws_into<F: Scalar>(
    streams: Vec<Stream>,
    count: usize,
    into: &mut [F],
    starts: &[usize],
    adds: &[bool],
) {
    let (lanes, mut room) = (streams.len(), words_for(count));
    let mut four = Four::of(streams);
    let (mut left, mut all) = (vec![count; lanes], lanes * count);
    let (mut words, mut kept) =
        (Secret::new(vec![0; 4 * WORDS]), Secret::new(vec![F::ZERO; 64 * WORDS / width::<F>()]));
    let (words, kept) = (&mut words[..], &mut kept[..]);
    while all > 0 {
        four.words(words);
        let last = room <= kept.len();
        for lane in 0..lanes {
            let (held, due) = (kept_of(words, lane, room, kept), left[lane]);
            let taken = if held < due { held } else { due };
            let from = starts[lane] + (count - due);
            add(&mut into[from..from + taken], &kept[..taken], adds[lane]);
            let rest = owed(due - taken, last);
            left[lane] = rest;
            all -= due - rest;
        }
        room = room.saturating_sub(kept.len());
    }
}

thread_local! {
    /// Whether a draw in the step that this thread runs has read all the samples it may and still lacked a
    /// value.
    static SPENT: Cell<bool> = const { Cell::new(false) };
}

/// Leaves the mark of a spent draw.
fn spend() {
    SPENT.set(true);
}

/// The number of samples that a draw of this many values may read.
const fn words_for(count: usize) -> usize {
    2 * count + 1_024
}

/// Fails Test::StreamLeft if a draw in this thread was spent, and clears the mark. A spent draw gives zeros,
/// so no message may leave and no key share may be stored past that mark.
pub fn unspent() -> Result<(), End> {
    if SPENT.take() { check(Test::StreamLeft, false) } else { Ok(()) }
}

/// The purposes of a fresh stream: coins of ML-KEM, the nonce of key generation and resharing, the nonce and
/// seeds of a batch, and the key of the wide masks. The nonce takes the count after that of the coins.
pub const FOR_KEM: u64 = 0;
pub const FOR_NONCE: u64 = 1;
pub const FOR_BATCH: u64 = 2;
pub const FOR_WIDE: u64 = 3;

/// The random source that a process receives at its start, with the host's hedge and the count of streams
/// drawn from it.
pub struct Source {
    pub read: Read,
    hedge: Secret<Vec<u8>>,
    pub calls: u64,
}

type Read = Box<dyn FnMut(&mut [u8]) + Send>;
pub type Random = Arc<Mutex<Source>>;

impl Source {
    pub fn hedged(read: impl FnMut(&mut [u8]) + Send + 'static, hedge: &[u8]) -> Random {
        clearing!(Arc::new(Mutex::new(Self { read: Box::new(read), hedge: hedge.to_vec().into(), calls: 0 })))
    }
}

/// G("source", new, hedge, count), where the count holds the purpose. It is inlined, so that `Stream::fresh`
/// holds no call of it that a fault could skip.
#[inline(always)]
fn seeded(new: &[u8], hedge: &[u8], calls: u64) -> Stream {
    cshake("source", &[new, hedge, &calls.to_le_bytes()]).finish(0x04)
}

/// The number of at most 8 bytes, little-endian.
#[inline(always)]
fn integer<const BYTES: usize>(bytes: &[u8; BYTES]) -> u64 {
    let mut x = 0;
    for i in 0..BYTES {
        x |= (bytes[i] as u64) << (8 * i);
    }
    x
}

/// The count for a draw of this purpose, which is the least one from `unused` on that is the purpose modulo
/// 4, and the count after it.
#[inline(always)]
fn counts(unused: u64, purpose: u64) -> (u64, u64) {
    let count = unused.wrapping_add(purpose.wrapping_sub(unused) % 4);
    (count, count.wrapping_add(1))
}

/// The output of a sponge, read as a stream of bytes.
pub struct Stream {
    sponge: Sponge,
    held: Secret<Vec<u8>>,
    at: usize,
}

impl Stream {
    /// G("source", new, hedge, count) on 64 new bytes of the source, which it reads once. The count is the
    /// least unused one that is the purpose modulo 4, so draws for two purposes never share a count, also
    /// across restarts. The step forms G itself, so that a call of the source which a fault skips still
    /// leaves secret bytes.
    pub fn fresh(random: &Random, purpose: u64) -> Self {
        let fresh = clearing!({
            let (mut source, mut new) =
                (random.lock().expect("the random source panicked earlier"), Secret::new(vec![0; 64]));
            (source.read)(&mut new);
            let (calls, next) = counts(source.calls, purpose);
            source.calls = next;
            seeded(&new, &source.hedge, calls)
        });
        fresh
    }

    fn new(sponge: Sponge, held: Secret<Vec<u8>>) -> Self {
        Self { sponge, at: held.len(), held }
    }

    fn refill(&mut self) {
        self.sponge.permute();
        for i in 0..self.held.len() / 8 {
            self.held[8 * i..8 * i + 8].copy_from_slice(&self.sponge.state[i].to_le_bytes());
        }
        self.at = 0;
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        self.read(out);
    }

    fn read(&mut self, out: &mut [u8]) {
        let mut done = 0;
        while done < out.len() {
            done += self.part(out, done);
        }
    }

    /// Fills `out` from position `done` on with bytes of one block, and returns their count.
    #[inline]
    fn part(&mut self, out: &mut [u8], done: usize) -> usize {
        if self.at == self.held.len() {
            self.refill();
        }
        let (wanted, left) = (out.len() - done, self.held.len() - self.at);
        let count = if wanted < left { wanted } else { left };
        out[done..done + count].copy_from_slice(&self.held[self.at..self.at + count]);
        self.at += count;
        count
    }

    #[inline]
    pub fn bytes<const COUNT: usize>(&mut self) -> [u8; COUNT] {
        let mut bytes = [0; COUNT];
        if self.held.len() - self.at >= COUNT {
            bytes.copy_from_slice(&self.held[self.at..self.at + COUNT]);
            self.at += COUNT;
        } else {
            self.fill(&mut bytes);
        }
        bytes
    }

    /// A value below a modulus of this many bits, from BYTES bytes a sample, within the bound that
    /// Test::StreamLeft enforces. The time shows how many samples were refused, which says nothing of the
    /// value kept.
    pub fn draw<const BYTES: usize>(&mut self, modulus: u64, bits: u32) -> u64 {
        let mut room = words_for(1);
        self.draw_within::<BYTES>(modulus, bits, &mut room)
    }

    /// The same on at most `room` samples, from which it subtracts those it reads. If all are refused, it
    /// marks the draw as spent and returns 0.
    fn draw_within<const BYTES: usize>(&mut self, modulus: u64, bits: u32, room: &mut usize) -> u64 {
        while *room > 0 {
            *room -= 1;
            let bytes = self.bytes::<BYTES>();
            let x = integer(&bytes) & (u64::MAX >> (64 - bits));
            if x < modulus {
                return x;
            }
        }
        spend();
        0
    }

    /// A field element drawn by rejection: ceil(w/8) bytes a sample, of which it keeps the low w bits if they
    /// lie below the modulus.
    fn value_within<F: Scalar>(&mut self, room: &mut usize) -> F {
        let x = match (F::BITS + 7) / 8 {
            3 => self.draw_within::<3>(F::MODULUS, F::BITS, room),
            6 => self.draw_within::<6>(F::MODULUS, F::BITS, room),
            _ => unreachable!("the fields have values of 23 and 44 bits"),
        };
        F::reduce(x)
    }

    /// Such a draw with no bound on its samples, as FIPS 204's ExpandA makes it.
    pub fn value<F: Scalar>(&mut self) -> F {
        let mut room = usize::MAX;
        self.value_within(&mut room)
    }
}
