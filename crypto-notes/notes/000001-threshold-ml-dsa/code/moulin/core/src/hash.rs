//! Keccak and the functions on it: Hash (SHA3-512), G (cSHAKE256), Prf (KMACXOF256) and SHAKE for FIPS 204, with
//! streams of uniform field elements. Each input is a label and a list of parts, encoded one to one.
use crate::field::Scalar;
use crate::labels::{self, PREFIX};
use crate::secret::Secret;

/// An output of Hash, such as a session's name or the digest of a transcript.
pub type Digest = [u8; 64];

/// The expression for each of 0 to 4, written out so that all places and turns are constants.
macro_rules! five {
    ($x:ident => $e:expr) => {
        five!($x => $e; 0 1 2 3 4)
    };
    ($x:ident => $e:expr; $($value:literal)*) => {
        [$({ let $x = $value; $e }),*]
    };
}

/// The rotation of each word in a round of Keccak-f[1600].
const TURNS: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The round constants, from the shift register of FIPS 202, Algorithm 5.
const CONSTANTS: [u64; 24] = {
    let (mut constants, mut register, mut i) = ([0; 24], 1u8, 0);
    while i < 7 * 24 {
        constants[i / 7] |= (register as u64 & 1) << ((1 << (i % 7)) - 1);
        (register, i) = ((register << 1) ^ ((register >> 7) * 0x71), i + 1);
    }
    constants
};

/// Row y of the next value of state l: the steps rho, pi and chi.
#[inline(always)]
fn row<const STATES: usize>(a: &[u64], d: &[u64; 5], next: &mut [u64], l: usize, y: usize) {
    let from = five!(x => (x + 3 * y) % 5 + 5 * x);
    let b = five!(x => (a[STATES * from[x] + l] ^ d[from[x] % 5]).rotate_left(TURNS[from[x]]));
    five!(x => next[STATES * (x + 5 * y) + l] = b[x] ^ !b[(x + 1) % 5] & b[(x + 2) % 5]);
}

/// The parity of column x of state l.
#[inline(always)]
fn column<const STATES: usize>(a: &[u64], l: usize, x: usize) -> u64 {
    let at = STATES * x + l;
    a[at] ^ a[at + 5 * STATES] ^ a[at + 10 * STATES] ^ a[at + 15 * STATES] ^ a[at + 20 * STATES]
}

/// One round on state l.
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

/// The bytes of stack that are overwritten after a permutation of one state and of four, since some words of a late
/// round give the input back: well above the frames of an optimized build, under 700 and 1,600 bytes on x86-64.
/// With no optimization they reach 12 KiB down, and debug assertions stand for that case.
#[cfg(not(lean))]
const ONE_STACK: usize = if cfg!(debug_assertions) { 16_384 } else { 1_024 };
#[cfg(not(lean))]
const FOUR_STACK: usize = if cfg!(debug_assertions) { 16_384 } else { 3_072 };

/// Keccak-f[1600] on several states side by side. Word (x, y) of state l stands at STATES (x + 5y) + l, so the loop
/// over the states compiles to vector instructions.
fn permute<const STATES: usize>(states: &mut [u64], between: &mut [u64]) {
    assert!(states.len() == 25 * STATES && between.len() == 25 * STATES);
    for i in 0..12 {
        round::<STATES>(states, between, CONSTANTS[2 * i]);
        round::<STATES>(between, states, CONSTANTS[2 * i + 1]);
    }
}

/// The eight bytes from this place on, low byte first.
#[inline(always)]
fn word_at(bytes: &[u8], from: usize) -> u64 {
    let mut word = [0; 8];
    word.copy_from_slice(&bytes[from..from + 8]);
    u64::from_le_bytes(word)
}

/// A sponge with rate bytes a block. Its state lies on the heap, so that a move leaves no copy, and is wiped on drop.
struct Sponge {
    state: Secret<Vec<u64>>,
    rate: usize,
    at: usize,
    /// The strings so far, while a test watches.
    #[cfg(any(test, feature = "testing"))]
    strings: Vec<Vec<u8>>,
}

impl Sponge {
    fn new(rate: usize) -> Self {
        Self {
            state: Secret::new(vec![0; 25]),
            rate,
            at: 0,
            #[cfg(any(test, feature = "testing"))]
            strings: Vec::new(),
        }
    }

    fn permute(&mut self) {
        ct::wiped!(ONE_STACK, {
            let mut between = Secret::new([0; 25]);
            permute::<1>(&mut self.state, &mut between[..]);
            self.at = 0;
        })
    }

    /// Takes in a word where one fits, else a byte, and gives the count of bytes.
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

    /// The parts from this one on, in a row.
    fn absorb_all(&mut self, parts: &[&[u8]], from: usize) {
        if from < parts.len() {
            self.absorb(parts[from]);
            self.absorb_all(parts, from + 1);
        }
    }

    /// encode_string of SP 800-185.
    fn string(&mut self, bytes: &[u8]) {
        #[cfg(any(test, feature = "testing"))]
        watch::string(&mut self.strings, bytes);
        self.absorb(&prefix(bytes.len()));
        self.absorb(bytes);
    }

    /// The parts from this one on, each by encode_string.
    fn strings(&mut self, parts: &[&[u8]], from: usize) {
        if from < parts.len() {
            self.string(parts[from]);
            self.strings(parts, from + 1);
        }
    }

    /// bytepad of SP 800-185 around these strings.
    fn block(&mut self, strings: &[&[u8]]) {
        self.absorb(&left_encode(self.rate as u64));
        self.strings(strings, 0);
        if self.at != 0 {
            self.permute();
        }
    }

    /// Copies the state to one lane of four.
    fn lay(&self, states: &mut [u64], lane: usize) {
        assert!(self.at == 136, "only unread streams of rate 136 can be joined");
        for i in 0..25 {
            states[4 * i + lane] = self.state[i];
        }
    }

    /// Pads with the bits that name the function, and turns to output.
    fn finish(mut self, domain: u8) -> Stream {
        self.state[self.at / 8] ^= (domain as u64) << (8 * (self.at % 8));
        self.state[self.rate / 8 - 1] ^= 0x80 << 56;
        #[cfg(any(test, feature = "testing"))]
        watch::finish(core::mem::take(&mut self.strings), &mut self.state);
        // The first read permutes.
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

/// What encode_string writes before a part of this many bytes.
fn prefix(length: usize) -> Vec<u8> {
    left_encode(8 * length as u64)
}

/// Room for the parts from this one on, so that a secret buffer does not grow.
fn room_for(parts: &[&[u8]], first: usize) -> usize {
    if first < parts.len() { parts[first].len() + 9 + room_for(parts, first + 1) } else { 0 }
}

/// Appends the parts from this one on.
fn append(out: &mut Secret<Vec<u8>>, parts: &[&[u8]], first: usize) {
    if first < parts.len() {
        out.extend_from_slice(&prefix(parts[first].len()));
        out.extend_from_slice(parts[first]);
        append(out, parts, first + 1);
    }
}

/// The parts, each by encode_string. No two lists of parts give the same bytes.
pub fn encode(parts: &[&[u8]]) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::with_capacity(room_for(parts, 0)));
    append(&mut out, parts, 0);
    out
}

/// The same on a list whose length varies. Such a list is freed unwiped, so it must hold no secret.
pub fn encode_owned(parts: &[Vec<u8>]) -> Secret<Vec<u8>> {
    let mut out = Secret::new(Vec::new());
    for i in 0..parts.len() {
        out.extend_from_slice(&prefix(parts[i].len()));
        out.extend_from_slice(&parts[i]);
    }
    out
}

/// Where a part lies in the bytes that encode gave.
#[derive(Clone, Copy, Debug)]
pub struct Span {
    start: usize,
    end: usize,
}

impl Span {
    /// The part, in the bytes that gave this span.
    pub fn of(self, bytes: &[u8]) -> &[u8] {
        &bytes[self.start..self.end]
    }
}

/// The number of at most 8 bytes, high byte first.
fn number(digits: &[u8]) -> u64 {
    let mut x = 0;
    for i in 0..digits.len() {
        x = x << 8 | digits[i] as u64;
    }
    x
}

/// The part whose prefix starts at this place. It refuses each length that encode would not write.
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

/// The places of the parts, or None if the bytes are no encoding or hold more than most parts.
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

/// The length of the encoding of parts of these lengths.
fn encoded_length(lengths: &[usize]) -> usize {
    let mut sum = 0;
    for i in 0..lengths.len() {
        sum += prefix(lengths[i]).len() + lengths[i];
    }
    sum
}

/// Zero just if these bytes stand at this place, with no branch on a byte.
fn differs(due: &[u8], bytes: &[u8], place: usize) -> u8 {
    let mut differ = 0;
    for i in 0..due.len() {
        differ |= due[i] ^ bytes[place + i];
    }
    differ
}

/// The places of the parts, if they have these lengths. It reads no byte as a length and tests all prefixes at once,
/// since a prefix of one form can lie on a secret part of another.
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

/// The places of the parts, if they are this many.
pub fn spans(bytes: &[u8], count: usize) -> Option<Vec<Span>> {
    let spans = spans_most(bytes, count)?;
    if spans.len() == count { Some(spans) } else { None }
}

/// The digest that a part holds, if it has 64 bytes.
pub fn digest(part: &[u8]) -> Option<Digest> {
    Digest::try_from(part).ok()
}

/// The whole label.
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

/// Hash(label, parts), which is SHA3-512.
pub fn hash(name: &str, parts: &[&[u8]]) -> Digest {
    sha3(&label(name), parts)
}

/// The same on a list whose length varies, which must hold no secret.
pub fn hash_owned(name: &str, parts: &[Vec<u8>]) -> Digest {
    let mut sponge = Sponge::new(72);
    sponge.string(&label(name));
    for i in 0..parts.len() {
        sponge.string(&parts[i]);
    }
    sponge.finish(0x06).bytes()
}

/// Adds a block of 136 bytes to one of four states.
#[inline(always)]
fn add_block(state: &mut [u64; 100], lane: usize, block: &[u8]) {
    for i in 0..17 {
        state[4 * i + lane] ^= word_at(block, 8 * i);
    }
}

/// The first 64 bytes of four sponges of SHAKE256 that take the blocks in turn.
fn lanes(bytes: &[u8], rounds: usize) -> Vec<u8> {
    ct::wiped!(2 * FOUR_STACK, {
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
    })
}

/// A faster hash of long public bytes: four sponges take the blocks in turn, and Hash joins their outputs with the rest.
pub fn hash_long(name: &str, bytes: &[u8]) -> Digest {
    let rounds = bytes.len() / (4 * 136);
    hash(name, &[&lanes(bytes, rounds), &bytes[4 * 136 * rounds..]])
}

/// Hash(label, parts) on parts that encode has joined.
pub fn hash_encoded(name: &str, encoded: &[u8]) -> Digest {
    let mut sponge = Sponge::new(72);
    sponge.string(&label(name));
    sponge.absorb(encoded);
    sponge.finish(0x06).bytes()
}

/// G(label, parts), which is cSHAKE256 with the label as customization.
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

/// The same on parts that the caller owns.
pub fn prf_owned(key: &[u8], name: &str, parts: &[Vec<u8>]) -> Stream {
    let mut sponge = Sponge::new(136);
    sponge.block(&[b"KMAC", &label(name)]);
    sponge.block(&[key]);
    for i in 0..parts.len() {
        sponge.string(&parts[i]);
    }
    sponge.absorb(&[0, 1]);
    sponge.finish(0x04)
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
    // right_encode(0) asks for output of any length.
    sponge.absorb(&[0, 1]);
    sponge
}

/// The stream of Prf, or of G with the key as its first part.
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

/// Four streams of G or Prf, squeezed side by side.
pub struct Four {
    /// The four states and the room between their rounds, from the place start on, which is aligned to 32 bytes.
    room: Secret<Vec<u64>>,
    start: usize,
    at: usize,
    /// The streams themselves, where a test chooses their bytes.
    #[cfg(any(test, feature = "testing"))]
    given: Vec<Stream>,
}

/// The first place of the room at a multiple of 32 bytes. It lies below 4.
fn aligned(room: &[u64]) -> usize {
    room.as_ptr().addr().wrapping_neg() % 32 / 8
}

/// The stream of a lane that nothing reads.
fn idle() -> Stream {
    shake(136, &[])
}

impl Four {
    /// Joins four unread streams.
    pub fn new(streams: [Stream; 4]) -> Self {
        #[cfg(any(test, feature = "testing"))]
        if streams.iter().any(|stream| stream.given.is_some()) {
            return Self::given(streams.into());
        }
        Self::join(&streams)
    }

    /// Joins at most four unread streams.
    pub fn of(streams: Vec<Stream>) -> Self {
        assert!(streams.len() <= 4, "the sponge has four lanes");
        #[cfg(any(test, feature = "testing"))]
        if streams.iter().any(|stream| stream.given.is_some()) {
            return Self::given(streams);
        }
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
        Self {
            room,
            start,
            at: 17,
            #[cfg(any(test, feature = "testing"))]
            given: Vec::new(),
        }
    }

    #[inline(never)]
    fn permute(&mut self) {
        ct::wiped!(FOUR_STACK, {
            self.at = 0;
            #[cfg(any(test, feature = "testing"))]
            if !self.given.is_empty() {
                (0..68).for_each(|i| self.room[i] = u64::from_le_bytes(self.given[i % 4].bytes()));
                return;
            }
            let (state, between) = self.room[self.start..self.start + 200].split_at_mut(100);
            permute::<4>(state, between);
        })
    }

    /// The next 8 bytes of each stream, as often as out has room for four words.
    pub fn words(&mut self, out: &mut [u64]) {
        let mut done = 0;
        while done < out.len() / 4 {
            done += self.part(out, done);
        }
    }

    /// Fills out from row done on with rows of one block, and gives their count.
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

/// Three blocks of a stream are 51 words, and three words hold four candidates of six bytes or eight of three.
const WORDS: usize = 51;

/// The bits that a candidate takes from the stream.
#[inline(always)]
fn width<F: Scalar>() -> usize {
    8 * ((F::BITS as usize + 7) / 8)
}

/// The candidate that starts at this bit of three words, which a zero word follows.
#[inline(always)]
fn word_from<F: Scalar>(own: &[u64; 4], at: usize) -> u64 {
    let x = own[at / 64] >> (at % 64) | own[at / 64 + 1] << 1 << (63 - at % 64);
    x & (u64::MAX >> (64 - F::BITS))
}

/// Keeps the candidates in three words that lie below the prime. They have the numbers from read on, and those from
/// room on are refused. It gives the new count of kept values.
#[inline(always)]
fn keep<F: Scalar>(own: &[u64; 4], read: usize, room: usize, kept: &mut [F], mut held: usize) -> usize {
    for i in 0..192 / width::<F>() {
        // A refused candidate stands at the next place until a later one writes over it.
        let x = word_from::<F>(own, i * width::<F>());
        kept[held] = F::residue(x);
        held += opened!((x.wrapping_sub(F::MODULUS) >> 63) as usize) & (read + i < room) as usize;
    }
    held
}

/// The values that one lane keeps from three blocks, and their count.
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

/// Adds the values to into, or takes them away.
#[inline(always)]
fn add<F: Scalar>(into: &mut [F], values: &[F], adds: bool) {
    assert!(into.len() == values.len());
    for i in 0..values.len() {
        into[i] = signed(into[i], values[i], adds);
    }
}

/// What a lane still owes. After its last words it owes nothing, so the values that it lacks count as 0.
fn owed(lacks: usize, last: bool) -> usize {
    if last { 0 } else { lacks }
}

/// count uniform values from each of up to four unread streams. Stream l adds its values to into from starts[l] on if
/// adds[l] holds, and else takes them away, as a zero-sharing needs. A stream reads a bounded number of candidates.
/// Timing shows which candidates were refused, which says nothing of the values kept.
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

/// The candidates that a draw of count values may read. The bound keeps a stream under a key of a corrupt party from
/// stalling an honest one. A uniform stream runs out of candidates with a chance under 2^-1000.
const fn words_for(count: usize) -> usize {
    (if count > 1 << 21 { 2 * count } else { 1 << 22 }) + 1_024
}

/// G(label, seed, hedge, count): fresh bytes from a seed. The hedge is a lasting secret of the party, or empty, and
/// the count tells the streams of one seed apart.
#[inline(always)]
pub fn seeded(new: &[u8], hedge: &[u8], calls: u64) -> Stream {
    cshake(labels::SEED, &[new, hedge, &calls.to_le_bytes()]).finish(0x04)
}

/// The number of at most 8 bytes, low byte first.
#[inline(always)]
fn integer<const BYTES: usize>(bytes: &[u8; BYTES]) -> u64 {
    let mut x = 0;
    for i in 0..BYTES {
        x |= (bytes[i] as u64) << (8 * i);
    }
    x
}

/// The output of a sponge.
pub struct Stream {
    sponge: Sponge,
    held: Secret<Vec<u8>>,
    at: usize,
    /// Bytes that a test gives in place of the sponge's.
    #[cfg(any(test, feature = "testing"))]
    given: Option<Box<std::vec::IntoIter<u8>>>,
}

impl Stream {
    fn new(sponge: Sponge, held: Secret<Vec<u8>>) -> Self {
        Self {
            sponge,
            at: held.len(),
            held,
            #[cfg(any(test, feature = "testing"))]
            given: None,
        }
    }

    fn refill(&mut self) {
        #[cfg(any(test, feature = "testing"))]
        if let Some(given) = &mut self.given {
            self.held.iter_mut().for_each(|byte| *byte = given.next().unwrap_or(0));
            self.at = 0;
            return;
        }
        self.sponge.permute();
        for i in 0..self.held.len() / 8 {
            self.held[8 * i..8 * i + 8].copy_from_slice(&self.sponge.state[i].to_le_bytes());
        }
        self.at = 0;
    }

    /// Fills out with the next bytes.
    pub fn fill(&mut self, out: &mut [u8]) {
        self.read(out);
    }

    fn read(&mut self, out: &mut [u8]) {
        let mut done = 0;
        while done < out.len() {
            done += self.part(out, done);
        }
    }

    /// Fills out from the place done on with bytes of one block, and gives their count.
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

    /// The next COUNT bytes.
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

    /// A uniform number below a modulus of this many bits, by rejection on BYTES bytes a candidate. If 1,026
    /// candidates are all refused, it gives the modulus itself, which the caller must refuse or read as 0.
    pub fn draw<const BYTES: usize>(&mut self, modulus: u64, bits: u32) -> u64 {
        let mut room = 1_026;
        self.draw_within::<BYTES>(modulus, bits, &mut room)
    }

    /// The same on at most room candidates, which it counts down.
    fn draw_within<const BYTES: usize>(&mut self, modulus: u64, bits: u32, room: &mut usize) -> u64 {
        while *room > 0 {
            *room -= 1;
            let bytes = self.bytes::<BYTES>();
            let x = integer(&bytes) & (u64::MAX >> (64 - bits));
            if opened!(x < modulus) {
                return x;
            }
        }
        modulus
    }

    /// A uniform field element: the low bits of three or six bytes, kept if they lie below the prime.
    fn value_within<F: Scalar>(&mut self, room: &mut usize) -> F {
        let x = match (F::BITS + 7) / 8 {
            3 => self.draw_within::<3>(F::MODULUS, F::BITS, room),
            6 => self.draw_within::<6>(F::MODULUS, F::BITS, room),
            _ => unreachable!("the fields have values of 23 and 44 bits"),
        };
        F::reduce(x)
    }

    /// The same with no bound on the candidates, as ExpandA of FIPS 204 draws.
    pub fn value<F: Scalar>(&mut self) -> F {
        let mut room = usize::MAX;
        self.value_within(&mut room)
    }

    /// count uniform field elements, under one bound for all.
    #[cfg(any(test, feature = "testing"))]
    pub fn values<F: Scalar>(&mut self, count: usize) -> Secret<Vec<F>> {
        let mut room = words_for(count);
        (0..count).map(|_| self.value_within(&mut room)).collect()
    }
}

#[cfg(any(test, feature = "testing"))]
impl Four {
    /// Joins streams of which at least one gives chosen bytes.
    fn given(mut given: Vec<Stream>) -> Self {
        given.resize_with(4, idle);
        Self { room: vec![0; 203].into(), start: 0, at: 17, given }
    }

    /// The call words on rows of four words.
    pub fn fill(&mut self, out: &mut [[u64; 4]]) {
        self.words(out.as_flattened_mut());
    }
}

#[cfg(any(test, feature = "testing"))]
impl Stream {
    /// A stream of these bytes and then of zeros, with which tests reach the edges of a sampler.
    pub fn given(bytes: Vec<u8>) -> Self {
        Self { given: Some(Box::new(bytes.into_iter())), ..Self::new(Sponge::new(136), vec![0; 136].into()) }
    }
}

/// The parts that encode gave, if they are COUNT.
#[cfg(any(test, feature = "testing"))]
pub fn decode<const COUNT: usize>(bytes: &[u8]) -> Option<[&[u8]; COUNT]> {
    let parts: Vec<&[u8]> = spans_most(bytes, COUNT)?.into_iter().map(|span| span.of(bytes)).collect();
    parts.try_into().ok()
}

#[cfg(any(test, feature = "testing"))]
pub mod watch;

#[cfg(test)]
mod tests;
