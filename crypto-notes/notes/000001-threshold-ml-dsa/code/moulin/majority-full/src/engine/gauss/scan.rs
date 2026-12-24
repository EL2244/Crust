//! Draws from the Gauss algorithm of section 2.1 of the signing layer (specs/moulin-signing.md), 256 at a
//! time: 64 from each of four streams.
//!
//! A draw is a 16-byte integer x. Its upper 127 bits lie below tail_k exactly if x < 2 tail_k, and its lowest
//! bit gives the sign. The scan holds each bit of x for all draws in one row, and compares all draws with
//! each 2 tail_k digit by digit, in base 16. The digits of the table pick the addresses, and the draws enter
//! only and, or, xor and shifts by fixed counts, so time and memory paths do not depend on them.
//!
//! A row has one word for each stream. The loops on words run over whole rows that lie side by side in
//! memory, so that they become vector instructions.
use super::tables;
use crate::hash::Four;
use crate::secret::Secret;

type Row = [u64; 4];

/// Each draw is returned plus this number, which makes it a nine-bit number that is never negative.
pub const BIAS: u64 = 256;

/// Sizes in words: the 128 rows of bits, the rows of all 32 places of a digit for one v, and those for all v
/// from 0 to 16.
const BITS: usize = 128 * 4;
const PLACES: usize = 32 * 4;
const BELOW: usize = 17 * PLACES;

/// Where the row of a place begins among the rows for one v.
const fn place_at(place: usize) -> usize {
    64 * (place % 2) + 8 * (place / 2 % 8) + 4 * (place / 16)
}

/// The entries 2 tail_k, eight at a time, since the steps of one comparison depend on each other. Each group
/// of eight comes digit by digit, from the lowest up to the highest that is not 0 in its first and largest
/// entry. A digit v stands as the address of the row for v at its place. Entries of 0 fill the last group.
pub struct Table(Vec<Vec<[u64; 2]>>);

pub static WIDE: std::sync::LazyLock<Table> = std::sync::LazyLock::new(wide);

fn wide() -> Table {
    Table::new(&tables::WIDE)
}

/// The addresses for the digits at this place of four entries from number `first` on, 16 bits each.
fn addresses(c: &[u128], first: usize, place: usize) -> u64 {
    let mut word = 0;
    for i in 0..4 {
        let v = if first + i < c.len() { (2 * c[first + i]) >> (4 * place) & 15 } else { 0 };
        word += ((PLACES * v as usize + place_at(place)) as u64) << (16 * i);
    }
    word
}

impl Table {
    fn new(c: &[u128]) -> Self {
        let (mut eights, mut first) = (Vec::new(), 0);
        while first < c.len() {
            let (mut digits, mut place) = (Vec::new(), 0);
            while place < 32 && (2 * c[first]) >> (4 * place) != 0 {
                digits.push([addresses(c, first, place), addresses(c, first + 4, place)]);
                place += 1;
            }
            eights.push(digits);
            first += 8;
        }
        Self(eights)
    }
}

/// One step of a transposition. Where the indices of two words differ in the bit `GAP` alone, the bits of the
/// first whose positions have the bit `SHIFT` change places with the bits of the second whose positions lack
/// it.
#[inline(always)]
fn step<const GAP: usize, const SHIFT: u32, const COUNT: usize>(words: &mut [u64; COUNT]) {
    let low = u64::MAX / ((1 << SHIFT) + 1);
    for pair in 0..COUNT / 2 {
        let i = pair / GAP * 2 * GAP + pair % GAP;
        let (a, b) = (words[i], words[i + GAP]);
        // Pieces of 32 or 16 bits move by one blend each.
        if SHIFT >= 16 {
            words[i] = a & low | b << SHIFT & !low;
            words[i + GAP] = a >> SHIFT & low | b & !low;
        } else {
            let moved = (a >> SHIFT ^ b) & low;
            words[i] = a ^ moved << SHIFT;
            words[i + GAP] = b ^ moved;
        }
    }
}

/// Eight words from index `first` on, `GAP` apart.
#[inline(always)]
fn eight<const GAP: usize>(bits: &[u64; BITS], first: usize) -> [u64; 8] {
    let mut words = [0; 8];
    for i in 0..8 {
        words[i] = bits[first + GAP * i];
    }
    words
}

/// Writes words from index `first` on, `GAP` apart.
#[inline(always)]
fn put<const GAP: usize, const COUNT: usize>(bits: &mut [u64; BITS], first: usize, words: &[u64; COUNT]) {
    for i in 0..COUNT {
        bits[first + GAP * i] = words[i];
    }
}

/// The draws whose number formed by these two bits lies below v, for v from 0 to 4.
#[inline(always)]
fn two(low: u64, high: u64) -> [u64; 5] {
    [0, !(low | high), !high, !(low & high), u64::MAX]
}

/// Writes the draws whose digit formed by these four bits, low bit first, lies below v to the word `at` of
/// the rows for v, for v from 1 to 15.
#[inline(always)]
fn digit(below: &mut [u64; BELOW], at: usize, a: u64, b: u64, c: u64, d: u64) {
    let (low, high) = (two(a, b), two(c, d));
    for v in 1..16 {
        below[PLACES * v + at] = high[v / 4] | high[v / 4 + 1] & low[v % 4];
    }
}

/// The rows begin at a multiple of 32 bytes in memory, so that no row spans two cache lines.
#[repr(align(32))]
struct Room {
    /// The rows of bits, row i of the low words beside row i of the high words. After a scan the first 16
    /// rows hold the values drawn, four of 16 bits to a word: draw 16 f + i stands in field f of row i.
    bits: Secret<[u64; BITS]>,
    /// For each v from 0 to 16 and each place of a digit, the draws whose digit there lies below v.
    below: Secret<[u64; BELOW]>,
}

pub struct Scan {
    streams: Four,
    room: Box<Room>,
    at: usize,
}

impl Scan {
    pub fn new(streams: Four) -> Self {
        // Forms the table here, before any word of the streams is read.
        let _ = table!(WIDE, wide);
        let mut below = [0; BELOW];
        for at in 16 * PLACES..BELOW {
            below[at] = u64::MAX;
        }
        Self {
            streams,
            room: Box::new(Room { bits: Secret::new([0; BITS]), below: Secret::new(below) }),
            at: 64,
        }
    }

    /// The next draw of each stream, plus `BIAS`.
    #[inline(always)]
    pub fn next(&mut self) -> Row {
        if self.at == 64 {
            self.refill();
        }
        let (bits, at, field) = (&*self.room.bits, 4 * (self.at % 16), self.at / 16 % 4 * 16);
        let row = [
            bits[at] >> field & 511,
            bits[at + 1] >> field & 511,
            bits[at + 2] >> field & 511,
            bits[at + 3] >> field & 511,
        ];
        self.at += 1;
        row
    }

    #[inline(never)]
    fn refill(&mut self) {
        self.streams.words(&mut self.room.bits[..]);
        self.scan();
    }

    fn scan(&mut self) {
        let room = &mut *self.room;
        digits(&mut room.bits, &mut room.below);
        let size = sizes(table!(WIDE, wide), &room.below);
        values(&mut room.bits, &size);
        self.at = 0;
    }
}

/// Transposes the words of the draws into rows of bits, so that bit j of row i becomes bit i of row j in each
/// half, and fills the rows for v from 1 to 15. Of the rows of bits it keeps the first, which holds the
/// signs.
#[inline(never)]
fn digits(bits: &mut [u64; BITS], below: &mut [u64; BELOW]) {
    for x in 0..64 {
        let mut words = eight::<64>(bits, x);
        step::<4, 32, 8>(&mut words);
        step::<2, 16, 8>(&mut words);
        step::<1, 8, 8>(&mut words);
        put::<64, 8>(bits, x, &words);
    }
    for block in 0..8 {
        bytes(bits, below, block);
    }
}

/// The same within one byte of the words, which holds two digits.
#[inline(always)]
fn bytes(bits: &mut [u64; BITS], below: &mut [u64; BELOW], block: usize) {
    for x in 0..8 {
        let mut words = eight::<8>(bits, 64 * block + x);
        step::<4, 4, 8>(&mut words);
        step::<2, 2, 8>(&mut words);
        step::<1, 1, 8>(&mut words);
        digit(below, 8 * block + x, words[0], words[1], words[2], words[3]);
        digit(below, 8 * block + x + 64, words[4], words[5], words[6], words[7]);
        bits[64 * block + x] = words[0];
    }
}

#[inline(always)]
fn row(below: &[u64; BELOW], at: usize) -> Row {
    [below[at], below[at + 1], below[at + 2], below[at + 3]]
}

#[inline(always)]
fn and(a: Row, b: Row) -> Row {
    [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
}

#[inline(always)]
fn or(a: Row, b: Row) -> Row {
    [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
}

#[inline(always)]
fn xor(a: Row, b: Row) -> Row {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

/// The draws whose digits at the places of these eight entries give a number below each entry.
#[inline(always)]
fn below_eight(eight: &[[u64; 2]], below: &[u64; BELOW]) -> [Row; 8] {
    let mut less = [[0; 4]; 8];
    for place in 0..eight.len() {
        less = one_more(less, eight[place], below);
    }
    less
}

/// The same with one more digit above the others.
#[inline(always)]
fn one_more(mut less: [Row; 8], digits: [u64; 2], below: &[u64; BELOW]) -> [Row; 8] {
    for i in 0..8 {
        // The mask changes no address of the table. It lets the bounds checks on both rows be dropped.
        let at = (digits[i / 4] >> (16 * (i % 4))) as usize & (16 * PLACES - 4);
        less[i] = or(row(below, at), and(row(below, at + PLACES), less[i]));
    }
    less
}

/// For each place, the draws whose digits from this place on are all 0.
#[inline(always)]
fn ended(below: &[u64; BELOW]) -> [Row; 33] {
    let mut ended = [[u64::MAX; 4]; 33];
    for down in 0..32 {
        let place = 31 - down;
        ended[place] = and(ended[place + 1], row(below, PLACES + place_at(place)));
    }
    ended
}

/// Flips the bits from 3 on for these draws, for each bit whose power of 2 divides `last`.
#[inline(always)]
fn carried(size: &mut [Row; 8], last: usize, draws: Row) {
    for bit in 3..8 {
        if last % (1 << bit) == 0 {
            size[bit] = xor(size[bit], draws);
        }
    }
}

/// The bits of each draw's size, the count of Gauss, low bit first.
#[inline(never)]
fn sizes(table: &Table, below: &[u64; BELOW]) -> [Row; 8] {
    let ended = ended(below);
    // The entries tail_k decrease, so a draw of size n lies below the first n entries. Bit j of n is the
    // parity of the multiples of 2^j among those entries.
    let mut size = [[0; 4]; 8];
    for number in 0..table.0.len() {
        let less = below_eight(&table.0[number], below);
        let fourth = xor(less[3], less[7]);
        let second = xor(xor(less[1], less[5]), fourth);
        let first = xor(xor(xor(less[0], less[2]), xor(less[4], less[6])), second);
        let ended = ended[table.0[number].len()];
        size[0] = xor(size[0], and(first, ended));
        size[1] = xor(size[1], and(second, ended));
        size[2] = xor(size[2], and(fourth, ended));
        carried(&mut size, 8 * (number + 1), and(less[7], ended));
    }
    size
}

/// The nine bits of `BIAS` plus or minus each size of stream j. Minus the size is the size with its bits
/// flipped, plus one.
#[inline(always)]
fn signed(sign: u64, size: &[Row; 8], j: usize) -> [u64; 16] {
    let (mut words, mut carry) = ([0; 16], sign);
    for i in 0..8 {
        let flipped = size[i][j] ^ sign;
        words[i] = flipped ^ carry;
        carry &= flipped;
    }
    words[8] = !(sign ^ carry);
    words
}

/// Writes `BIAS` plus or minus each size to the first 16 rows, by the signs that the first row holds.
#[inline(never)]
fn values(bits: &mut [u64; BITS], size: &[Row; 8]) {
    for j in 0..4 {
        let mut words = signed(bits[j], size, j);
        step::<8, 8, 16>(&mut words);
        step::<4, 4, 16>(&mut words);
        step::<2, 2, 16>(&mut words);
        step::<1, 1, 16>(&mut words);
        put::<4, 16>(bits, j, &words);
    }
}
