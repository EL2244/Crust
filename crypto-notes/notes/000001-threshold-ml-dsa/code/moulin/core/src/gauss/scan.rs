//! Draws from a table of the discrete Gaussian, 256 at a time: 64 from each of four streams.
//!
//! A draw is an integer x of 16 bytes. Its size is the number of entries c_k above x >> 1, and its sign is x's low
//! bit. The scan holds each bit of x for all draws in one row, and compares all draws with each 2 c_k digit by digit, in
//! base 16. The table's digits choose addresses, and the draws enter only and, or, xor and fixed shifts, so neither
//! time nor addresses follow a draw. A row has one word for each stream, and loops over rows compile to vectors.
#[cfg(not(lean))]
use std::sync::LazyLock;

use super::tables;
use crate::hash::Four;
use crate::secret::Secret;

type Row = [u64; 4];

/// A draw is given as its value plus this number, as a nine-bit number.
pub const BIAS: u64 = 256;

/// The words of the 128 rows of bits, of the rows of all 32 places of a digit for one value, and of those for all.
const BITS: usize = 128 * 4;
const PLACES: usize = 32 * 4;
const BELOW: usize = 17 * PLACES;

/// Where the row of a place begins among the rows for one value.
const fn place_at(place: usize) -> usize {
    64 * (place % 2) + 8 * (place / 2 % 8) + 4 * (place / 16)
}

/// The entries 2 c_k eight at a time, digit by digit from the lowest. A digit stands as the address of its row,
/// and zeros fill the last eight. Eight comparisons side by side hide the latency of each.
pub struct Table(Vec<Vec<[u64; 2]>>);

/// The table of the wide Gaussian, formed at its first use.
#[cfg(not(lean))]
pub static WIDE: LazyLock<Table> = LazyLock::new(wide);

fn wide() -> Table {
    Table::new(&tables::WIDE)
}

/// The addresses for the digits at this place of four entries.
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

/// One step of a transposition. Where the numbers of two words differ in the bit GAP alone, the bits of the first whose
/// numbers have the bit SHIFT change places with the bits of the second whose numbers lack it.
#[inline(always)]
fn step<const GAP: usize, const SHIFT: u32, const COUNT: usize>(words: &mut [u64; COUNT]) {
    let low = u64::MAX / ((1 << SHIFT) + 1);
    for pair in 0..COUNT / 2 {
        let i = pair / GAP * 2 * GAP + pair % GAP;
        let (a, b) = (words[i], words[i + GAP]);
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

/// Eight words, GAP apart.
#[inline(always)]
fn eight<const GAP: usize>(bits: &[u64; BITS], first: usize) -> [u64; 8] {
    let mut words = [0; 8];
    for i in 0..8 {
        words[i] = bits[first + GAP * i];
    }
    words
}

/// Writes words, GAP apart.
#[inline(always)]
fn put<const GAP: usize, const COUNT: usize>(bits: &mut [u64; BITS], first: usize, words: &[u64; COUNT]) {
    for i in 0..COUNT {
        bits[first + GAP * i] = words[i];
    }
}

/// The draws whose number of these two bits lies below v, for v from 0 to 4.
#[inline(always)]
fn two(low: u64, high: u64) -> [u64; 5] {
    [0, !(low | high), !high, !(low & high), u64::MAX]
}

/// Writes the draws whose digit lies below v, for v from 1 to 15.
#[inline(always)]
fn digit(below: &mut [u64; BELOW], at: usize, a: u64, b: u64, c: u64, d: u64) {
    let (low, high) = (two(a, b), two(c, d));
    for v in 1..16 {
        below[PLACES * v + at] = high[v / 4] | high[v / 4 + 1] & low[v % 4];
    }
}

/// The rows, aligned so that none spans two lines of the cache.
#[repr(align(32))]
struct Room {
    /// The rows of bits. After a scan the first 16 rows hold the values, four to a word: draw 16 f + i is field f of row i.
    bits: Secret<[u64; BITS]>,
    /// For each value from 0 to 16 and each place, the draws whose digit there lies below it.
    below: Secret<[u64; BELOW]>,
}

/// A scan on the table of the wide Gaussian.
pub struct Scan {
    streams: Four,
    room: Box<Room>,
    at: usize,
}

impl Scan {
    /// A scan on four unread streams.
    pub fn new(streams: Four) -> Self {
        // The table is formed before any word of the streams is read.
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

    /// The next draw of each stream, plus BIAS.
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

    /// The draws that these integers give, for tests.
    #[cfg(test)]
    pub fn on(&mut self, integers: &[u128]) -> Vec<i128> {
        let word =
            |i: usize, j: usize, half: usize| integers.get(4 * i + j).map_or(0, |x| x >> (64 * half)) as u64;
        for (i, j, half) in (0..512).map(|n| (n / 8, n % 4, n / 4 % 2)) {
            self.room.bits[8 * i + 4 * half + j] = word(i, j, half);
        }
        self.scan();
        (0..64).flat_map(|_| self.next()).take(integers.len()).map(|x| x as i128 - BIAS as i128).collect()
    }
}

/// Turns the words of the draws into rows of bits, and fills the rows of digits. Of the rows of bits it keeps the
/// first, which holds the signs.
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

/// The draws whose digits at the places of eight entries give a number below each entry.
#[inline(always)]
fn below_eight(eight: &[[u64; 2]], below: &[u64; BELOW]) -> [Row; 8] {
    let mut less = [[0; 4]; 8];
    for place in 0..eight.len() {
        less = one_more(less, eight[place], below);
    }
    less
}

/// The same with one more digit above.
#[inline(always)]
fn one_more(mut less: [Row; 8], digits: [u64; 2], below: &[u64; BELOW]) -> [Row; 8] {
    for i in 0..8 {
        // The mask changes no address. It shows the compiler that both rows lie in the room.
        let at = (digits[i / 4] >> (16 * (i % 4))) as usize & (16 * PLACES - 4);
        less[i] = or(row(below, at), and(row(below, at + PLACES), less[i]));
    }
    less
}

/// For each place, the draws whose digits from that place on are all 0.
#[inline(always)]
fn ended(below: &[u64; BELOW]) -> [Row; 33] {
    let mut ended = [[u64::MAX; 4]; 33];
    for down in 0..32 {
        let place = 31 - down;
        ended[place] = and(ended[place + 1], row(below, PLACES + place_at(place)));
    }
    ended
}

/// Flips the bits from 3 on for these draws, as far as 2 to the number of the bit divides last.
#[inline(always)]
fn carried(size: &mut [Row; 8], last: usize, draws: Row) {
    for bit in 3..8 {
        if last % (1 << bit) == 0 {
            size[bit] = xor(size[bit], draws);
        }
    }
}

/// The bits of each draw's size, low bit first.
#[inline(never)]
fn sizes(table: &Table, below: &[u64; BELOW]) -> [Row; 8] {
    let ended = ended(below);
    // The c_k fall, so a draw of size n lies below the first n. Bit j of n is the parity of the multiples of 2^j there.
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

/// The nine bits of BIAS plus or minus each size of stream j. Minus the size is its complement plus one.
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

/// Writes BIAS plus or minus each size to the first 16 rows.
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

/// The table of the narrow Gaussian, formed at its first use.
#[cfg(not(lean))]
pub static SMALL: LazyLock<Table> = LazyLock::new(small);

fn small() -> Table {
    Table::new(&tables::SMALL)
}

/// A scan on the table of the narrow Gaussian. It repeats Scan with the other table, so that neither holds a borrow.
pub struct SmallScan {
    streams: Four,
    room: Box<Room>,
    at: usize,
}

impl SmallScan {
    /// A scan on four unread streams.
    pub fn new(streams: Four) -> Self {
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

    /// The next draw of each stream, plus BIAS.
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
        let room = &mut *self.room;
        digits(&mut room.bits, &mut room.below);
        let size = sizes(table!(SMALL, small), &room.below);
        values(&mut room.bits, &size);
        self.at = 0;
    }
}
