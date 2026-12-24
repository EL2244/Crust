//! Samples as commitments: Commit, counters, tags and keys, the column test and joined digits.
use crate::draws::Draws;
use crate::field::K;
use crate::inner::{Part, Vectors, inner};
use crate::params::{CHUNK, COLUMNS, DITHER, LARGEST, MARGIN, SHIFTS, STEP, STRIDE};
use crate::wide::{Modulus, reduce};
use crate::zq::{Sum, Zq};
use core::hint::black_box;
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;

/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 12;

/// What lasts at a prover toward one verifier.
pub struct Toward {
    /// The 20 long tags in a row.
    pub long: Secret<Vec<i32>>,
    /// The joined tags on the own share of sk.
    pub joined: Secret<Vec<Zq>>,
}

/// What lasts at a verifier on one prover.
pub struct On {
    /// The 20 digits.
    pub digits: Secret<Vec<i32>>,
    /// The 20 long keys in a row.
    pub long: Secret<Vec<i32>>,
    /// The joined keys on the prover's share of sk.
    pub joined: Secret<Vec<Zq>>,
}

/// Samples, and the rests rs that their sender keeps. A sample stays secret until it leaves.
pub struct Sent {
    /// The samples.
    pub samples: Secret<Vec<I192>>,
    /// The rests.
    pub rests: Secret<Vec<I192>>,
}

/// The number that both ends read for a sample.
fn centre<M: Modulus>(sample: I192) -> I192 {
    sample.shl(M::CUT).add(I192::pow2(M::CUT - 1))
}

/// Commit, on [os] at the places, the values and one noise for each.
pub fn commit<M: Modulus>(own: &[I192], values: &[M], noise: &[I192]) -> Sent {
    ct::wiped!(WIPE, {
        let zeros = || Secret::new(vec![I192::ZERO; values.len()]);
        let mut out = Sent { samples: zeros(), rests: zeros() };
        for v in 0..values.len() {
            let whole = reduce(own[v].add(values[v].lifted()).add(noise[v]));
            out.samples[v] = whole.shr(M::CUT);
            out.rests[v] = whole.sub(centre::<M>(out.samples[v]));
        }
        out
    })
}

/// Bytes of count samples.
pub fn bytes<M: Modulus>(count: usize) -> usize {
    (count * M::BITS as usize).div_ceil(8)
}

/// The bits of word w of a sample.
fn width<M: Modulus>(w: u32) -> u32 {
    if M::BITS - 64 * w < 64 { M::BITS - 64 * w } else { 64 }
}

/// Appends samples, packed as one list.
pub fn pack<M: Modulus>(samples: &[I192], out: &mut Vec<u8>) {
    out.reserve(bytes::<M>(samples.len()));
    let (mut held, mut bits) = (0u128, 0);
    for v in 0..samples.len() {
        for w in 0..M::BITS.div_ceil(64) {
            held |= (samples[v].0[w as usize] as u128) << bits;
            bits += width::<M>(w);
            if bits >= 64 {
                out.extend_from_slice(&(held as u64).to_le_bytes());
                (held, bits) = (held >> 64, bits - 64);
            }
        }
    }
    out.extend_from_slice(&held.to_le_bytes()[..bits.div_ceil(8) as usize]);
}

/// Reads count samples from exactly these bytes, with unused bits zero.
pub fn unpack<M: Modulus>(bytes: &[u8], count: usize) -> Option<Vec<I192>> {
    if bytes.len() != self::bytes::<M>(count) {
        return None;
    }
    let (mut out, mut held, mut bits, mut at) = (vec![I192::ZERO; count], 0u128, 0, 0);
    for v in 0..count {
        for w in 0..M::BITS.div_ceil(64) {
            let size = width::<M>(w);
            while bits < size {
                held |= (bytes[at] as u128) << bits;
                (bits, at) = (bits + 8, at + 1);
            }
            out[v].0[w as usize] = (held & ((1 << size) - 1)) as u64;
            (held, bits) = (held >> size, bits - size);
        }
    }
    if held == 0 { Some(out) } else { None }
}

/// Tags or keys: that of place v in column c stands at c count + v.
pub struct Table<M: Modulus> {
    /// Places.
    pub count: usize,
    /// The values.
    pub data: Secret<Vec<M>>,
}

/// The counters for count places, by column and then by chunk.
pub struct Counters(pub Vec<u8>);

impl Counters {
    /// Appends the one form in bytes: a counter is so many ones and then a zero, and zeros fill the last byte.
    pub fn write(&self, out: &mut Vec<u8>) {
        let (first, mut at) = (out.len(), 0);
        for x in 0..self.0.len() {
            let end = at + self.0[x] as usize;
            out.resize(first + end / 8 + 1, 0);
            for bit in at..end {
                out[first + bit / 8] |= 1 << (bit % 8);
            }
            at = end + 1;
        }
    }

    /// Reads the counters for count places from exactly these bytes.
    pub fn read(bytes: &[u8], count: usize) -> Option<Counters> {
        let (all, mut at) = (COLUMNS * count.div_ceil(CHUNK), 0);
        let mut out = Vec::with_capacity(all);
        for _ in 0..all {
            let from = at;
            while at < 8 * bytes.len() && bytes[at / 8] >> (at % 8) & 1 == 1 {
                at += 1;
            }
            if at == 8 * bytes.len() || at - from >= SHIFTS {
                return None;
            }
            out.push((at - from) as u8);
            at += 1;
        }
        let filled = at % 8 == 0 || bytes[at / 8] >> (at % 8) == 0;
        if at.div_ceil(8) == bytes.len() && filled { Some(Counters(out)) } else { None }
    }
}

/// The shift that a counter names.
fn shift<M: Modulus>(counter: u8) -> I192 {
    M::CELL.shr(SHIFTS.ilog2()).mul_u64((STRIDE * counter as usize % SHIFTS) as u64)
}

/// A rest by ce_p after a shift, and the mask that tells whether it has passed into the next cell.
fn moved<M: Modulus>(rest: I192, by: I192) -> (I192, u64) {
    let sum = rest.add(by);
    let over = sum.sub(M::CELL);
    let within = black_box(over.sign());
    (I192::select(within, sum, over), !within)
}

/// The least counter at which all these rests keep their margins. Only the verdict on each counter opens.
fn least<M: Modulus>(rests: &[I192], margins: &[I192]) -> u8 {
    let mut counter = 0;
    // A chunk bars fewer than all shifts, so the last one needs no test.
    while (counter as usize) < SHIFTS - 1 {
        let (by, mut barred) = (shift::<M>(counter), 0);
        for v in 0..rests.len() {
            let at = moved::<M>(rests[v], by).0;
            barred |= at.sub(margins[v]).sign() | !at.add(margins[v]).sub(M::CELL).sign();
        }
        if ct::open(black_box(barred)) == 0 {
            break;
        }
        counter += 1;
    }
    counter
}

/// Counters and tags in one column, on the numbers [lt] + dt and the margins.
fn column<M: Modulus>(numbers: &mut [I192], margins: &[I192], counters: &mut Vec<u8>, tags: &mut [M]) {
    for v in 0..numbers.len() {
        (tags[v], numbers[v]) = M::split(reduce(numbers[v]));
    }
    for x in 0..numbers.len().div_ceil(CHUNK) {
        let end = if numbers.len() < CHUNK * (x + 1) { numbers.len() } else { CHUNK * (x + 1) };
        let counter = least::<M>(&numbers[CHUNK * x..end], &margins[CHUNK * x..end]);
        let by = shift::<M>(counter);
        for v in CHUNK * x..end {
            tags[v] = tags[v] + M::small((moved::<M>(numbers[v], by).1 & 1) as i64);
        }
        counters.push(counter);
    }
}

/// The margins mg of places with these rests.
fn margins(rests: &[I192]) -> Secret<Vec<I192>> {
    let mut out = Secret::new(vec![I192::ZERO; rests.len()]);
    for v in 0..rests.len() {
        let size = I192::select(black_box(rests[v].sign()), rests[v].negate(), rests[v]);
        out[v] = size.mul_u64(LARGEST as u64).add(I192::from_i64(MARGIN));
    }
    out
}

/// Counters and tags on the numbers [lt] + dt, which stand column by column.
pub fn rounded<M: Modulus>(numbers: &mut [I192], rests: &[I192]) -> (Counters, Table<M>) {
    let (count, margins) = (rests.len(), margins(rests));
    let mut counters = Vec::with_capacity(COLUMNS * count.div_ceil(CHUNK));
    let mut data = Secret::new(vec![M::default(); COLUMNS * count]);
    for c in 0..COLUMNS {
        let at = c * count;
        column(&mut numbers[at..at + count], &margins, &mut counters, &mut data[at..at + count]);
    }
    (Counters(counters), Table { count, data })
}

fn add_to(numbers: &mut [I192], dithers: &[I192]) {
    for v in 0..numbers.len() {
        numbers[v] = numbers[v].add(dithers[v]);
    }
}

/// The numbers [lt] + dt toward one verifier, column by column. The dithers of column c are the draw (name, 20
/// verifier + c).
pub fn dithered(
    long: &[i32],
    vectors: &Vectors,
    parts: &[Part],
    draws: &Draws,
    name: &str,
    verifier: usize,
) -> Secret<Vec<I192>> {
    let mut numbers = inner(vectors, parts, long);
    let count = numbers.len() / COLUMNS;
    for c in 0..COLUMNS {
        let dithers = draws.chain(name, COLUMNS * verifier + c, DITHER, count);
        add_to(&mut numbers[c * count..(c + 1) * count], &dithers);
    }
    numbers
}

/// Counters and tags toward one verifier on the places of the parts, whose rests are given in order. Only the counters
/// show.
pub fn tags<M: Modulus>(
    long: &[i32],
    vectors: &Vectors,
    parts: &[Part],
    rests: &[I192],
    draws: &Draws,
    name: &str,
    verifier: usize,
) -> (Counters, Table<M>) {
    ct::wiped!(WIPE, { rounded(&mut dithered(long, vectors, parts, draws, name, verifier), rests) })
}

/// Keys on the numbers [lk], which stand column by column.
pub fn keyed<M: Modulus>(
    digits: &[i32],
    numbers: &[I192],
    samples: &[I192],
    counters: &Counters,
) -> Table<M> {
    let count = samples.len();
    let (chunks, mut data) = (count.div_ceil(CHUNK), Secret::new(vec![M::default(); COLUMNS * count]));
    for c in 0..COLUMNS {
        let mut by = I192::ZERO;
        for v in 0..count {
            if v % CHUNK == 0 {
                by = shift::<M>(counters.0[chunks * c + v / CHUNK]);
            }
            let number = centre::<M>(samples[v]).mul_i64(digits[c] as i64).sub(numbers[c * count + v]);
            data[c * count + v] = M::split(reduce(number.add(by))).0;
        }
    }
    Table { count, data }
}

/// The keys on the samples at the places of the parts.
pub fn keys<M: Modulus>(
    digits: &[i32],
    long: &[i32],
    vectors: &Vectors,
    parts: &[Part],
    samples: &[I192],
    counters: &Counters,
) -> Table<M> {
    ct::wiped!(WIPE, { keyed(digits, &inner(vectors, parts, long), samples, counters) })
}

impl<M: Modulus> Table<M> {
    /// The sums of a column test, by column and then by lane. Each lane holds a weight for each place, with 1 at its
    /// own mask and 0 at the other masks.
    pub fn sums(&self, lanes: &[Vec<M>]) -> Secret<Vec<M>> {
        ct::wiped!(WIPE, {
            let mut out = Secret::new(Vec::with_capacity(COLUMNS * lanes.len()));
            for c in 0..COLUMNS {
                for l in 0..lanes.len() {
                    out.push(M::dot(&lanes[l], &self.data[c * self.count..(c + 1) * self.count]));
                }
            }
            out
        })
    }

    /// The same on keys, less digit times the opened values, which gives the prover's sums if all is true.
    pub fn expected(&self, lanes: &[Vec<M>], digits: &[i32], opened: &[M]) -> Secret<Vec<M>> {
        ct::wiped!(WIPE, {
            let mut out = self.sums(lanes);
            for x in 0..out.len() {
                out[x] = out[x] - M::small(digits[x / lanes.len()] as i64) * opened[x % lanes.len()];
            }
            out
        })
    }
}

/// The factors 2^(11 c) modulo Q.
fn factors() -> [Zq; COLUMNS] {
    let mut out = [Zq::ONE; COLUMNS];
    for c in 1..COLUMNS {
        out[c] = out[c - 1] * Zq::from_u64(1 << STEP);
    }
    out
}

/// Joined tags or keys modulo Q, one for each place.
pub fn join_q(table: &Table<Zq>) -> Secret<Vec<Zq>> {
    ct::wiped!(WIPE, {
        let (factors, mut out) = (factors(), Secret::new(Vec::with_capacity(table.count)));
        for v in 0..table.count {
            let mut sum = Sum::ZERO;
            for c in 0..COLUMNS {
                sum.add_product(&table.data[c * table.count + v], &factors[c]);
            }
            out.push(sum.reduce());
        }
        out
    })
}

/// The same over K.
pub fn join_k(table: &Table<Fp>) -> Secret<Vec<K>> {
    ct::wiped!(WIPE, {
        let mut out = Secret::new(vec![K::ZERO; table.count]);
        for i in 0..COLUMNS / 4 {
            for v in 0..table.count {
                let mut sum = 0u128;
                for j in 0..4 {
                    let value = table.data[(4 * i + j) * table.count + v].value();
                    sum = sum.wrapping_add((value as u128) << (STEP * j as u32));
                }
                out[v].0[i] = Fp::reduce_wide(sum);
            }
        }
        out
    })
}

/// The joined digit modulo Q.
pub fn digit_q(digits: &[i32]) -> Zq {
    ct::wiped!(WIPE, {
        let (factors, mut sum) = (factors(), Sum::ZERO);
        for c in 0..COLUMNS {
            sum.add_product(&Zq::from_i64(digits[c] as i64), &factors[c]);
        }
        sum.reduce()
    })
}

/// The joined digit over K.
pub fn digit_k(digits: &[i32]) -> K {
    ct::wiped!(WIPE, {
        let mut out = [Fp::ZERO; 5];
        for c in 0..COLUMNS {
            out[c / 4] = out[c / 4] + Fp::small(digits[c] as i64) * Fp::small(1 << (STEP * (c % 4) as u32));
        }
        K(out)
    })
}

/// The hash of a message: on its context, prover, verifier, the message less hash and tag, and all sums, packed.
pub fn hash(context: &[u8], prover: usize, verifier: usize, message: &[u8], sums: &[u8]) -> [u8; 64] {
    ct::wiped!(WIPE, {
        let mut x = Xof::labelled(b"glaze-samples/sums");
        x.absorb_string(context);
        x.absorb_string(&[prover as u8, verifier as u8]);
        x.absorb_string(message);
        x.absorb_string(sums);
        x.digest64()
    })
}

/// 0 just if the two hashes agree, in fixed time. It opens no verdict: the caller decides when.
pub fn differ(a: &[u8; 64], b: &[u8]) -> u64 {
    if b.len() != 64 {
        return 1;
    }
    let mut off = 0;
    for i in 0..64 {
        off |= a[i] ^ b[i];
    }
    black_box(off as u64)
}
