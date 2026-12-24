//! Labels, the public vectors va, and their inner products with short vectors modulo Q2. A product is formed over the
//! integers, from its residues modulo eight primes of 27 bits, which run side by side.
use crate::lanes::{LANES, Prefix, Sponges};
use crate::pairs::Digest;
use crate::params::DEGREE as N;
use crate::wide::{self, Q2};
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;
use primes::{Batch, Paired, Pairs, Totals};

mod primes;

/// Vectors x that are transformed before their products are formed.
const BATCH: usize = 4;
/// Entries whose values are held at once, so that they stay in a cache.
const GROUP: usize = 13;
/// Bytes of the stack that a call on secrets overwrites when it ends.
const WIPE: usize = 1 << 16;

/// What the places of a label serve.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// Step 6 of the set-up.
    Setup,
    /// Upload.
    Upload,
    /// A block: its leaf, its two later stages, and one slice of masks for each verifier.
    Block(usize),
}

/// A label without its number: sid of the set-up, prover, sid of the run and use. Place x is coefficient x mod 256
/// under the number x / 256.
#[derive(Clone)]
pub struct Label {
    /// The sid of the set-up.
    pub setup: Digest,
    /// The prover.
    pub prover: usize,
    /// The sid of the run.
    pub run: Digest,
    /// The use.
    pub using: Use,
}

impl Label {
    fn prefix(&self) -> Prefix {
        let (kind, block) = match self.using {
            Use::Setup => (0, 0),
            Use::Upload => (1, 0),
            Use::Block(b) => (2, b),
        };
        let fields: [&[u8]; 4] =
            [&self.setup, &self.run, &[self.prover as u8, kind], &(block as u32).to_le_bytes()];
        Prefix::new("glaze-samples/vector", &fields)
    }

    /// The coefficients of va under a number, entry by entry.
    pub fn vector(&self, number: usize, rank: usize) -> Vec<I192> {
        let (prefix, mut out) = (self.prefix(), vec![I192::ZERO; N * rank]);
        let (mut sponges, mut bytes) = (Sponges::<LANES>::empty(), [0u8; 136]);
        for first in 0..rank.div_ceil(LANES) {
            let (mut heads, mut done, mut left) = ([0; LANES], [0; LANES], 0);
            for l in 0..LANES {
                heads[l] = number as u64 | ((LANES * first + l) as u64) << 32;
                done[l] = if LANES * first + l < rank { 0 } else { N };
                left += N - done[l];
            }
            sponges.start(&prefix, &heads, &[[0; LANES]; 4]);
            while left > 0 {
                for l in 0..LANES {
                    for w in 0..17 {
                        bytes[8 * w..8 * w + 8].copy_from_slice(&sponges.state[w][l].to_le_bytes());
                    }
                    for j in 0..6 {
                        let x = wide::number(&bytes[wide::BYTES * j..wide::BYTES * (j + 1)]);
                        if done[l] < N && x.less(Q2) != 0 {
                            out[N * (LANES * first + l) + done[l]] = x;
                            (done[l], left) = (done[l] + 1, left - 1);
                        }
                    }
                }
                sponges.next();
            }
        }
        out
    }
}

/// Where the elements number first, first + step and so on begin in a list of this length. Past the end the first one
/// stands in.
fn batch(len: usize, first: usize, step: usize) -> [usize; BATCH] {
    let mut out = [N * first; BATCH];
    for c in 1..BATCH {
        if N * (first + step * c) < len {
            out[c] = N * (first + step * c);
        }
    }
    out
}

/// Consecutive places.
#[derive(Clone, Copy)]
pub struct Part {
    /// The first place, by its number under the label.
    pub first: usize,
    /// The count of places.
    pub count: usize,
}

/// The place of a number in the list, or the length of the list.
fn find(numbers: &[usize], number: usize) -> usize {
    let mut at = 0;
    while at < numbers.len() && numbers[at] != number {
        at += 1;
    }
    at
}

/// The numbers that serve the parts, each once.
fn numbers(parts: &[Part]) -> Vec<usize> {
    let mut out = Vec::new();
    for p in 0..parts.len() {
        for number in parts[p].first / N..(parts[p].first + parts[p].count).div_ceil(N) {
            if find(&out, number) == out.len() {
                out.push(number);
            }
        }
    }
    out
}

/// The values at the roots of one vector, by value and then by entry.
fn spread(va: &[I192], rank: usize, four: &mut [Batch], hat: &mut [Paired]) {
    for group in 0..rank.div_ceil(BATCH) {
        primes::public(va, batch(va.len(), BATCH * group, 1), four);
        for x in 0..N * BATCH {
            if BATCH * group + x % BATCH < rank {
                hat[rank * (x / BATCH) + BATCH * group + x % BATCH] =
                    primes::paired(&four[x / BATCH].0[x % BATCH]);
            }
        }
    }
}

/// The vectors va for runs of places under one label, expanded and transformed once.
pub struct Vectors {
    rank: usize,
    all: Part,
    numbers: Vec<usize>,
    /// By number, then by value at the roots, then by entry.
    hat: Vec<Paired>,
}

impl Vectors {
    /// The vectors that serve the places from first on.
    pub fn new(label: &Label, rank: usize, first: usize, count: usize) -> Vectors {
        Vectors::over(label, rank, &[Part { first, count }])
    }

    /// The vectors that serve these parts, of which there is one or more.
    pub fn over(label: &Label, rank: usize, parts: &[Part]) -> Vectors {
        let (numbers, size) = (numbers(parts), N * rank);
        let (mut hat, mut four) = (vec![[0; 4]; numbers.len() * size], vec![Batch::default(); N]);
        for at in 0..numbers.len() {
            let va = label.vector(numbers[at], rank);
            spread(&va, rank, &mut four, &mut hat[size * at..size * (at + 1)]);
        }
        Vectors { rank, all: parts[0], numbers, hat }
    }

    /// All places of the first run.
    pub fn all(&self) -> Part {
        self.all
    }
}

/// The places of a part under one number, with the place of this number in the list of what is read.
struct Piece {
    vector: usize,
    from: usize,
    to: usize,
}

/// The pieces, and the places of the vectors that they read. Pieces in a row under one number share theirs.
fn pieces(numbers: &[usize], parts: &[Part]) -> (Vec<Piece>, Vec<usize>) {
    let (mut out, mut read) = (Vec::new(), Vec::new());
    for p in 0..parts.len() {
        let (mut at, end) = (parts[p].first, parts[p].first + parts[p].count);
        while at < end {
            let (held, left) = (find(numbers, at / N), end - at + at % N);
            if read.is_empty() || read[read.len() - 1] != held {
                read.push(held);
            }
            let to = if left < N { left } else { N };
            out.push(Piece { vector: read.len() - 1, from: at % N, to });
            at += to - at % N;
        }
    }
    (out, read)
}

/// Adds the products on size entries that start at from, of which hat holds the values.
fn products(v: &Vectors, read: &[usize], from: usize, size: usize, hat: &[Pairs], sums: &mut [Totals]) {
    for i in 0..N {
        let values = &hat[GROUP * i..GROUP * i + size];
        for e in 0..read.len() {
            let at = v.rank * (N * read[e] + i) + from;
            sums[N * e + i].add(values, &v.hat[at..at + size]);
        }
    }
}

/// The sums over all entries for the batch of vectors x from number first on.
fn summed(
    v: &Vectors,
    read: &[usize],
    x: &[i32],
    first: usize,
    four: &mut [Batch],
    hat: &mut [Pairs],
    sums: &mut [Totals],
) {
    let rank = v.rank;
    for group in 0..rank.div_ceil(GROUP) {
        let from = GROUP * group;
        let size = if rank - from < GROUP { rank - from } else { GROUP };
        for u in 0..size {
            primes::short(x, batch(x.len(), rank * first + from + u, rank), four, &mut hat[u..], GROUP);
        }
        products(v, read, from, size, hat, sums);
    }
}

/// The coefficients on these sums, which start anew.
fn back(sums: &mut [Totals], four: &mut [Batch]) {
    for i in 0..N {
        four[i] = sums[i].take();
    }
    primes::backward(four);
}

/// The values at all places for count vectors of a batch.
fn joined(
    pieces: &[Piece],
    count: usize,
    places: usize,
    sums: &mut [Totals],
    four: &mut [Batch],
    out: &mut [I192],
) {
    let mut at = 0;
    for p in 0..pieces.len() {
        let vector = pieces[p].vector;
        if p == 0 || vector != pieces[p - 1].vector {
            back(&mut sums[N * vector..N * (vector + 1)], four);
        }
        for i in pieces[p].from..pieces[p].to {
            for c in 0..count {
                out[at + places * c] = primes::joined(&four[i].0[c]);
            }
            at += 1;
        }
    }
}

/// [x] at all places of the parts in order, in [0, Q2), for each of the vectors x that lie in a row. An x has 256 rank
/// entries of size 2^24 at most. Value number v of vector c stands at c (count of places) + v. It runs in fixed time.
pub fn inner(v: &Vectors, parts: &[Part], x: &[i32]) -> Secret<Vec<I192>> {
    ct::wiped!(WIPE, {
        let ((pieces, read), mut places) = (pieces(&v.numbers, parts), 0);
        for p in 0..parts.len() {
            places += parts[p].count;
        }
        let (vectors, mut four) = (x.len() / (N * v.rank), Secret::new(vec![Batch::default(); N]));
        let mut out = Secret::new(vec![I192::ZERO; vectors * places]);
        let mut hat = Secret::new(vec![Pairs::default(); N * GROUP]);
        let mut sums = Secret::new(vec![Totals::default(); N * read.len()]);
        for run in 0..vectors.div_ceil(BATCH) {
            let first = BATCH * run;
            let count = if vectors - first < BATCH { vectors - first } else { BATCH };
            summed(v, &read, x, first, &mut four, &mut hat, &mut sums);
            joined(&pieces, count, places, &mut sums, &mut four, &mut out[places * first..]);
        }
        out
    })
}
