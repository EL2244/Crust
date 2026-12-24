//! Tree 0 of the registered form: its positions, points and leaves, and the opening of its queries.
//! Tree 0 follows moraine-flat.md, section 8, and its opening follows step 7 in moraine-flat-registered.md,
//! section 3. The submodules hold the header, the derivation, the statement, the rounds, the link, the tree of
//! powers, the records and the opening of both commitments.
use crate::Check;
use crate::Res;
use crate::fp;
use crate::fq;
use crate::need;
use crate::opening::distinct;
use crate::opening::place;
use crate::transcript::DIGEST;
use crate::transcript::Digest;
use crate::transcript::Reader;
use crate::transcript::list_start;
use crate::tree;
use alloc::vec::Vec;

#[doc(hidden)]
pub mod api;
#[doc(hidden)]
pub mod columns;
#[doc(hidden)]
pub mod derive;
#[doc(hidden)]
pub mod encode;
#[doc(hidden)]
pub mod header;
#[doc(hidden)]
pub mod indices;
#[doc(hidden)]
pub mod link;
#[doc(hidden)]
pub mod opening;
#[doc(hidden)]
pub mod powers;
#[doc(hidden)]
pub mod records;
#[doc(hidden)]
pub mod rounds;
#[doc(hidden)]
pub mod statement;

pub use api::verify;
#[doc(hidden)]
pub use columns::Columns;
pub use derive::KeyTable;
pub use header::Header;
#[doc(hidden)]
pub use statement::Statement;

/// The number of tree 0 in the heads of its rows and nodes.
pub const TREE: u8 = aggregate_hash::frame::REGISTRY;
/// The depth of tree 0.
pub const DEPTH: usize = 23;
/// A position is `8,192 k + y`, so `y` has this many bits.
pub const LOG_COSET: usize = 13;
/// The count of values of `k` whose rows hold values; at `k = 1,023` all words of a row are zero.
pub const COSETS: usize = 1023;
/// An index has `2^LOG_PLACES` coefficients in each column, at `x^(l + 64 i)` for `l < 64`.
pub const LOG_PLACES: usize = 6;
/// The count of columns modulo q, which come first in a row.
pub const RING_COLUMNS: usize = 148;
/// The count of columns modulo p, which hold the matrix `(a, b)` and follow the columns modulo q.
pub const DIGEST_COLUMNS: usize = 128;
/// The count of all columns in a row.
pub const COLUMNS: usize = RING_COLUMNS + DIGEST_COLUMNS;
/// The width of a field modulo q in a row.
pub const RING_BITS: usize = 23;
/// The width of a field modulo p in a row.
pub const DIGEST_BITS: usize = fp::BITS as usize;
/// The words of a row of tree 0.
pub const LEAF_WORDS: usize = 136;
/// The most keys that a list may hold.
pub const MAX_KEYS: usize = 1 << 14;
/// An entry of C2: words 0 to 6 hold nine fields of `RING_BITS` bits and then five of `DIGEST_BITS` bits,
/// from bit 0 of word 0, and word 7 holds a word of a record.
pub type Entry = [u64; 1 << LOG_ENTRY_WORDS];
/// The base-2 logarithm of the count of words in an entry of C2.
pub const LOG_ENTRY_WORDS: usize = 3;
/// The words of an entry that tree 2 lists: all of them, since word 7 carries the records of the ring rows.
pub const LISTED_ENTRY_WORDS: usize = 1 << LOG_ENTRY_WORDS;
// The values of k span the q - 1 points modulo q, and one more value of k fills the tree's depth.
const _: () = assert!(COSETS << LOG_COSET == fq::Q as usize - 1 && COSETS + 1 == 1 << (DEPTH - LOG_COSET));
const _: () =
    assert!(field(COLUMNS).0.div_ceil(64) == LEAF_WORDS && field(COLUMNS - 1).0 / 64 + 1 < LEAF_WORDS);

/// The least n of 6, 8, 10, 12 and 14 with `keys <= 2^n`, or None if the count lies outside 1 to `MAX_KEYS`.
pub fn log_indices(keys: usize) -> Option<usize> {
    if keys == 0 || keys > MAX_KEYS {
        None
    } else if keys <= 1 << 6 {
        Some(6)
    } else if keys <= 1 << 8 {
        Some(8)
    } else if keys <= 1 << 10 {
        Some(10)
    } else if keys <= 1 << 12 {
        Some(12)
    } else {
        Some(14)
    }
}
/// The first bit and the width of a column's field in a row.
pub const fn field(column: usize) -> (usize, usize) {
    if column < RING_COLUMNS {
        (RING_BITS * column, RING_BITS)
    } else {
        let before = RING_BITS * RING_COLUMNS;
        (before + DIGEST_BITS * (column - RING_COLUMNS), DIGEST_BITS)
    }
}
/// The position `8,192 k + y` of a query, with `k = floor(wd / 2^13) mod 1,023` and `y = wd mod 2^13`.
pub fn position(word: u64) -> u32 {
    let (k, y) = ((word >> LOG_COSET) % COSETS as u64, word % (1 << LOG_COSET));
    (k << LOG_COSET | y) as u32
}
/// The points of a position, modulo q and modulo p.
pub fn points(position: u32) -> (u32, u64) {
    (encode::point::<{ fq::Q as u64 }>(position) as u32, encode::point::<{ fp::P }>(position))
}

/// The fields of a row of tree 0, reduced modulo q and modulo p.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf {
    /// The fields of the columns below 148, modulo q.
    pub ring: [u32; RING_COLUMNS],
    /// The fields of columns 148 to 275, modulo p.
    pub digest: [u64; DIGEST_COLUMNS],
}
/// The field of a column in the row that starts at word `first`.
fn value(words: &[u64], first: usize, column: usize) -> u64 {
    // A field may cross a word's end, so it is read from two words at once. No field starts in a row's last word.
    let (at, bits) = field(column);
    let pair = words[first + at / 64] as u128 | (words[first + at / 64 + 1] as u128) << 64;
    (pair >> (at % 64)) as u64 & ((1 << bits) - 1)
}
/// The fields modulo q of the row that starts at word `first`.
fn ring_fields(words: &[u64], first: usize) -> [u32; RING_COLUMNS] {
    let mut ring = [0; RING_COLUMNS];
    for c in 0..RING_COLUMNS {
        ring[c] = value(words, first, c) as u32 % fq::Q
    }
    ring
}
/// The fields modulo p of that row.
fn digest_fields(words: &[u64], first: usize) -> [u64; DIGEST_COLUMNS] {
    let mut digest = [0; DIGEST_COLUMNS];
    for c in 0..DIGEST_COLUMNS {
        digest[c] = value(words, first, RING_COLUMNS + c) % fp::P
    }
    digest
}
impl Leaf {
    /// Reads the fields of a row from its words and reduces each modulo its prime.
    pub fn read(words: &[u64; LEAF_WORDS]) -> Self {
        Self::at(words, 0)
    }
    /// The same for the row that starts at word `first`.
    fn at(words: &[u64], first: usize) -> Self {
        Self { ring: ring_fields(words, first), digest: digest_fields(words, first) }
    }
}

/// The rows and siblings of tree 0 that a proof sends for a set of queries; they count only after `check` passes.
pub struct Opened {
    name: header::Name,
    root: Digest,
    queries: Vec<u32>,
    distinct: Vec<u32>,
    rows: Vec<u64>,
    siblings: Vec<u64>,
}
/// Takes by Hint the rows of the distinct positions, rising, and then their siblings, under a list's name and root.
pub fn open(tr: &mut Reader, (name, root): (&header::Name, &Digest), positions: &[u32]) -> Res<Opened> {
    let distinct = distinct(positions);
    let rows = tr.hints(distinct.len() * LEAF_WORDS)?.to_vec();
    let siblings = tr.hints(tree::siblings(DEPTH, &distinct) * DIGEST)?.to_vec();
    Ok(Opened { name: *name, root: *root, queries: positions.to_vec(), distinct, rows, siblings })
}
impl Opened {
    /// The leaf of each query, in the order of the queries; repeated positions share one row.
    pub fn leaves(&self) -> Vec<Leaf> {
        let mut leaves = Vec::with_capacity(self.queries.len());
        for i in 0..self.queries.len() {
            leaves.push(Leaf::at(&self.rows, LEAF_WORDS * place(&self.distinct, self.queries[i])))
        }
        leaves
    }
    /// Requires that the rows and siblings climb to the root `rg`, with the list's name as the tree's key.
    pub fn check(&self) -> Res<()> {
        let start = list_start(&self.name);
        let top = tree::root(&start, TREE, DEPTH, &self.distinct, &self.rows, LEAF_WORDS, &self.siblings);
        need(top == Some(self.root), Check::KeyRoot)
    }
}
