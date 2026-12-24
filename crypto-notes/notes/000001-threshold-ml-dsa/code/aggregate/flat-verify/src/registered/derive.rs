//! Derive for the registered form: tree 0 over a list of keys, its header and its identifier.
//! It keeps what a prover needs to open tree 0 later (moraine-flat.md, section 8).
use super::Columns;
use super::DEPTH;
use super::Header;
use super::LOG_PLACES;
use super::TREE;
use super::encode;
use super::header::Id;
use super::log_indices;
use crate::Refused;
use crate::keys::Key;
use crate::keys::copied;
use crate::keys::expand;
use crate::keys::hashes;
use crate::keys::wrong_length;
use crate::mldsa::KEY_BYTES;
use crate::oracle::Start;
use crate::oracle::list_name;
use crate::run::Checked;
use crate::run::Runner;
use crate::transcript::Digest;
use crate::transcript::list_start;
use crate::tree;
use alloc::boxed::Box;
use alloc::vec::Vec;

/// The least height of tree 0 whose digests are kept. An opening computes the blocks of rows below it again.
pub const KEPT: usize = LOG_PLACES;

/// What a prover keeps of a key before it reads the columns.
pub struct Listed {
    /// The key's tr, whose first 8 bytes are its address.
    pub tr: [u8; 64],
    /// Whether the key's matrix is short, which makes its index absent.
    pub absent: bool,
}
/// Tree 0 of a list of keys, with its columns, its header and its identifier.
pub struct KeyTable {
    /// One entry for each key, in index order.
    indices: Vec<Listed>,
    /// The columns from which the rows of tree 0 are computed.
    columns: Columns,
    /// Entry i holds the digests at height KEPT + i. Only an opening reads them.
    #[cfg(feature = "vector")]
    levels: Vec<Vec<Digest>>,
    /// The header, whose root is the top of tree 0.
    header: Header,
    /// The identifier of the header.
    id: Id,
}
/// The address of each key.
fn addresses(keys: &[Box<Key>]) -> Vec<u64> {
    let mut addresses = Vec::new();
    for i in 0..keys.len() {
        addresses.push(keys[i].address())
    }
    addresses
}
/// What is kept of each key.
fn listed(keys: &[Box<Key>]) -> Vec<Listed> {
    let mut listed = Vec::new();
    for i in 0..keys.len() {
        listed.push(Listed { tr: keys[i].tr, absent: keys[i].has_short_matrix() })
    }
    listed
}
/// The digests at each height from KEPT to the root, from those at height KEPT.
fn levels(start: &Start, kept: Vec<Digest>) -> Vec<Vec<Digest>> {
    let mut levels = Vec::new();
    levels.push(kept);
    for height in KEPT + 1..DEPTH + 1 {
        let level = tree::parents_of(start, TREE, height, 0, &levels[height - KEPT - 1]);
        levels.push(level)
    }
    levels
}
impl KeyTable {
    /// Runs Derive on 1 to 16,384 keys in index order, and refuses Unsupported as Hold does.
    pub fn derive(list: &[[u8; KEY_BYTES]], run: &impl Runner) -> Result<Self, Refused> {
        let Some(n) = log_indices(list.len()) else {
            return Err(Refused::Unsupported);
        };
        if !crate::ext::tables_hold() {
            return Err(Refused::Unsupported);
        }
        let keys = expand(list, run)?;
        Ok(Self::build(&keys, n, run))
    }
    /// Runs Derive on keys whose lengths are not yet checked, and refuses KeyLength before Unsupported.
    pub fn derive_bytes(list: &[impl AsRef<[u8]>], run: &impl Runner) -> Result<Self, Refused> {
        if let Some(index) = wrong_length(list) {
            return Err(Refused::KeyLength(index));
        }
        if log_indices(list.len()).is_none() {
            return Err(Refused::Unsupported);
        }
        Self::derive(&copied(list), run)
    }
    /// Builds the columns, the name, tree 0 under the name, and then the header and its identifier.
    fn build(keys: &[Box<Key>], n: usize, run: &impl Runner) -> Self {
        let run = &Checked(run);
        let columns = Columns::new(keys, n, run);
        let name = list_name(&hashes(keys));
        let start = list_start(&name);
        let levels = levels(&start, encode::block_level(&start, &columns, run));
        let header = Header::new(&addresses(keys), n, name, levels[DEPTH - KEPT][0]);
        let (indices, id) = (listed(keys), header.id());
        Self {
            indices,
            columns,
            #[cfg(feature = "vector")]
            levels,
            header,
            id,
        }
    }
    /// One entry for each key of the list, in index order.
    pub fn indices(&self) -> &[Listed] {
        &self.indices
    }
    /// The columns from which the rows of tree 0 are computed.
    pub fn columns(&self) -> &Columns {
        &self.columns
    }
    /// The header, which holds the count of keys, the labels, the name and the root of tree 0.
    pub fn header(&self) -> &Header {
        &self.header
    }
    /// The identifier of the header.
    pub fn id(&self) -> Id {
        self.id
    }
    /// The words that open tree 0 at the given positions, each below 2^DEPTH. Repeated positions share one row.
    /// The rows come first, then the siblings height by height, by rising index, as the verifier reads them.
    #[cfg(feature = "vector")]
    pub fn open(&self, positions: &[u32], run: &impl Runner) -> Vec<u64> {
        use crate::hash::Wide;
        use crate::registered::LEAF_WORDS;
        use crate::words::Best;
        use alloc::vec;
        let (run, mut at) = (&Checked(run), crate::opening::distinct(positions));
        let mut blocks: Vec<u32> = at.iter().map(|x| x >> KEPT).collect();
        blocks.dedup();
        let leaves = encode::leaves::<Best, Wide>(&self.columns, &blocks, run);
        let start = list_start(&self.header.name);
        // Entry h of a block's list holds its digests at height h.
        let low = run.map(blocks.len(), |b| {
            let first = (blocks[b] as usize) << KEPT;
            let words = leaves[b].as_flattened();
            let mut low = vec![tree::leaves_from(&start, TREE, first, words, LEAF_WORDS)];
            for height in 1..KEPT {
                let level = tree::parents_of(&start, TREE, height, first >> height, &low[height - 1]);
                low.push(level)
            }
            low
        });
        // The block that holds node x at this height, and the node's index within that block.
        let place = |x: u32, height: usize| {
            let log = KEPT - height;
            let block = blocks.partition_point(|b| *b < x >> log);
            (block, x as usize % (1 << log))
        };
        let row = |x: &u32| leaves[place(*x, 0).0][place(*x, 0).1];
        let mut words: Vec<u64> = at.iter().flat_map(row).collect();
        for height in 0..DEPTH {
            // A sibling that is itself known is not sent.
            for x in at.iter().map(|x| x ^ 1) {
                if at.binary_search(&x).is_ok() {
                    continue;
                }
                words.extend(match height.checked_sub(KEPT) {
                    Some(level) => self.levels[level][x as usize],
                    None => low[place(x, height).0][height][place(x, height).1],
                })
            }
            at.iter_mut().for_each(|x| *x >>= 1);
            at.dedup()
        }
        words
    }
}
