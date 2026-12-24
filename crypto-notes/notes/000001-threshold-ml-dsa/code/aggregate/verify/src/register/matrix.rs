//! The matrix of a key under the module digest (extractable-digest.md, section 2). Coefficient u of entry j
//! is the kept draw 256 j + u.
use crate::register::Runner;
use crate::register::draws;
use alloc::vec::Vec;

/// The rank of the module.
pub const RANK: usize = 16;
/// The width of a key's matrix.
pub const WIDTH: usize = 2;
pub(crate) const ROWS: usize = RANK + WIDTH;
/// Entries of a matrix. Entry WIDTH t + c lies in row t and column c.
pub(crate) const ENTRIES: usize = ROWS * WIDTH;
const DEGREE: usize = 256;
pub(crate) const VALUES: usize = DEGREE * ENTRIES;

/// For a rank and a width, the runs of 136 bytes that a key reads, so that its matrix is short with a chance
/// of about 2^-250 at the rank and width in use (extractable-digest.md, section 2).
pub(crate) const BLOCKS_OF: [(usize, usize, usize); 2] = [(16, 2, 426), (12, 3, 531)];
const fn blocks(rank: usize, width: usize) -> usize {
    let mut i = 0;
    while i < BLOCKS_OF.len() {
        let (k, w, b) = BLOCKS_OF[i];
        if k == rank && w == width {
            return b;
        }
        i += 1
    }
    panic!("the table gives no count of blocks for this rank and width")
}
pub(crate) const BLOCKS: usize = blocks(RANK, WIDTH);
const BYTES: usize = 136 * BLOCKS;
pub(crate) const DRAWS: usize = BYTES / 6;
const _: () =
    assert!(BYTES % 6 == 0 && DRAWS >= VALUES, "the stream cuts into whole draws, enough for a matrix");

const MATRICES: draws::Draws =
    draws::Draws { stream: crate::oracle::Stream::Matrix, draws: DRAWS, need: VALUES };

/// The matrices of these addresses, one after the other, or the least that is short.
pub(crate) fn matrices(addresses: &[u64], runner: &dyn Runner) -> Result<Vec<u64>, usize> {
    draws::draw(&MATRICES, addresses, runner)
}

/// The entries of a matrix modulo one prime.
pub(crate) fn matrix_rows(m: &[u64], prime: u32) -> Vec<u32> {
    assert_eq!(m.len(), VALUES);
    let mut rows = alloc::vec![0u32; VALUES];
    for i in 0..VALUES {
        rows[i] = (m[i] % u64::from(prime)) as u32
    }
    rows
}
