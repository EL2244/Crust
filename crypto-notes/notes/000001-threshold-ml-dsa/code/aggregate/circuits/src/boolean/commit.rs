//! The public shape of one commitment of the opening (specs/aggregate-inner-proof.md, section 9).
//! A commitment encodes each column of an oracle with the code of specs/aggregate-proof-system.md, section 4.
//! The code has inverse rate `2^log_inv_rate`, and the rows of the codeword are hashed into a Merkle tree.
use crate::boolean::field::*;
use crate::boolean::merkle::*;

/// The count of 64-bit words (limbs) in an element of `E`.
pub const LIMBS: usize = E::BYTES / 8;
/// The public shape of one commitment: its columns, message length, inverse rate and level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OracleShape {
    /// The count of columns that the commitment encodes.
    pub ncols: usize,
    /// The log2 of the length of each column's message.
    pub log_msg: usize,
    /// The log2 of the code's inverse rate.
    pub log_inv_rate: usize,
    /// The level of the commitment, which the shape of its tree carries.
    pub level: u32,
}
impl OracleShape {
    /// Returns the log2 of the count of rows of the codeword.
    pub fn log_len(&self) -> usize {
        self.log_msg + self.log_inv_rate
    }
    /// Returns the shape of the Merkle tree over the rows of the codeword.
    pub fn tree(&self) -> Shape {
        Shape { log_leaves: self.log_len(), level: self.level }
    }
}
