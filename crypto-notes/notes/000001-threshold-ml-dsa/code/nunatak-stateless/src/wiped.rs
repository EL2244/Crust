//! Vectors that are wiped when they drop, so that a working value is wiped on each way out of a function. A vector
//! that grows frees its old block unwiped, so each one takes its room at the start.
use zeroize::Zeroize;

/// Bytes.
pub struct Bytes(pub Vec<u8>);

impl Drop for Bytes {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// Values of up to 32 bits.
pub struct Values(pub Vec<u32>);

impl Drop for Values {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// A plane of the adder, or several in a row.
pub struct Words(pub Vec<u64>);

impl Drop for Words {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}
