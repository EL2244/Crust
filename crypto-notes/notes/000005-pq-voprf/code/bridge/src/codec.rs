//! Numbers are 8 bytes, little-endian.

use alloc::vec::Vec;
use sylvanite_ct::public64;

pub fn number(b: &[u8]) -> Option<u64> {
    if b.len() != 8 {
        return None;
    }
    // Public: numbers name objects, or are the period and the count of a record.
    Some(public64(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])))
}

pub fn bytes(x: u64) -> Vec<u8> {
    x.to_le_bytes().to_vec()
}
