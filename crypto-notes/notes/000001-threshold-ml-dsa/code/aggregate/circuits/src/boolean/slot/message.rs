//! The words of the message table for one slot: the padded lanes of M' and a selector word.
//! Unit 0 hashes `tr` and then M', and unit 1 takes a second block if M' needs one.
//! See specs/aggregate-inner-proof.md, section 2 (the slot circuit).
use super::*;

/// Returns the message table's row for `m_prime`: 26 padded lanes, then the selector word `W_26`.
/// A message of at most 71 bytes fills nine lanes, then zeros follow and the selector is 0.
/// A message of 72 to 207 bytes fills all 26 lanes, and the selector has all bits set.
/// Panics if `m_prime` is longer than 207 bytes.
pub fn select_words(m_prime: &[u8]) -> Vec<u64> {
    assert!(m_prime.len() <= 207, "M' is longer than two blocks");
    let mut w = message_lanes(m_prime);
    w.resize(26, 0);
    w.push(if m_prime.len() > 71 { !0 } else { 0 });
    w
}
/// Pads `m_prime` as the part of a SHAKE256 input that follows the 64 bytes of `tr`, and returns its lanes.
/// It appends the byte 0x1F, then zeros to the end of a block, and XORs 0x80 into the last byte.
/// The result has 9 lanes for up to 71 bytes, and 17 more for each further block.
pub fn message_lanes(m_prime: &[u8]) -> Vec<u64> {
    let mut b = m_prime.to_vec();
    b.push(0x1f);
    // Blocks count from the start of the hash input, whose first 64 bytes are `tr`.
    b.resize((64 + b.len()).next_multiple_of(8 * RATE) - 64, 0);
    *b.last_mut().unwrap() ^= 0x80;
    b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}
