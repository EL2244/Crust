//! The memory of a stock, which is never written out. A test in src holds these sizes against the fields.

/// The bytes that a party holds in pools, kits and free attempts, among three signers or two pairs.
pub fn held(three: bool, pools: usize, kits: usize, attempts: usize) -> usize {
    let (groups, vector) = (if three { 2 } else { 1 }, 11 * 1024);
    // Three digests, the common key, the link string, among pairs the link key, and each group's key, pid and share.
    let pool = 3 * 64 + (if three { 2 } else { 3 }) * 32 + groups * (32 + 64 + vector);
    // The name, ct and the opened sum, and for each group its nonce, noise and coins.
    let attempt = 16 + 64 + 6 * 1024 + groups * (vector + 3 * 8 + 64 * 8);
    pools * pool + kits * 48 + attempts * attempt
}
