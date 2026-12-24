//! The bytes that a party keeps beside its share, were they written out: 44 bits for a value mod P, and 23 mod q.

/// The seed of the identity, the hashes of committee and key, the order number and the mark; then a key file, and the
/// highest order number that was agreed, with the hash of its committee.
pub const BESIDE_SHARE: usize = 64 + 2 * 64 + 8 + 99 + KEY_FILE + 8 + 64;

/// The hash of the committee, its order number, the name and the signature. The public key stands in the share.
pub const KEY_FILE: usize = 64 + 8 + 64 + 3_309;

/// The values mod P of MAC rows: three for the key of a row, and for each mask itself, its tie and three for its MAC.
/// The tie of a bare mask is 0, and counts too.
pub const fn mac_rows(rows: usize, masks: usize) -> usize {
    rows * (3 + 5 * masks)
}

/// The values of one attempt mod P (its four sets of rows and the masked w) and mod q (the public part and y).
pub const ATTEMPT: [usize; 2] =
    [mac_rows(256, 3) + mac_rows(1, 3_201) + mac_rows(1, 120) + mac_rows(429, 1) + 768, 2_816 + 1_280];

/// The values that all attempts of a batch read, mod P (slots and Gram values) and mod q (the share of s1). The public
/// key stands in the share.
pub const LOADED: [usize; 2] = [2_816 + 128, 1_280];

/// The bits of so many values mod P and mod q.
pub const fn bits([mod_p, mod_q]: [usize; 2]) -> usize {
    44 * mod_p + 23 * mod_q
}

/// A ready batch at one signer whose attempts take these bits each, with the pair keys, sid and the digest.
pub const fn ready_bytes(attempts: usize, attempt: usize, signers: usize) -> usize {
    (attempts * attempt + bits(LOADED)).div_ceil(8) + 32 * (signers - 1) + 2 * 64
}

/// A ready batch of four-round attempts at one signer.
pub const fn batch_bytes(attempts: usize, signers: usize) -> usize {
    ready_bytes(attempts, bits(ATTEMPT), signers)
}
