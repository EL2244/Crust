//! Sizes of fields on the wire, and reads of such fields where the caller has checked the length.

/// The bytes of a digest.
pub const DIGEST: usize = 48;
/// A digest.
pub type Digest = [u8; DIGEST];
/// The bytes of a short key.
pub const KEY: usize = 32;
/// The bytes of an encapsulation key, and of a ciphertext.
pub const CAPSULE: usize = 1568;
/// The bytes of an ML-DSA-87 key, which signs the posts of one phase.
pub const VERIFYING: usize = 2592;
/// The bytes of a signature under a lasting ML-DSA-65 key.
pub const SIGNATURE: usize = 3309;

/// The digest from the place at on.
pub fn digest_at(bytes: &[u8], at: usize) -> Digest {
    let mut out = [0; DIGEST];
    out.copy_from_slice(&bytes[at..at + DIGEST]);
    out
}

/// The 32 bytes from the place at on.
pub fn key_at(bytes: &[u8], at: usize) -> [u8; KEY] {
    let mut out = [0; KEY];
    out.copy_from_slice(&bytes[at..at + KEY]);
    out
}

/// The number in four bytes from the place at on, low byte first.
pub fn length_at(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]) as usize
}

/// Whether two public strings are equal.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    a == b
}

/// A guard that clears 512 KiB of the stack below its frame when it is dropped, for a call whose secret work lies
/// in calls that are not inlined.
pub fn wipe_stack() -> mldsa::wipe::StackWipe<524288> {
    mldsa::wipe::StackWipe
}
