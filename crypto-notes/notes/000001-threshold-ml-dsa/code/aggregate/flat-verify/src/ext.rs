//! What a check takes from outside: SHA-512, and the two files of the slot circuit's tables with their test.
mod pinned;
use pinned::Pinned;

/// SHA-512.
#[cfg(any(test, not(feature = "vector")))]
pub(crate) fn sha512(input: &[u8]) -> [u8; 64] {
    <sha2::Sha512 as sha2::Digest>::digest(input).into()
}
// A tree with other files does not build. So a verifier that holds an identifier alone, and runs neither Hold nor
// Derive, has the pinned files too.
/// The file of `T` with its digest (moraine-flat.md, section 11).
const TERMS: Pinned = Pinned::new(
    include_bytes!("../tables/slot-terms.dat"),
    [
        0x6d, 0x92, 0x8f, 0x60, 0x97, 0x2e, 0x96, 0x7a, 0x8a, 0x5d, 0x9b, 0xf9, 0x56, 0x61, 0x71, 0x11, 0x08,
        0xd1, 0x8c, 0x53, 0x3f, 0x1c, 0x13, 0x67, 0xd1, 0xb3, 0xc0, 0x8c, 0x7d, 0x01, 0x2a, 0x2f,
    ],
);
/// The same for `Kc`.
const CONSTANTS: Pinned = Pinned::new(
    include_bytes!("../tables/slot-constants.dat"),
    [
        0x9e, 0xb4, 0x2b, 0xcd, 0x78, 0x19, 0x7b, 0xfe, 0x03, 0x8b, 0x51, 0x0a, 0x49, 0x0a, 0x52, 0x43, 0x3c,
        0x8f, 0x17, 0x52, 0x67, 0x98, 0x9c, 0x2f, 0x99, 0xcf, 0x85, 0x15, 0x96, 0xb6, 0x06, 0xfb,
    ],
);
// The two calls take a borrow, since the translation reads no static lifetime.
/// The diagram of `T`, over the row point and then the column point.
pub(crate) fn slot_terms(_: &()) -> &[u8] {
    TERMS.file()
}
/// The diagram of `Kc`, over the row point alone.
pub(crate) fn slot_constants(_: &()) -> &[u8] {
    CONSTANTS.file()
}
/// Whether the program holds the pinned files of `T` and `Kc`. The compiler has tested this, and Hold and Derive
/// test it again once for a list.
pub fn tables_hold() -> bool {
    TERMS.holds() && CONSTANTS.holds()
}
