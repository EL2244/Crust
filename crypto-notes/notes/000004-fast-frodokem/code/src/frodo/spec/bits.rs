//! Sections 6.1 and 6.2: bit strings, bytes and integers.

use super::sum;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// A bit string.
pub(crate) type Bits = Seq<int>;

/// `c[k]` in `x = c[0] * 2^0 + c[1] * 2^1 + ...`. For negative `x` it is bit `k` of the two's
/// complement form, since the division rounds down.
pub(crate) open spec fn bit(x: int, k: int) -> int {
    (x / pow2(k as nat) as int) % 2
}

/// Section 6.1: `b[0] * 2^0 + b[1] * 2^1 + ... + b[|b|-1] * 2^(|b|-1)`.
pub(crate) open spec fn unsigned(b: Bits) -> int {
    sum(b.len(), |k: int| b[k] * pow2(k as nat))
}

/// Section 6.1: `-b[|b|-1] * 2^(|b|-1) + (b[0] * 2^0 + ... + b[|b|-2] * 2^(|b|-2))`.
pub(crate) open spec fn signed(b: Bits) -> int {
    -b.last() * pow2((b.len() - 1) as nat) + unsigned(b.drop_last())
}

/// The 16-bit string of `x`, an unsigned or a signed integer that fits.
pub(crate) open spec fn string16(x: int) -> Bits {
    Seq::new(16, |k: int| bit(x, k))
}

/// Section 6.1, bits to bytes, for a whole number of bytes: the first bit is the least
/// significant of the first byte.
#[verifier::opaque]
pub(crate) open spec fn bytes(b: Bits) -> Seq<u8> {
    Seq::new(b.len() / 8, |j: int| sum(8, |k: int| b[8 * j + k] * pow2(k as nat)) as u8)
}

/// Section 6.1, bytes to bits.
#[verifier::opaque]
pub(crate) open spec fn bits(o: Seq<u8>) -> Bits {
    Seq::new(8 * o.len(), |t: int| bit(o[t / 8] as int, t % 8))
}

/// `(r^(0), r^(1), ...)`: a bit string cut into 16-bit strings.
#[verifier::opaque]
pub(crate) open spec fn strings16(b: Bits) -> Seq<Bits> {
    Seq::new(b.len() / 16, |i: int| b.subrange(16 * i, 16 * i + 16))
}

/// Section 6.2, bits to bytes: the first bit is the most significant of the first byte.
pub(crate) open spec fn pack_bytes(b: Bits) -> Seq<u8> {
    Seq::new(b.len() / 8, |j: int| sum(8, |k: int| b[8 * j + k] * pow2((7 - k) as nat)) as u8)
}

/// Section 6.2, bytes to bits.
pub(crate) open spec fn pack_bits(o: Seq<u8>) -> Bits {
    Seq::new(8 * o.len(), |t: int| bit(o[t / 8] as int, 7 - t % 8))
}

} // verus!
