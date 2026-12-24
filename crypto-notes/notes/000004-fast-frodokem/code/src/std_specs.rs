//! Traits of other crates made known to the prover, and big-endian words.

use vstd::prelude::*;

verus! {

#[verifier::external_trait_specification]
pub trait ExZeroizeOnDrop {
    type ExternalTraitSpecificationFor: zeroize::ZeroizeOnDrop;
}

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(AsRefSpec via AsRefSpecImpl)]
pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsRef<T>;

    /// Whether this type's `as_ref` answers `as_ref_spec`. Nothing is claimed of an implementation
    /// in `core`: a contract that needs one carries this as a hypothesis of its own.
    spec fn obeys_as_ref_spec() -> bool;

    /// The answer of `as_ref`, where the type obeys.
    spec fn as_ref_spec(&self) -> &T;

    fn as_ref(&self) -> (r: &T)
        ensures
            Self::obeys_as_ref_spec() ==> r == self.as_ref_spec(),
    ;
}

/// Byte `k` (0 the most significant) of `v` written big-endian.
pub open spec fn be64_byte(v: u64, k: int) -> u8 {
    if k == 0 {
        (v >> 56u64) as u8
    } else if k == 1 {
        ((v >> 48u64) & 0xFF) as u8
    } else if k == 2 {
        ((v >> 40u64) & 0xFF) as u8
    } else if k == 3 {
        ((v >> 32u64) & 0xFF) as u8
    } else if k == 4 {
        ((v >> 24u64) & 0xFF) as u8
    } else if k == 5 {
        ((v >> 16u64) & 0xFF) as u8
    } else if k == 6 {
        ((v >> 8u64) & 0xFF) as u8
    } else {
        (v & 0xFF) as u8
    }
}

/// The big-endian `u64` at bytes `i .. i + 8` of `b`.
pub open spec fn be64_at(b: Seq<u8>, i: int) -> u64 {
    ((b[i] as u64) << 56u64) | ((b[i + 1] as u64) << 48u64) | ((b[i + 2] as u64) << 40u64) | ((
    b[i + 3] as u64) << 32u64) | ((b[i + 4] as u64) << 24u64) | ((b[i + 5] as u64) << 16u64) | ((
    b[i + 6] as u64) << 8u64) | (b[i + 7] as u64)
}

/// A count written big-endian reads back as itself.
pub proof fn lemma_be64_round_trip(v: u64, b: Seq<u8>, i: int)
    requires
        0 <= i,
        i + 8 <= b.len(),
        b[i] == be64_byte(v, 0),
        b[i + 1] == be64_byte(v, 1),
        b[i + 2] == be64_byte(v, 2),
        b[i + 3] == be64_byte(v, 3),
        b[i + 4] == be64_byte(v, 4),
        b[i + 5] == be64_byte(v, 5),
        b[i + 6] == be64_byte(v, 6),
        b[i + 7] == be64_byte(v, 7),
    ensures
        be64_at(b, i) == v,
{
    let (b0, b1, b2, b3) = (b[i], b[i + 1], b[i + 2], b[i + 3]);
    let (b4, b5, b6, b7) = (b[i + 4], b[i + 5], b[i + 6], b[i + 7]);
    assert((((b0 as u64) << 56u64) | ((b1 as u64) << 48u64) | ((b2 as u64) << 40u64) | ((b3
        as u64) << 32u64) | ((b4 as u64) << 24u64) | ((b5 as u64) << 16u64) | ((b6 as u64)
        << 8u64) | (b7 as u64)) == v) by (bit_vector)
        requires
            b0 == (v >> 56u64) as u8,
            b1 == ((v >> 48u64) & 0xFF) as u8,
            b2 == ((v >> 40u64) & 0xFF) as u8,
            b3 == ((v >> 32u64) & 0xFF) as u8,
            b4 == ((v >> 24u64) & 0xFF) as u8,
            b5 == ((v >> 16u64) & 0xFF) as u8,
            b6 == ((v >> 8u64) & 0xFF) as u8,
            b7 == (v & 0xFF) as u8,
    ;
}

} // verus!
