//! The flat verifier of aggregates of ML-DSA-65 signatures, which checks one object against held keys or an identifier.
//! The build picks the forms: feature gf128 gives the whole forms at category 1 (moraine-flat.md, section 7).
//! Feature gf256 gives the whole, half and registered forms at category 3 (moraine-flat.md, sections 5, 6 and 8).
//! Feature gf192 gives the registered form at category 1 (moraine-flat.md, section 8, and moraine-flat-registered.md).
//! The calls are `verify`, `Held`, `tables_hold`, `statement::formatted` and, in `registered`, `verify` and `KeyTable::derive`.
//! The proofs read the default build, and `PROVED_BUILD` tells whether the features outside it are off.
//! The hidden modules hold single steps for the provers and for tests. They may panic on arguments that no call passes.
//! The refusals follow moraine-flat.md, section 3.
//! Without feature vector the crate forbids unsafe code, and each processor kernel has a portable form.
//! Without feature threads, which vector turns on, each call runs on the caller's thread alone.
//! Under gf128, feature clmul turns on the feature of this name in aggregate-verify.
#![no_std]
#![cfg_attr(not(feature = "vector"), forbid(unsafe_code))]
#![cfg_attr(not(feature = "threads"), allow(unused_variables, reason = "the loops call no runner"))]
extern crate alloc;

#[cfg(not(any(
    all(feature = "gf128", not(feature = "gf192"), not(feature = "gf256")),
    all(feature = "gf192", not(feature = "gf128"), not(feature = "gf256")),
    all(feature = "gf256", not(feature = "gf128"), not(feature = "gf192"))
)))]
compile_error!("a build takes one of the features gf128, gf192 and gf256");

#[macro_use]
#[doc(hidden)]
pub mod run;

#[doc(hidden)]
pub mod boolean;
pub mod check;
#[doc(hidden)]
pub mod claims;
#[doc(hidden)]
pub mod e;
mod ext;
#[cfg(feature = "vector")]
#[doc(hidden)]
pub mod fields8;
#[doc(hidden)]
pub mod fp;
#[doc(hidden)]
pub mod fq;
#[cfg(feature = "vector")]
#[doc(hidden)]
pub mod hash;
#[cfg(not(feature = "gf192"))]
#[doc(hidden)]
pub mod held;
#[doc(hidden)]
pub mod keys;
#[cfg(feature = "vector")]
#[doc(hidden)]
pub mod lanes;
#[doc(hidden)]
pub mod link;
#[doc(hidden)]
pub mod matrix;
#[doc(hidden)]
pub mod mldsa;
#[doc(hidden)]
pub mod object;
#[cfg(not(feature = "gf128"))]
#[doc(hidden)]
pub mod opening;
#[doc(hidden)]
pub mod oracle;
#[doc(hidden)]
pub mod pins;
#[doc(hidden)]
pub mod planes;
#[doc(hidden)]
pub mod primes;
#[cfg(not(feature = "gf128"))]
pub mod registered;
#[doc(hidden)]
pub mod rounds;
#[cfg(not(feature = "gf192"))]
#[doc(hidden)]
pub mod sides;
pub mod statement;
#[doc(hidden)]
pub mod transcript;
#[cfg(not(feature = "gf128"))]
#[doc(hidden)]
pub mod tree;
#[doc(hidden)]
pub mod weights;
#[cfg(feature = "vector")]
#[doc(hidden)]
pub mod words;

pub use check::Check;
pub use ext::tables_hold;
#[cfg(not(feature = "gf192"))]
pub use held::verify;
#[cfg(not(feature = "gf192"))]
pub use keys::Held;
pub use pins::Form;
#[cfg(not(feature = "gf192"))]
pub use pins::Kind;
pub use run::Runner;
pub use run::Serial;
#[cfg(not(feature = "gf192"))]
pub use statement::Messages;
#[cfg(not(feature = "gf192"))]
pub use statement::Texts;

/// Whether the features that the proofs leave out are off: threads and vector here, and under gf128 clmul and vector
/// of aggregate-verify. Cargo unites features, so any crate of a program can turn one on for all. A program that must
/// have none of them asserts this constant in a constant of its own.
pub const PROVED_BUILD: bool = !cfg!(feature = "threads") && PLAIN_BELOW;
#[cfg(feature = "gf128")]
const PLAIN_BELOW: bool = !aggregate_verify::CLMUL_BUILD;
#[cfg(not(feature = "gf128"))]
const PLAIN_BELOW: bool = true;
#[cfg(all(feature = "vector", not(feature = "threads")))]
compile_error!("the feature vector takes the feature threads");

/// Why a list of keys, a header or an object was refused (moraine-flat.md, sections 3 and 8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The key at this index, the least such index, is not 1,952 bytes long.
    KeyLength(usize),
    /// In the registered form, the header has another shape, or its words give another identifier.
    #[cfg(not(feature = "gf128"))]
    Header,
    /// A count of keys or signers is unsupported, a list of messages is not one per key, or ExpandA passes its bound.
    /// In the registered form, a message over 207 bytes also gives this. Hold and Derive give it if `tables_hold` fails.
    Unsupported,
    /// The object is not whole words, is shorter than the bitmap, or sets a bit from the count of keys on.
    Length,
    /// Two set indices have one address, or a set index has a short matrix.
    /// In the registered form, two set indices with one label give this.
    Address,
    /// The named check of the proof failed.
    Proof(Check),
}
impl From<Refusal> for Refused {
    fn from(r: Refusal) -> Self {
        Self::Proof(r.0)
    }
}
/// The name of the check of a proof that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refusal(
    /// The check that failed.
    pub Check,
);
/// The result of a step of the proof's check, which refuses with the name of the failed check.
pub type Res<T> = Result<T, Refusal>;

/// Refuses with the name `what` unless `ok` holds.
#[inline]
pub fn need(ok: bool, what: Check) -> Res<()> {
    if ok { Ok(()) } else { Err(Refusal(what)) }
}
/// Refuses with the name `what` unless the two elements of E are equal.
#[inline]
pub fn need_equal(a: e::E, b: e::E, what: Check) -> Res<()> {
    need(a == b, what)
}
/// The entries of a, then those of b.
pub(crate) fn joined<T: Copy>(a: &[T], b: &[T]) -> alloc::vec::Vec<T> {
    let mut out = a.to_vec();
    out.extend_from_slice(b);
    out
}
