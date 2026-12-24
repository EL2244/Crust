//! The verifier of two-layer Moraine, an aggregate of ML-DSA-65 signatures, and of its variants.
//!
//! Each form has a module with the calls of its specification: [two_layer] (the module digest), [ring],
//! [tree], [level3] and [any_keys]. A caller opens a header under an identifier that it trusts, loads the
//! systems of the header's class once, and then checks aggregates. The default build is portable and holds no
//! unsafe code. The feature "clmul" takes the processor's carry-less product, with unsafe code in one module.
//! The feature "vector" adds kernels for vector instructions, and loading tests those that a check uses.
//!
//! Docs name sections of the specifications: "scheme" is moraine-two-layer.md, "outer proof"
//! aggregate-proof-system.md, "variants" two-layer-variants.md, "tree" moraine-tree.md and "unregistered
//! keys" unregistered-keys.md. Some names in the code differ from those of the specifications:
//!
//! | Code | Specification |
//! |-|-|
//! | ln, lc | nu, and nu + ht: an inner proof has 2^ln slots, and a size class 2^(lc - ln) shards |
//! | class (a byte) | the system byte |
//! | kind | a parameter set of a system, or the kind of a table in a key's prefix |
//! | root, sigma | top, and the salt of a header |
//! | leaf | an inner proof, or its list of messages |
//! | acc | the accumulator |
//! | own | table 0, the circuit, which step 7 of the outer proof reads |
//! | below | the middle system of the tree |
//! | ty | the table number of the circuit, which is zero |
#![no_std]
#![cfg_attr(not(feature = "clmul"), forbid(unsafe_code))]
#![deny(unsafe_code)]
#![allow(
    clippy::assign_op_pattern,
    clippy::collapsible_if,
    clippy::len_zero,
    clippy::manual_is_multiple_of,
    clippy::ptr_arg,
    clippy::redundant_closure,
    reason = "these forms translate to Lean"
)]
extern crate alloc;

mod api;
pub(crate) mod bytes;
#[cfg_attr(feature = "clmul", allow(unsafe_code))]
mod clmul;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[allow(unsafe_code)]
mod cpu;
pub(crate) mod domains;
mod ext;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[allow(unsafe_code)]
mod fast;
mod field;
pub(crate) mod forms;
pub(crate) mod header;
mod inner_hash;
#[cfg_attr(feature = "vector", allow(unsafe_code))]
mod keccak;
pub(crate) mod key_list;
mod layout;
pub(crate) mod messages;
mod oracle;
pub mod outer;
mod padding;
pub(crate) mod pair_list;
mod pins;
mod register;
mod shake;
pub(crate) mod signers;
mod statement;
mod subfield;
pub(crate) mod systems;
pub(crate) mod table;
pub use crate::api::*;

/// Whether this build holds the kernels of the feature vector. Cargo unites features, so any crate of a
/// program can turn it on for all.
pub const VECTOR_BUILD: bool = cfg!(feature = "vector");
/// Whether this build holds the code of the feature clmul, which vector turns on too. It is false in the
/// default build alone.
pub const CLMUL_BUILD: bool = cfg!(feature = "clmul");
#[cfg(all(target_arch = "x86_64", feature = "clmul", not(target_feature = "sse2")))]
compile_error!("the features clmul and vector need SSE2 on x86-64");

pub(crate) use crate::field::E;
pub use base::Check;
pub(crate) use base::Error;
pub(crate) use base::Layout;
pub(crate) use base::check;
pub(crate) use base::demand;
pub(crate) use base::number;
pub(crate) use base::whole_words;
pub(crate) use base::words;

/// Errors, named checks, words and layouts, which all modules share.
mod base {
    use alloc::vec::Vec;

    /// Why a proof or a system was refused.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Error {
        /// A number or a shape lies outside its range.
        Encoding,
        /// The proof has too few words, or words are left.
        Length,
        /// A named check fails.
        Check(Check),
    }

    /// Ok if the condition holds, and otherwise the name of the check.
    pub fn check(ok: bool, what: Check) -> Result<(), Error> {
        if ok { Ok(()) } else { Err(Error::Check(what)) }
    }
    /// Ok if the condition holds, and otherwise the given refusal.
    pub fn demand<T>(ok: bool, refusal: T) -> Result<(), T> {
        if ok { Ok(()) } else { Err(refusal) }
    }
    /// The named checks of a proof and of a system. Those marked "guard" test values that the verifier built
    /// or that the pins fix, so no input to a call reaches them.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Check {
        /// The tables at the accumulator's point do not give its value.
        Accumulator,
        /// A word that pads the accumulator in the statement is not zero (guard).
        AccumulatorPadding,
        /// The first element of a row of the last level has weight zero (the form near category 3).
        DirectRow,
        /// Two of five sample points are equal.
        EqualPoints,
        /// The challenge of a fold is 1.
        FoldOne,
        /// A nonce misses its proof of work.
        Grinding,
        /// An aggregator's check of an inner proof fails. Only `aggregate-prove` returns it.
        InnerProof,
        /// A layout does not fit its stack (guard).
        Layout,
        /// A list of slices has another length than 64 (guard).
        Length,
        /// The level word of the statement is even or too large (guard).
        Level,
        /// The linear check under the Keccak layers fails.
        Lincheck,
        /// The table at the final point does not give the claimed value (the form near category 3).
        MatrixClaim,
        /// Opened rows do not hash to the root.
        Merkle,
        /// An aggregator's check of a middle proof fails. Only `aggregate-prove` returns it.
        MiddleProof,
        /// A bit after the last nonce is set.
        NonceBlock,
        /// The last equation of the opening fails.
        OpeningFinal,
        /// The final point has a zero coordinate (the form near category 3).
        OpeningPoint,
        /// The last table is zero at the final point (the form near category 3).
        OpeningValue,
        /// A shard holds one key twice (guard; Register refuses such a list first).
        RepeatedKey,
        /// The sumcheck over the rows fails.
        Rows,
        /// The slices do not give the claimed value (the opening that the flat form shares).
        Slices,
        /// Word 0 of the statement is not 1 (guard).
        Statement,
        /// The statement has another length than the system's (guard).
        StatementLength,
        /// The first byte names no system of the class.
        SystemByte,
        /// The number of the table lies outside the stack (guard, reported as Encoding).
        TypeCode,
        /// The entry of an unused table lies among the columns of the message tables (guard; such a system
        /// does not load).
        UnusedCode,
    }

    /// The value of a number that is not zero.
    #[inline(always)]
    pub fn number(x: core::num::NonZeroU64) -> u64 {
        x.get()
    }

    /// The little-endian words of a whole number of words.
    pub fn words(b: &[u8]) -> Result<Vec<u64>, Error> {
        if !b.len().is_multiple_of(8) {
            return Err(Error::Encoding);
        }
        Ok(whole_words(b))
    }
    /// The little-endian words of the bytes, without the bytes after the last whole word.
    pub fn whole_words(b: &[u8]) -> Vec<u64> {
        of_eights(b.as_chunks().0)
    }
    fn of_eights(eights: &[[u8; 8]]) -> Vec<u64> {
        let mut out = Vec::with_capacity(eights.len());
        for i in 0..eights.len() {
            out.push(u64::from_le_bytes(eights[i]))
        }
        out
    }

    /// The layout of a witness (outer proof, section 5), in the order of the first eight words of a system's
    /// parameters.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Layout {
        /// The witness has 2^mu words.
        pub mu: usize,
        /// A bank has 2^lu instances.
        pub lu: usize,
        /// Banks of calls whose capacity lanes are zero but for lane 23. The pinned systems have none.
        pub nn: usize,
        /// Banks of calls.
        pub nb: usize,
        /// Banks of ANDs.
        pub na: usize,
        /// The row bits above the low five.
        pub mi: usize,
        /// The statement has room for 2^sl words.
        pub sl: usize,
        /// The last words, which are zero and not committed.
        pub cut: u64,
    }

    impl Layout {
        /// The largest mu that is read.
        pub const MAX_MU: u64 = 30;
        /// The layout in the first eight words.
        pub fn from_words(w: &[u64]) -> Result<Self, Error> {
            if w.len() < 8 {
                return Err(Error::Length);
            }
            check(w[0] <= Self::MAX_MU, Check::Layout)?;
            check(w[7] < 1u64 << w[0], Check::Layout)?;
            Ok(Self {
                mu: Self::size(w[0])?,
                lu: Self::size(w[1])?,
                nn: Self::size(w[2])?,
                nb: Self::size(w[3])?,
                na: Self::size(w[4])?,
                mi: Self::size(w[5])?,
                sl: Self::size(w[6])?,
                cut: w[7],
            })
        }
        /// A word as a size, refused if it does not fit.
        fn size(x: u64) -> Result<usize, Error> {
            if x as usize as u64 == x { Ok(x as usize) } else { Err(Error::Encoding) }
        }
        /// The words in use.
        pub fn top(&self) -> u64 {
            (1u64 << self.mu) - self.cut
        }
        /// The matrices have 2^m rows.
        pub fn m(&self) -> usize {
            self.mi + 5
        }
    }
}
