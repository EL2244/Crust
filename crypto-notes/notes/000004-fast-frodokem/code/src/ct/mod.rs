//! Constant-time primitives: the way secret data is allowed to influence which value is
//! chosen or compared.
//!
//! Code in this crate must never branch on a secret, never index memory by a secret, and never
//! divide by or shift by a secret. Instead it obtains a [`Choice`] from a predicate
//! ([`is_zero_u64`], [`bytes_eq`]), combines choices with `!`, `&`, `|`, `^`, and turns one into
//! a `bool` with [`Choice::declassify`] only where the protocol makes the condition public.
//!
//! The mask formulas are AWS-LC's (`crypto/internal.h`). Every mask is passed through the value
//! barrier in [`barrier`] as it is created, so LLVM cannot know it is a `0`/`!0` mask and cannot
//! rewrite the bitwise arithmetic that uses it into a `select` or a jump. See that module for the
//! argument and its limits.
//!
//! This module cannot make the *inputs* secret-independent: a `bool` computed with an ordinary
//! `<` on secrets has already been through whatever code the compiler chose. Predicates on
//! secrets therefore start from words; [`Choice::from_bool`] is for conditions that are public
//! or were produced arithmetically (carry and borrow bits).
//!
//! Lengths of slices are always treated as public.

use core::fmt;
use core::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Not};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) mod audit;
pub mod barrier;

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub use barrier::{fenced_u64, value_barrier_u32, value_barrier_u64, value_barrier_usize};

// The barrier on a `u64` goes through a `usize`, which has 64 bits on the supported targets.
const _: () = assert!(usize::BITS == u64::BITS);

/// A boolean derived from secret data: a full-width mask, all ones for true and all zeros for
/// false, made through the [value barrier](barrier).
///
/// It has no `PartialEq` and no conversion to `bool` other than [`Choice::declassify`], and
/// `Debug` never prints the value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
#[repr(transparent)]
#[must_use]
pub struct Choice(u64);

#[cfg(verus_keep_ghost)]
verus! {

impl Choice {
    /// The condition this choice holds. Every constructor makes a non-zero mask all ones.
    pub closed spec fn as_bool(self) -> bool {
        self.0 != 0
    }
}

} // verus!

impl Choice {
    /// Converts a `bool` into a `Choice`.
    ///
    /// For public conditions and for carry or borrow bits, never for the result of an ordinary
    /// comparison of secrets.
    #[inline]
    pub fn from_bool(bit: bool) -> Self {
        Self(value_barrier_u64(u64::from(bit).wrapping_neg()))
    }

    /// Makes a secret-derived condition public, returning it as a `bool`.
    ///
    /// As AWS-LC's `constant_time_declassify_w`, correct only where the condition may be
    /// revealed. The value passes through [`fenced_u64`], so that the compiler cannot hoist the
    /// eventual branch above the computation that produced it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.as_bool()))]
    #[inline]
    #[must_use]
    pub fn declassify(self) -> bool {
        audit::declassify_word(fenced_u64(self.0)) != 0
    }
}

impl fmt::Debug for Choice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Choice(<secret>)")
    }
}

impl Not for Choice {
    type Output = Self;
    #[inline]
    fn not(self) -> Self {
        Self(!self.0)
    }
}

impl BitAnd for Choice {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for Choice {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

impl BitOr for Choice {
    type Output = Self;
    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for Choice {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitXor for Choice {
    type Output = Self;
    #[inline]
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl BitXorAssign for Choice {
    #[inline]
    fn bitxor_assign(&mut self, rhs: Self) {
        self.0 ^= rhs.0;
    }
}

// The formulas are AWS-LC's `constant_time_msb_w` and `constant_time_is_zero_w`.

/// Copies the most significant bit of `a` into every bit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if a >> 63 == 1 { u64::MAX } else { 0 }),
))]
#[inline(always)]
const fn msb_mask(a: u64) -> u64 {
    let r = 0u64.wrapping_sub(a >> 63);
    proof! {
        assert(r == (if a >> 63 == 1 { u64::MAX } else { 0 })) by (bit_vector)
            requires
                r == 0u64.wrapping_sub(a >> 63),
        ;
    }
    r
}

/// All ones if `a == 0`, all zeros otherwise.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (if a == 0 { u64::MAX } else { 0 }),
))]
#[inline(always)]
const fn zero_mask(a: u64) -> u64 {
    // msb(!a & (a - 1)) is set iff a == 0: for a == 0 both factors are all
    // ones; for a != 0 with msb(a) set, !a clears it; for a != 0 with msb(a)
    // clear, a - 1 does not borrow into the top bit.
    let t = !a & a.wrapping_sub(1);
    proof! {
        assert((t >> 63 == 1) == (a == 0)) by (bit_vector)
            requires
                t == !a & a.wrapping_sub(1),
        ;
    }
    msb_mask(t)
}

/// `a == 0`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.as_bool() == (a == 0)))]
#[inline]
pub fn is_zero_u64(a: u64) -> Choice {
    Choice(value_barrier_u64(zero_mask(a)))
}

/// `a == b` for byte strings, examining every byte (AWS-LC's `CRYPTO_memcmp`).
///
/// Lengths are public: if `a.len() != b.len()` the strings are unequal and a
/// false [`Choice`] is returned immediately. Otherwise the running time
/// depends only on the length, never on the contents or on where they differ.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.as_bool() == (a@ == b@)))]
#[inline]
pub fn bytes_eq(a: &[u8], b: &[u8]) -> Choice {
    let n = a.len();
    if n != b.len() {
        // The tuple constructor, because Verus reads it.
        return Choice(0);
    }
    // `b` cut to the length it already has, so that no bounds check survives into the loop.
    let same = &b[0..n];
    proof! {
        assert(same@ =~= b@);
    }
    let mut acc = 0u8;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            a@.len() == n,
            same@.len() == n,
            same@ == b@,
            (acc == 0) == (forall|t: int| 0 <= t < i ==> #[trigger] a@[t] == same@[t]),
        decreases n - i,
    ))]
    while i < n {
        acc = fold_diff(acc, a[i], same[i]);
        i += 1;
    }
    proof! {
        if acc == 0 {
            assert(a@ =~= b@);
        } else {
            let t = choose|t: int| 0 <= t < n && #[trigger] a@[t] != same@[t];
            assert(a@[t] != b@[t]);
        }
    }
    is_zero_u64(u64::from(acc))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r == 0) == (acc == 0 && a == b),
))]
#[inline(always)]
const fn fold_diff(acc: u8, a: u8, b: u8) -> u8 {
    let r = acc | (a ^ b);
    proof! {
        assert((r == 0u8) == (acc == 0u8 && a == b)) by (bit_vector)
            requires
                r == acc | (a ^ b),
        ;
    }
    r
}
