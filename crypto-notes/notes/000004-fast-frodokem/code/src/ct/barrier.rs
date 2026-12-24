//! The value barrier, on which [`crate::ct`] is built.
//!
//! LLVM may rewrite mask arithmetic such as `(m & a) | (!m & b)` into an IR
//! `select`, and lower that to a conditional branch, when it can prove `m` is
//! all-ones or all-zeros. A value that comes out of an inline-assembly block is
//! opaque to LLVM, so passing each freshly made mask through an empty block
//! keeps the code that consumes it branch-free.
//! `core::hint::black_box` is not used: its documentation disclaims any
//! guarantee and permits it to be a no-op.
//!
//! The barrier does not hide a value from the code before it: LLVM may read the
//! arithmetic that forms a mask as a `select` on the secret and lower that to a
//! branch. `tools/ct` tests four builds for that, none of them profile-guided.
//!
//! The empty blocks are declared `pure, nomem, nostack, preserves_flags`, so
//! the optimizer may delete, merge, hoist or delay them; bytes that a
//! comparison has loaded can stay in registers or on the stack after their
//! buffer is wiped. What it may not do is look through a barrier.
//!
//! Under Kani and Miri the barrier is the identity function, which is its
//! functional specification; to the Verus proofs [`value_barrier_u64`],
//! [`value_barrier_u32`] and [`fenced_u64`] are that specification taken on trust.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Returns `x` unchanged while making its value opaque to the optimizer.
// Trusted by the Verus proofs: the block emits no instruction, so this is the identity.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == x))]
#[inline(always)]
#[must_use]
pub fn value_barrier_u64(x: u64) -> u64 {
    value_barrier_usize(x as usize) as u64
}

/// Returns `x` unchanged while making its value opaque to the optimizer.
// Trusted by the Verus proofs, as `value_barrier_u64` is: the same block, so the identity.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == x))]
#[inline(always)]
#[must_use]
#[allow(clippy::cast_possible_truncation)] // the block leaves the register unchanged, so the low half is still `x`
pub fn value_barrier_u32(x: u32) -> u32 {
    value_barrier_usize(x as usize) as u32
}

/// As [`value_barrier_u64`], for a value made of loaded words that goes on to an address or a
/// jump. On x86-64 an `LFENCE` stands between (`tools/reload`).
// Trusted by the Verus proofs: the block changes no register, so this is the identity.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == x))]
#[inline(always)]
#[must_use]
pub fn fenced_u64(x: u64) -> u64 {
    #[cfg(all(target_arch = "x86_64", not(any(kani, miri))))]
    {
        let mut x = x;
        // SAFETY: a fence has no effect on registers, memory or flags.
        unsafe {
            core::arch::asm!(
                "lfence /* {x} */",
                x = inout(reg) x,
                options(nomem, nostack, preserves_flags),
            );
        }
        x
    }
    #[cfg(not(all(target_arch = "x86_64", not(any(kani, miri)))))]
    {
        value_barrier_u64(x)
    }
}

/// Returns `x` unchanged while making its value opaque to the optimizer.
#[inline(always)]
#[must_use]
pub fn value_barrier_usize(x: usize) -> usize {
    #[cfg(not(any(kani, miri)))]
    {
        let mut x = x;
        // SAFETY: the template is only an assembler comment, so the block
        // executes no instructions; it declares no memory, stack or flag
        // effects and has none. Its sole effect is that `x` is treated as an
        // output of the block.
        unsafe {
            core::arch::asm!(
                "/* {x} */",
                x = inout(reg) x,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        x
    }
    #[cfg(any(kani, miri))]
    {
        x
    }
}
