//! Byte-slice copy and clear written as plain index loops.
//!
//! These are used instead of `copy_from_slice` / `fill` so that the code the Kani harnesses
//! and the Verus proofs see is a bounds-checked loop, with no `copy_nonoverlapping` /
//! `write_bytes` intrinsics in between. The optimizer recognizes the loops and emits the same
//! code it would for the library methods. [`copy_at`] takes the whole destination and an
//! offset rather than a sub-slice, since the prover has no model of a mutable sub-slice.
//!
//! No function here is a zeroization primitive: the stores are ordinary and
//! may be elided when dead. Secrets are wiped through [`crate::secret`].

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Sets every byte of `dst` to zero (as ordinary, elidable stores).
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| 0 <= k < old(dst)@.len() ==> #[trigger] final(dst)@[k] == 0u8,
))]
#[inline(always)]
pub(crate) fn clear(dst: &mut [u8]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= dst@.len() == old(dst)@.len(),
            forall|k: int| 0 <= k < i ==> dst@[k] == 0u8,
        decreases dst@.len() - i,
    ))]
    while i < dst.len() {
        dst[i] = 0;
        i += 1;
    }
}

/// `dst[to..to + src.len()] = src`, the rest of `dst` untouched. Lengths and
/// offsets are public.
///
/// # Panics
///
/// If `to + src.len()` exceeds `dst.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        to + src.len() <= old(dst).len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        final(dst)@ =~= old(dst)@.take(to as int) + src@ + old(dst)@.skip(to + src@.len()),
))]
#[inline(always)]
pub(crate) fn copy_at(dst: &mut [u8], to: usize, src: &[u8]) {
    let (_, tail) = dst.split_at_mut(to);
    let (window, _) = tail.split_at_mut(src.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= src.len() == window.len(),
            forall|k: int| 0 <= k < i ==> window@[k] == src@[k],
        decreases src.len() - i,
    ))]
    while i < src.len() {
        window[i] = src[i];
        i += 1;
    }
    proof! {
        assert(window@ =~= src@);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copy_and_clear() {
        let mut d = [0u8; 5];
        copy_at(&mut d, 1, &[7, 8, 9]);
        assert_eq!(d, [0, 7, 8, 9, 0]);
        clear(&mut d[2..]);
        assert_eq!(d, [0, 7, 0, 0, 0]);
        clear(&mut []);
    }

    #[test]
    #[should_panic(expected = "mid > len")]
    fn copy_at_rejects_overrun() {
        copy_at(&mut [0u8; 2], 1, &[1, 2]);
    }

    #[test]
    #[should_panic(expected = "mid > len")]
    fn copy_at_rejects_offset_past_the_end() {
        copy_at(&mut [0u8; 2], 3, &[]);
    }
}
