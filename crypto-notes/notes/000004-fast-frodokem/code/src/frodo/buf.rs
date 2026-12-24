//! The buffers that hold secrets, each wiped when it is dropped.

use crate::secret::wipe_lanes;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unused bytes before those of a [`Heap`]. An allocator keeps its links at the ends of free blocks
/// and may follow them ahead of its test whether a neighbouring block is free.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const HEAD: usize = 32;

/// Unused bytes after those of a [`Heap`].
#[cfg_attr(verus_keep_ghost, verus_spec)]
const TAIL: usize = 8;

/// Bytes on the heap, allocated once at their final length and wiped on drop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Heap {
    /// The vector never grows, so no copy is left behind by a reallocation.
    v: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for Heap {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        if self.v@.len() < HEAD + TAIL { Seq::empty() } else { self.v@.subrange(HEAD as int, self.v@.len() - TAIL) }
    }
}

} // verus!

// Trusted: Verus does not see the impl. On large buffers `memset` is faster than
// `secret::wipe_bytes`; the barrier after it keeps the stores.
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
impl Drop for Heap {
    fn drop(&mut self) {
        let bytes = self.v.as_mut_slice();
        bytes.fill(0);
        zeroize::optimization_barrier(bytes);
    }
}

impl Heap {
    /// `len` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            len <= 0x10_0000,
        ensures
            r@.len() == len,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) fn new(len: usize) -> Self {
        Self {
            v: alloc::vec![0; HEAD + len + TAIL],
        }
    }

    /// Where the bytes begin, and how many they are.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == (if self.v@.len() < HEAD + TAIL { (0usize, 0usize) } else { (HEAD, (self.v@.len() - HEAD - TAIL) as usize) }),
    ))]
    #[inline(always)]
    fn span(&self) -> (usize, usize) {
        let all = self.v.as_slice().len();
        if all < HEAD + TAIL {
            (0, 0)
        } else {
            (HEAD, all - HEAD - TAIL)
        }
    }

    /// The bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self@))]
    #[must_use]
    #[inline(always)]
    pub(crate) fn bytes(&self) -> &[u8] {
        let (head, len) = self.span();
        let (_, rest) = self.v.as_slice().split_at(head);
        let (r, _) = rest.split_at(len);
        proof! {
            assert(r@ =~= self@);
        }
        r
    }

    /// The bytes, to write.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r@ == old(self)@,
            final(r)@.len() == r@.len() ==> final(r)@ =~= final(self)@,
    ))]
    #[must_use]
    #[inline(always)]
    pub(crate) fn bytes_mut(&mut self) -> &mut [u8] {
        let (head, len) = self.span();
        let (_, rest) = self.v.as_mut_slice().split_at_mut(head);
        let (r, _) = rest.split_at_mut(len);
        proof! {
            assert(r@ =~= old(self)@);
        }
        r
    }
}

/// The lanes of one or more Keccak states, wiped on drop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Lanes<const N: usize> {
    /// The lanes; worked in place, never copied out by value.
    pub(crate) a: [u64; N],
}

/// One Keccak state.
pub(crate) type State = Lanes<25>;

// Trusted: calls `wipe_lanes`; Verus does not see the impl.
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
impl<const N: usize> Drop for Lanes<N> {
    fn drop(&mut self) {
        wipe_lanes(&mut self.a);
    }
}

impl<const N: usize> Lanes<N> {
    /// Zeros, which a sponge starts from.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures N == 25 ==> r.a@ == crate::sha3::spec::zero_lanes()))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    #[inline(always)]
    pub(crate) fn zeroed() -> Self {
        let r = Self { a: [0; N] };
        proof! {
            assert(N == 25 ==> r.a@ =~= crate::sha3::spec::zero_lanes());
        }
        r
    }
}

/// Bytes that [`aligned`] may skip.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const ALIGN_SLACK: usize = 63;

/// The address of `v`.
// Trusted by the Verus proofs: nothing is claimed of the value.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[inline(always)]
fn address(v: &[u8]) -> usize {
    v.as_ptr().addr()
}

/// All but [`ALIGN_SLACK`] of the bytes of `v`, from a 64-byte boundary. Vector loads and stores
/// are faster when they do not cross a cache line.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        ALIGN_SLACK <= old(v)@.len(),
    ensures
        r@.len() == old(v)@.len() - ALIGN_SLACK,
))]
#[inline]
pub(crate) fn aligned(v: &mut [u8]) -> &mut [u8] {
    let len = v.len() - ALIGN_SLACK;
    let lead = (64 - address(v) % 64) % 64;
    let (_, rest) = v.split_at_mut(lead);
    let (r, _) = rest.split_at_mut(len);
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_ends_of_a_block_stay_unused() {
        for len in [0, 1, 16, 24, 32, 19_888] {
            let mut heap = Heap::new(len);
            heap.bytes_mut().fill(0xff);
            let (block, bytes) = (heap.v.as_ptr_range(), heap.bytes().as_ptr_range());
            assert_eq!(bytes.start.addr() - block.start.addr(), 32);
            assert_eq!(block.end.addr() - bytes.end.addr(), 8);
            assert_eq!(heap.v.iter().filter(|&&b| b != 0).count(), len);
        }
    }

    #[test]
    fn a_block_without_room_for_its_ends_is_empty() {
        let mut heap = Heap {
            v: alloc::vec![1; HEAD + TAIL - 1],
        };
        assert!(heap.bytes().is_empty() && heap.bytes_mut().is_empty());
    }
}
