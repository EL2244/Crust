//! The calls that the Verus-proved code makes of the byte wipe and the declassification marker,
//! whose contracts are trusted, and a wipe-on-drop byte buffer, whose `Drop` is trusted.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `N` secret bytes, wiped on drop, so on every path out of a function, unwinding included.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[repr(transparent)]
pub(crate) struct SecretBuf<const N: usize> {
    /// The bytes; filled and read in place, never copied out by value.
    pub(crate) b: [u8; N],
}

// Trusted: calls `wipe_bytes`; Verus does not see the impl.
#[cfg_attr(verus_keep_ghost, verus_verify(external))]
impl<const N: usize> Drop for SecretBuf<N> {
    fn drop(&mut self) {
        wipe_bytes(&mut self.b);
    }
}

impl<const N: usize> SecretBuf<N> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.b@ == Seq::new(N as nat, |i: int| 0u8)))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) const fn zeroed() -> Self {
        let r = Self { b: [0u8; N] };
        proof! {
            assert(r.b@ =~= Seq::new(N as nat, |i: int| 0u8));
        }
        r
    }
}

/// Overwrites `bytes` with zeros by stores that are not elided ([`crate::secret`]).
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(bytes)@.len() == old(bytes)@.len(),
        forall|p: int| 0 <= p < final(bytes)@.len() ==> #[trigger] final(bytes)@[p] == 0u8,
))]
#[inline]
pub(crate) fn wipe_bytes(bytes: &mut [u8]) {
    crate::secret::wipe_bytes(bytes);
}

/// Declares `bytes` public ([`crate::ct::audit`]): `seedA`, the public key with its hash, and the
/// ciphertext that encapsulation returns.
#[cfg_attr(verus_keep_ghost, verus_spec)]
#[inline]
pub(crate) fn declassify(bytes: &[u8]) {
    crate::ct::audit::declassify(bytes);
}
