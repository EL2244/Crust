//! Holders of secrets, which write zeros over their content when they are dropped, and comparisons with no early exit.
use core::hint::black_box;
use zeroize::Zeroize;

/// A secret on the heap, so that a move leaves no copy. A vector must have its whole room before a secret enters it.
pub(crate) struct Wiped<T: Zeroize>(pub Box<T>);
impl<T: Zeroize> Wiped<T> {
    /// Takes a value that holds no secret yet, or a vector, whose bytes do not move.
    pub(crate) fn new(zero: T) -> Self {
        Self(Box::new(zero))
    }
}
impl<T: Zeroize> Drop for Wiped<T> {
    fn drop(&mut self) {
        self.0.zeroize()
    }
}
/// The N bytes of a secret from place at on.
pub(crate) fn cut<const N: usize>(bytes: &[u8], at: usize) -> Wiped<[u8; N]> {
    let mut out = Wiped::new([0; N]);
    out.0.copy_from_slice(&bytes[at..at + N]);
    out
}
/// Whether two strings are equal, with no early exit on their bytes. The verdict is public.
pub(crate) fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut d = 0;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    ct::open(black_box(d) == 0)
}
/// Sets out to out xor x, for strings of one length.
pub(crate) fn xor(out: &mut [u8], x: &[u8]) {
    for i in 0..out.len() {
        out[i] ^= x[i];
    }
}

/// Bytes of stack wiped after a step, and after a deeper call, such as a recovery or a key generation reply.
pub(crate) const STEP: usize = 256 * 1024;
pub(crate) const DEEP: usize = 640 * 1024;

#[cfg(feature = "trial-rows")]
pub mod units;
