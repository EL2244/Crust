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

/// Bytes of stack wiped after a step, after a reply of key generation, a recovery or a new device's repair call, and
/// after a short step.
pub(crate) const STEP: usize = 256 * 1024;
pub(crate) const DEEP: usize = 640 * 1024;
pub(crate) const SMALL: usize = 16 * 1024;
/// The same after a step that verifies a signature. Verify reaches 340 KiB deep under incremental compilation.
pub(crate) const VERIFYING: usize = 384 * 1024;

/// The secrets that a step forms on this thread, in windows of 32 bytes, while a test of the stack asks for them.
#[cfg(test)]
pub(crate) mod noted {
    use std::cell::RefCell;
    thread_local! {
        pub(crate) static ALL: RefCell<Option<Vec<Vec<u8>>>> = const { RefCell::new(None) };
    }
    /// A window begins at each eighth byte.
    pub(crate) fn bytes(b: &[u8]) {
        let windows = b.windows(32).step_by(8).map(<[u8]>::to_vec);
        ALL.with_borrow_mut(|all| all.as_mut().map(|all| all.extend(windows)));
    }
    /// The output of a hash, less the digest cm, which heads a commitment and is sent.
    pub(crate) fn hashed(input: &[u8], out: &[u8]) {
        bytes(&out[64 * usize::from(input[..64].windows(7).any(|w| w == b"/commit"))..]);
    }
    /// Windows of mostly zeros are left out, since public values hold them too.
    pub(crate) fn polys(v: &[[i32; 256]]) {
        let dense = v.iter().flat_map(|p| p.chunks(8)).filter(|w| w.iter().filter(|&&x| x != 0).count() > 5);
        let windows = dense.map(|w| w.iter().flat_map(|x| x.to_le_bytes()).collect());
        ALL.with_borrow_mut(|all| all.as_mut().map(|all| all.extend(windows)));
    }
}

#[cfg(test)]
mod tests {
    use super::same;

    #[test]
    fn same_reads_each_bit_and_the_length() {
        let a: Vec<u8> = (0..65).collect();
        assert!(same(&a, &a.clone()) && same(&[], &[]) && !same(&a, &a[..64]));
        for bit in 0..8 * a.len() {
            let mut b = a.clone();
            b[bit / 8] ^= 1 << (bit % 8);
            assert!(!same(&a, &b));
        }
    }
}
