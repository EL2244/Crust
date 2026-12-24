//! Constant-time helpers.

use std::hint::black_box;

/// Compares two byte strings without revealing where they differ.
pub fn eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && black_box(a.iter().zip(b).fold(0, |acc, (x, y)| acc | (x ^ y))) == 0
}

/// All ones if `bit` is set, otherwise zero.
#[inline]
pub fn mask(bit: bool) -> u64 {
    black_box(u64::from(bit)).wrapping_neg()
}

/// Overwrites `secret` in a way the optimiser does not remove.
pub fn wipe<T: Copy + Default>(secret: &mut [T]) {
    secret.fill(T::default());
    // SAFETY: the block is empty; it only makes the compiler assume that the buffer is read.
    unsafe { std::arch::asm!("/* {0} */", in(reg) secret.as_ptr(), options(nostack, readonly)) };
}

/// Returns both slices once the loads of their addresses have completed. On Zen 3 and Zen 4 the time
/// can otherwise follow another word, as if the load briefly forwarded it (note 000002, "Loaded words").
#[inline(always)]
pub fn settled<'a, 'b, T>(target: &'a mut [T], source: &'b [T]) -> (&'a mut [T], &'b [T]) {
    if cfg!(taint) {
        return (target, source);
    }
    let (mut to, mut from) = (target.as_mut_ptr(), source.as_ptr());
    // SAFETY: the fence leaves both registers as they are, so these are the slices passed in.
    unsafe {
        std::arch::asm!(
            "lfence /* {} {} */",
            inout(reg) to,
            inout(reg) from,
            options(nomem, nostack, preserves_flags)
        );
        (std::slice::from_raw_parts_mut(to, target.len()), std::slice::from_raw_parts(from, source.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn differences_do_not_cancel() {
        assert!(eq(&[1, 2], &[1, 2]) && eq(&[], &[]));
        assert!(!eq(&[1, 2], &[0, 3]) && !eq(&[1, 2], &[1, 3]) && !eq(&[1, 2], &[1]));
    }
}
