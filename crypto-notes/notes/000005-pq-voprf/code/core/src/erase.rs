//! Overwriting secrets with zeros.

use crate::params::{DIGEST_BYTES, FP_LIMBS, HW};
use crate::params_ctx::F;
use crate::xof::Digest;
use alloc::vec::Vec;
use sylvanite_ct::keep;

pub fn bytes(x: &mut [u8]) {
    x.fill(0);
    keep(x);
}

pub fn words32(x: &mut [u32]) {
    x.fill(0);
    keep(x);
}

pub fn words(x: &mut [u64]) {
    x.fill(0);
    keep(x);
}

pub fn digests(x: &mut [Digest]) {
    x.fill([0; HW]);
    keep(x);
}

pub fn outputs(x: &mut [[u8; DIGEST_BYTES]]) {
    x.fill([0; DIGEST_BYTES]);
    keep(x);
}

pub fn elements(x: &mut [F]) {
    let mut i = 0;
    while i < x.len() {
        x[i].v = [0; FP_LIMBS];
        i += 1;
    }
    keep(x);
}

pub fn strings(x: &mut [Vec<u8>]) {
    let mut i = 0;
    while i < x.len() {
        bytes(&mut x[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The compiler may drop stores to a block that is freed next. The kernel shows what the block then holds.
    #[test]
    #[cfg(target_os = "linux")]
    fn stores_before_a_free_are_kept() {
        extern crate std;
        use std::os::unix::fs::FileExt;
        let memory = std::fs::File::open("/proc/self/mem").unwrap();
        macro_rules! left {
            ($erase:expr, $x:expr, $n:expr) => {{
                let mut v = alloc::boxed::Box::new([$x; $n]);
                let at = core::hint::black_box(&mut *v).as_ptr() as u64;
                $erase(&mut v[..]);
                drop(v);
                // The allocator may write to the start of the block.
                let mut b = [0; 16];
                memory.read_exact_at(&mut b, at + 32).unwrap();
                b == [255; 16]
            }};
        }
        assert!(left!(|_| (), u8::MAX, 64));
        let found = [left!(bytes, u8::MAX, 64), left!(words32, u32::MAX, 16), left!(words, u64::MAX, 8), left!(digests, [u64::MAX; HW], 2),
            left!(outputs, [u8::MAX; DIGEST_BYTES], 2), left!(elements, F { v: [u32::MAX; FP_LIMBS] }, 2)];
        assert_eq!(found, [false; 6]);
    }
}
