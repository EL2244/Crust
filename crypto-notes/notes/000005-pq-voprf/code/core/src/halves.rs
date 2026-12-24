//! Inner products on 32-bit parts, for q > 2^32. Such operands give vector products on aarch64.
use crate::zq::{Acc, Zq};
use alloc::vec::Vec;
use sylvanite_ct::wasm_barrier64;

/// The low 24 bits and the rest of each entry of a vector.
pub struct Halves {
    pub lo: Vec<u32>,
    pub hi: Vec<u32>,
}

/// The halves of the first n entries of a. Both fit if the entries are below 2^56.
pub fn split24(a: &[u64], n: usize) -> Halves {
    let mut lo = alloc::vec![0u32; n];
    let mut hi = alloc::vec![0u32; n];
    let mut i = 0;
    while i < n {
        lo[i] = (a[i] & 0xff_ffff) as u32;
        hi[i] = (a[i] >> 24) as u32;
        i += 1;
    }
    Halves { lo, hi }
}

#[inline(always)]
fn dot_parts(a0: &[u32], a1: &[u32], b0: &[u32], b1: &[u32]) -> Acc {
    let mut lo = 0;
    let mut mid = 0;
    let mut hi = 0;
    let mut i = 0;
    while i < a0.len() {
        let x0 = wasm_barrier64(a0[i] as u64);
        let x1 = a1[i] as u64;
        let y0 = b0[i] as u64;
        let y1 = b1[i] as u64;
        lo += x0 * y0;
        mid += x0 * y1 + x1 * y0;
        hi += x1 * y1;
        i += 1;
    }
    Acc { lo, mid, hi }
}

/// sum a[o + i] * b[i] mod q over i < n <= 2^15, for entries below 2^48.
pub fn dot_halves(z: &Zq, a: &Halves, o: usize, b: &Halves, n: usize) -> u64 {
    sylvanite_ct::avx2! { _ =>
        let e = o + n;
        z.fin(dot_parts(&a.lo[o..e], &a.hi[o..e], &b.lo[..n], &b.hi[..n]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_dot() {
        for q in [(1u64 << 32) + 1, 8185 << 32 | 1, 65535 << 32 | 1] {
            let z = Zq::new(q);
            let a: Vec<u64> = (0..1u64 << 16).map(|i| if i % 3 == 0 { q - 1 } else { i.wrapping_mul(0x9e3779b97f4a7c15) % q }).collect();
            let top = alloc::vec![q - 2; 1 << 15];
            let (h, t) = (split24(&a, a.len()), split24(&top, top.len()));
            assert_eq!(dot_halves(&z, &h, 5, &h, 131), z.dot(&a[5..136], &a));
            assert_eq!(dot_halves(&z, &t, 0, &t, 1 << 15), 1 << 17);
        }
    }
}
