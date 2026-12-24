//! sample.
use crate::cosim::util::*;
use crate::sample::*;
use alloc::vec::Vec;

/// runs: 6
pub fn gaussians(x: &[u64; 16]) -> Vec<u64> {
    let l = [(9, 1), (9, 8), (1, 84)];
    let mut o = [0i64; 5];
    gauss(&l, &words(x[0], gauss_words(&l, 5)), &mut o);
    let mut r = unsigned(&o);
    let c = [(x[1] as u128) << 64 | x[2] as u128, (x[3] as u128) << 64, x[4] as u128];
    let mut k = [0i64; 3];
    coset(&l, 8, &c, &words(x[5], coset_words(&l, 3)), &mut k);
    r.extend_from_slice(&unsigned(&k));
    r
}

/// runs: 12
pub fn small(x: &[u64; 16]) -> Vec<u64> {
    let mut o = [0i64; 20];
    cbd2(x, &mut o);
    let mut r = unsigned(&o);
    let mut b = [0u64; 70];
    bits(x, &mut b);
    r.extend_from_slice(&b);
    let mut v = [0u32, 1, 2, 3, 4, 5, 6];
    shuffle(x, &mut v);
    r.extend_from_slice(&[v[0] as u64, v[3] as u64, v[5] as u64, v[6] as u64]);
    r
}
