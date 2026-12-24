#![no_std]
//! A sample for cmov.sh, after j_keyTrip of the prints for ML-DSA-44 and -87: LLVM turns a selection in its loop into a jump.
const P: u64 = 0x3cb0d0799;
fn csub(x: u64) -> u64 { let c = x.wrapping_sub(P); c.wrapping_add(P & (c >> 63).wrapping_neg()) }
#[no_mangle]
pub fn sample(a: &mut [u64], s: &[u64; 300], d: &[usize; 2]) {
    for k in 0..100 {
        let (u, w) = (csub(s[3 * k] + s[3 * k + 1]), csub(s[3 * k + 2] + s[3 * k + 2]));
        a[d[0] + k] = u;
        a[d[1] + k] = csub(csub(csub(u + s[3 * k + 1]) + csub(w + w)) + P - 2);
    }
}
