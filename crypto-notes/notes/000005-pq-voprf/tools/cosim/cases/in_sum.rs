use super::*;

/// A length that four does not divide.
/// runs: 2
pub fn tail(x: &[u64; 16]) -> Vec<u64> {
    let mut s = [x[0]; 8];
    words32(&mut s, &[x[1] as u32; 5]);
    s.to_vec()
}
