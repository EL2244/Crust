use super::*;

/// runs: 4
pub fn whole_words(x: &[u64; 16]) -> Vec<u64> {
    let v = [x[0] >> 32, x[1] >> 32, x[2] >> 32, x[3] >> 32];
    let mut out = [[0; 4]; 1];
    pack_lanes(32, &vec![vec![v; 1]; 2], 0, &mut out);
    out[0].to_vec()
}
