use super::*;

use crate::params::HW;
use crate::params::FP_BYTES;
/// A check hash of the wrong length, which Finalize refuses earlier.
/// runs: 1
pub fn check_length(x: &[u64; 16]) -> Vec<u64> {
    let cx = Ctx::new(&crate::suites::P192T);
    let one = alloc::vec![cx.fc.one; 1];
    let st = State { kid: [x[0]; HW], info: Vec::new(), inputs: Vec::new(), src: alloc::vec![0; 1], blind: one.clone(), ct: Vec::new() };
    [check_ok(&cx, &st, &one, &[0; FP_BYTES + 1]) as u64].to_vec()
}
