use super::*;

/// runs: 1
pub fn two_columns(x: &[u64; 16]) -> Vec<u64> {
    let mut cx = Ctx::new(&crate::suites::toy(13));
    cx.s.m = 2;
    cx.s.deg = 2;
    diagonal(&cx, x)
}
