//! sum.
use crate::cosim::scheme::Draws;
use crate::scheme::*;
use crate::sum;
use alloc::vec::Vec;

/// runs: 2
pub fn values(x: &[u64; 16]) -> Vec<u64> {
    let code = 13;
    let mut rng = Draws { seed: x[1], left: 1 };
    let Ok((sk, _)) = generate_with::<Plain, Draws>(code, &mut rng) else { panic!() };
    let Ok(ev) = Plain::evaluator(code, &Plain::evaluation_key(&sk)) else { panic!() };
    let (a, b) = (sum::server(&sk), sum::evaluator(&ev));
    let mut out = a.to_vec();
    out.extend_from_slice(&b);
    out.extend_from_slice(&[sum::same(&a, &a) as u64, sum::same(&a, &b) as u64]);
    out
}
