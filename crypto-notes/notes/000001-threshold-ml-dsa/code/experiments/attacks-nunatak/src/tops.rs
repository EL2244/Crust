//! The key from top values of psi'_B under two challenges on one xi'_B.
use crate::fit::Fit;
use crate::group::Host;
use crate::insider::{Batch, Insider};
use crate::ring::{centred, minus, s1_from_s2, scaled, times};
use crate::turns;
use mldsa::Poly;
use nunatak::Abort;
use nunatak::party::Approval;

/// The challenge and the top values of one message 2.
pub type Shown = (Poly, Vec<u32>);

/// A corrupt E1 starts attempt t, reads message 2 and closes the attempt.
pub fn shown(
    e1: &Insider,
    e2: &mut Host,
    approval: &mut Approval,
    batch: &Batch,
    t: usize,
    message: &[u8],
) -> Result<Shown, Abort> {
    let a = turns::start(e1, e2, approval, batch, t, message)?;
    a.close(e2, approval)?;
    Ok((a.at.c, a.tops))
}

/// s1 and the least number of pairs that gives it. In a pair on one xi'_B, 128 times the top values differ by
/// 16 (c - c') s2_B up to 127 (142 if only the dither is new), and s2_B is s2 less the two pieces of E1. Five of the
/// six polynomials of s2 and the whole t give s1.
pub fn key(e1: &Insider, pairs: &[(Shown, Shown)]) -> Option<(Vec<u32>, usize)> {
    let (mut fit, held) = (Fit::new(6), (0..3).filter(|&j| j != e1.number));
    let zero = vec![0; 1536];
    let less = held.fold(zero, |sum, j| minus(&sum, &e1.s2[j]));
    for (count, ((c, top), (c2, top2))) in pairs.iter().enumerate() {
        let d: Poly = minus(c, c2).try_into().unwrap();
        let gap = minus(&scaled(&minus(top2, top), 128), &scaled(&times(&d, &less), 16));
        fit.add(&centred(&d), &centred(&gap).iter().map(|&x| f64::from(x) / 16.0).collect::<Vec<f64>>());
        if let Some(s1) = s1_from_s2(&e1.public.a, &e1.t, &fit.rounded()) {
            return Some((s1, count + 1));
        }
    }
    None
}
