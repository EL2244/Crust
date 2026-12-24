//! The prover of the bound form, whose proof stays secret until its seal opens. It computes what prove computes, and
//! opens nothing.
use super::Claim;
use super::LEVELS;
use super::Statement;
use super::WIDTH;
use super::Witness;
use crate::field::Fe;
use crate::hash::Digest;
use crate::params::Derived;
use crate::params::FOLD;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The folding, as in prove.
pub fn prove(
    d: &Derived,
    st: Statement,
    w: Witness,
    entries: &[i128],
    masked: &[i128],
    fold: &[Fe],
) -> Zeroizing<[Fe; FOLD]> {
    let (h, b) = super::first(st, &Zeroizing::new(super::as_bytes(masked)));
    let (b, x) = (Zeroizing::new(b), Zeroizing::new(super::lift(entries)));
    let mut kappa = Zeroizing::new(Vec::with_capacity(w.kappa.len()));
    let mut sums = Zeroizing::new(Vec::with_capacity(w.sums.len()));
    for t in 0..w.kappa.len() {
        kappa.push(Fe::signed(w.kappa[t] as i128));
    }
    for l in 0..w.sums.len() {
        sums.push(Fe::small(w.sums[l] as u64));
    }
    self::fold(super::claim(d, st, &b, &x, &kappa, &sums, fold[2 * LEVELS]), h, fold)
}

/// The folding of a claim.
pub(super) fn fold(mut c: Claim, mut h: Digest, fold: &[Fe]) -> Zeroizing<[Fe; FOLD]> {
    c.x.resize(WIDTH, Fe::ZERO);
    c.y.resize(WIDTH, Fe::ZERO);
    let mut out = Zeroizing::new([Fe::ZERO; FOLD]);
    for l in 0..LEVELS {
        let m = WIDTH >> (l + 1);
        let (mut at0, mut at2) = (Fe::ZERO, Fe::ZERO);
        for i in 0..m {
            let (dx, dy) = (c.x[m + i] - c.x[i], c.y[m + i] - c.y[i]);
            at0 = at0 + c.x[i] * c.y[i];
            at2 = at2 + (c.x[m + i] + dx) * (c.y[m + i] + dy);
            c.x[m + i] = dx;
            c.y[m + i] = dy;
        }
        out[2 * l] = at0 - fold[2 * l];
        out[2 * l + 1] = at2 - fold[2 * l + 1];
        let coin = super::level(l, &mut h, out[2 * l], out[2 * l + 1]);
        for i in 0..m {
            c.x[i] = c.x[i] + coin * c.x[m + i];
            c.y[i] = c.y[i] + coin * c.y[m + i];
        }
    }
    out[2 * LEVELS] = c.x[0];
    h.zeroize();
    out
}
