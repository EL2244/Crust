//! The Reed-Solomon codes of the opening, read at the Johnson radius, and the bits of their rounds. The
//! agreement and the count `X` of bad fold challenges follow specs/aggregate-inner-proof.md, section 11.
//! The list size `L` is the Johnson bound at that agreement; section 11 names `L` but gives no formula.
//! For each level, `analyse` picks the multiplicity that balances the query round against the algebraic
//! rounds.
use super::*;

/// A code read at a fixed agreement, with the log2 values that its round errors use.
#[derive(Clone, Copy, Debug)]
pub struct Code {
    /// log2 of the agreement less one over the code length: the chance that one query passes a far word.
    pub log_alpha: f64,
    /// log2 of the list size `L` at the agreement, taken as at least 1.
    pub log_list: f64,
    /// log2 of the count `X` of bad fold challenges.
    pub log_exc: f64,
    /// The multiplicity, at least 3.
    pub m: usize,
}
/// log2 of the size of the challenge field.
pub(super) const FIELD_BITS: f64 = 64.0 * LIMBS as f64;
/// Reads a code of `2^log_msg` coefficients at rate `2^-r` and multiplicity `m`.
fn code(log_msg: usize, r: usize, m: usize) -> Code {
    let c = errors::code_at(log_msg, r, m as u64);
    Code { log_alpha: c.alpha.log2(), log_list: c.list.max(1.0).log2(), log_exc: c.log_exc, m }
}
/// Bits of the rounds that weaken as `m` grows: the folds, and then either the out-of-domain sample over
/// `ood` variables (when the list holds more than one word) or, if `ood` is `None`, the ring switch.
fn algebraic(c: &Code, ood: Option<usize>) -> f64 {
    let f = FIELD_BITS - lse(c.log_list + 1.0, c.log_exc);
    match ood {
        Some(v) if c.log_list > 0.0 => f.min(FIELD_BITS - (2.0 * c.log_list - 1.0 + v as f64)),
        None => f.min(FIELD_BITS - c.log_list - ring_log()),
        _ => f,
    }
}
/// Returns the code, with `m` from 3 to `most`, whose weaker round is strongest: the query round under a
/// nonce of `pow` bits, or the algebraic rounds. On a tie it keeps the smaller `m`.
pub(super) fn analyse(
    most: usize,
    log_msg: usize,
    r: usize,
    ood: Option<usize>,
    queries: usize,
    pow: u32,
) -> Code {
    let at = |m| {
        let c = code(log_msg, r, m);
        (pow as f64 - queries as f64 * c.log_alpha, algebraic(&c, ood), c)
    };
    // The query round gains bits as m grows and the algebraic rounds lose them, so a binary search finds the
    // largest m at which the query round is still the weaker; the best m is that one or the next.
    let (mut lo, mut hi) = (3, most);
    while lo < hi {
        let mid = (lo + hi).div_ceil(2);
        let x = at(mid);
        if x.0 <= x.1 { lo = mid } else { hi = mid - 1 }
    }
    let (a, b) = (at(lo), at((lo + 1).min(most)));
    if b.0.min(b.1) > a.0.min(a.1) { b.2 } else { a.2 }
}
