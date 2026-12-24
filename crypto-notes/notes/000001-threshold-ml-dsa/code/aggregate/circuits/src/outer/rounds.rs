//! Plain rounds of a sumcheck (aggregate-inner-proof.md, section 1).
use super::context::Ctx;
use super::transcript::Verifier;

/// `n` rounds of degree 2, highest coordinate first, in a loop named `site`. It updates the claim and returns
/// the challenges lowest coordinate first.
pub fn plain<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    site: &'static str,
    claim: &mut C::V,
    n: usize,
) -> Vec<C::V> {
    let mut out = c.each(site, n, |c, _| {
        let m = tr.read_es(c, 2);
        let r = tr.chal(c);
        let a = c.mul(&r, &m[1]);
        let a = c.mul(&r, &c.add(&c.add(&a, &m[1]), claim));
        *claim = c.add(&a, &m[0]);
        r
    });
    out.reverse();
    out
}
