//! R7's parts (aggregate-inner-proof.md, section 6): the bound on the count s, and the sum of chi^x over the
//! slots from SPARE up to s.

use super::*;

/// s <= 2^lj for s given by its lj + 1 bits: with the top bit set, every lower bit is zero.
pub(crate) fn s_at_most_j<C: Ctx>(c: &mut C, s_bits: &[C::V]) {
    let lj = s_bits.len() - 1;
    for i in 0..lj {
        let z = c.mul(&s_bits[lj], &s_bits[i]);
        c.assert_zero(&z, "rows: more signers than slots")
    }
}
/// cR = sum_(SPARE <= x < s) eq(p, x) chi^x, from the bits of s. In characteristic 2 the sum over x < SPARE, which
/// the last step adds, cancels the same terms of the sum over x < s.
pub(crate) fn prefix_sum_from<C: Ctx>(c: &mut C, p: &[C::V], chi: &C::V, s_bits: &[C::V]) -> C::V {
    let n = p.len();
    let one = c.one();
    // f_i(0) = 1 + p_i and f_i(1) = p_i chi^(2^i).
    let mut pw = chi.clone();
    let mut f0 = vec![];
    let mut f1 = vec![];
    c.each("prefix powers", n, |c, i| {
        f0.push(not(c, &p[i]));
        f1.push(c.mul(&p[i], &pw));
        pw = c.sq(&pw)
    });
    let xs: Vec<C::V> = (0..n).map(|i| c.add(&f0[i], &f1[i])).collect();
    let mut pre = vec![one.clone()];
    c.each("prefix products", n, |c, i| {
        let t = c.mul(pre.last().unwrap(), &xs[i]);
        pre.push(t)
    });
    let sb = |c: &C, i: usize| -> C::V { if i < s_bits.len() { s_bits[i].clone() } else { c.zero() } };
    let (mut acc, mut hi) = (c.zero(), one.clone());
    c.each("prefix sum", n, |c, jj| {
        let j = n - 1 - jj;
        let sj = sb(c, j);
        let t = c.mul(&hi, &f0[j]);
        let t = c.mul(&t, &pre[j]);
        acc = fma(c, &sj, &t, &acc);
        let d = c.add(&f0[j], &f1[j]);
        let fs = fma(c, &sj, &d, &f0[j]);
        hi = c.mul(&hi, &fs);
    });
    // At s = 2^n the lower bits are zero, so the loop gave nothing and the sum runs over every x.
    let top = sb(c, n);
    let all = fma(c, &top, &pre[n], &acc);
    let l = SPARE_LOG;
    let above = c.prod(&f0[l..]);
    fma(c, &pre[l], &above, &all)
}
