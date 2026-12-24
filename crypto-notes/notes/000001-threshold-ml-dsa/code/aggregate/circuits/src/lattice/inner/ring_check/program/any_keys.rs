//! The parts of the ring check that serve unregistered slots (unregistered-keys.md, section 5): the weights
//! of block WA, the values of the slots' keys at (xs, r) from the link rows LA on the slots' own bits, and
//! check 3, by which slot x reads the pair at offset x.

use super::*;

/// The weights of a slot in block WA: one for each row k < K of its key, and zeros up to a power of two.
pub const WA_LEAVES: usize = 8;
/// The planes in a column of O2 at 2^n slots. They fix the rows of group 1, and so the boundary at which it
/// joins group 0 in the opening.
pub const fn keyless_planes(n: usize) -> usize {
    if n > 6 { 16 } else { 32 }
}
/// The link rows LA: 256 for each of the five columns of A, and 256 for t1.
pub const LA_ROWS: usize = 256 * (L + 1);

/// zt_u = 1753^(2 brv8(u) + 1), the point at which entry u of a transform evaluates its polynomial.
pub(crate) fn zeta_at(u: usize) -> u32 {
    powq(ZETA, 2 * u64::from((u as u8).reverse_bits()) + 1)
}
/// A scalar of half 0. Half 1 reads no key, so it takes zero.
fn first(x: u32) -> Two {
    [F::from(x), F::ZERO]
}
/// Block WA: row 8 j + k is wr_k e[j][0] for a slot j past the spare ones and k < K, and zero else. So the
/// planes of a spare slot, and the words in the places of k = 6 and 7, have no weight.
pub(super) fn slot_weights(c: &mut Rec, wr: &[Fv], e0: &[Fv], zero: Fv) {
    c.each("wa", WA_LEAVES * e0.len(), |c, x| {
        let (j, k) = (x / WA_LEAVES, x % WA_LEAVES);
        if j >= SPARE && k < K { c.mul(wr[k], e0[j]) } else { c.mul(one(), zero) }
    });
}
/// Lg_u = 256^-1 prod_(i<8) (1 + (r / zt_u)^(2^i)), the weight of entry u of a transform in the value at r of
/// its polynomial, with r2k[i] = r^(2^i). Factor i depends on the top 8 - i bits of u alone and changes its
/// sign with the last of them, so a tree from the top bit of u makes all weights.
fn lagrange(c: &mut Rec, r2k: &[Fv]) -> Vec<Fv> {
    let mut nodes = vec![c.row(&[Term::Two(first(invq(256)), one())])];
    for i in (0..8).rev() {
        let pairs = c.each("Lg", nodes.len(), |c, v| {
            let x = nodes[v];
            let y = c.mul(r2k[i], x);
            let k = powq(invq(zeta_at(v << (i + 1))), 1 << i);
            let plus = c.row(&[s1(x), Term::Two(first(k), y)]);
            [plus, c.row(&[sk(2, x), minus(plus)])]
        });
        nodes = pairs.concat()
    }
    nodes
}
/// a_0 to a_5, the values of the slots' keys at (xs, r): a_a = sum_u Lg_u LA[a][u] for a < 5, and a_5 = -2^13
/// sum_u r^u LA[5][u]. pows holds r^u and r^(8 u) for u < 8, and r^(64 h) for h < 4.
pub(super) fn key_values(c: &mut Rec, r2k: &[Fv], pows: [&[Fv]; 3]) -> Vec<Fv> {
    const RUN: usize = 32;
    let la: Vec<Fv> = (0..LA_ROWS).map(|x| c.link(CLASS_LA, x as u32)).collect();
    let lg = lagrange(c, r2k);
    let parts = c.each("a part", L * 256 / RUN, |c, g| {
        let terms: Vec<Term> = (RUN * g..RUN * (g + 1)).map(|x| pr(lg[x % 256], la[x])).collect();
        c.row(&terms)
    });
    let mut a = c.each("a", L, |c, p| {
        let terms: Vec<Term> = parts[256 / RUN * p..][..256 / RUN].iter().map(|x| s1(*x)).collect();
        c.row(&terms)
    });
    let quarters: Vec<Fv> =
        la[256 * L..].chunks(LO).map(|x| dot2(c, "t1 at r", pows[0], pows[1], x)).collect();
    let terms: Vec<Term> = (0..HI).map(|h| pr(pows[2][h], quarters[h])).collect();
    let t1 = c.row(&terms);
    a.push(c.row(&[sk(Q - (1 << 13), t1)]));
    a
}
/// Check 3 for unregistered slots: us = sum_(x < s) eq(xk, x) eq(xs, x). The pairs at the spare slots'
/// offsets are zero, so these slots add nothing to the digest: the builder of the table refuses other pairs,
/// and the verifier pins the table's top. From the lowest bit up, below sums the terms
/// under the low bits of s, and all sums every term. sbit(i) is bit i of s, and bit nu is set only when all
/// others are clear.
pub(super) fn check_own_offset(
    c: &mut Rec,
    xk: &[Fv],
    xs: &[Fv],
    sbit: impl Fn(usize) -> Fv,
    us: Fv,
    zero: Fv,
) {
    let n = xk.len();
    let (mut below, mut all) = (zero, one());
    c.each("offset", n, |c, i| {
        let f1 = c.mul(xk[i], xs[i]);
        let f0 = c.row(&[s1(one()), minus(xk[i]), minus(xs[i]), s1(f1)]);
        let stay = c.mul(f0, below);
        let more = c.row(&[pr(f0, all), pr(f1, below), minus(stay)]);
        below = c.row(&[s1(stay), Term::Lane(more, sbit(i))]);
        all = c.row(&[pr(f0, all), pr(f1, all)])
    });
    eq_check(c, vec![s1(below), Term::Lane(all, sbit(n))], us)
}
