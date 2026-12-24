//! Pieces of the closing rounds (aggregate-inner-proof.md, section 8): the claims that leave on the slot
//! table and on the message table, the width of the slot table's row index, the selector of the first s
//! slots, the message words' part of the constants, and the end of a wide slot's rounds.

use crate::outer::context::Ctx;
use crate::outer::field::*;

/// The claim that leaves on the slot table T' (tables 8 and 9 of aggregate-inner-proof.md, section 10):
/// T'~(row, col, lambda) = value.
#[derive(Clone, Debug)]
pub struct TableClaim<V> {
    /// The row point (b': 6, c, idx), lowest first.
    pub row: Vec<V>,
    /// The column point (p_j, p_s), lowest first.
    pub col: Vec<V>,
    /// The challenge that joins T and Kc.
    pub lambda: V,
    /// The value (1 + lambda) Tv + lambda e0 Kv.
    pub value: V,
}
/// The claim that leaves on the message table where each slot has a message of its own: the sum over the
/// slots j of eq(slot, j) Msg_j~(row) is value.
#[derive(Clone, Debug)]
pub struct MessageClaim<V> {
    /// The slot point zo.
    pub slot: Vec<V>,
    /// The row point zc, as in TableClaim.
    pub row: Vec<V>,
    /// The value Mv.
    pub value: V,
}
/// L, the bits of a row index of the slot table: the larger of 3 + ceil(log2 of the generic rows) and 5 +
/// ceil(log2 of the units).
pub(crate) fn close_bits(cir: &crate::boolean::circuit::Circuit) -> usize {
    let lg = |n: usize| n.max(1).next_power_of_two().trailing_zeros() as usize;
    (3 + lg(cir.gen_rows.len())).max(5 + lg(cir.units.len()))
}
/// sum_(j<s) eq(r', j) with r' = (r, 0), for s given by its bits, lowest first, one more than r has
/// coordinates. The caller holds the bits to be Boolean, to recompose s and to give s <= 2^|r|.
/// One step a bit, from the top: S += b_k (1 + r'_k) P, then P *= eq(r'_k, b_k).
fn selector<C: Ctx>(c: &mut C, r: &[C::V], s_bits: &[C::V]) -> C::V {
    assert_eq!(s_bits.len(), r.len() + 1);
    let r: Vec<C::V> = r.iter().cloned().chain([c.zero()]).collect();
    let (mut p, mut s) = (c.one(), c.zero());
    let n = s_bits.len();
    c.each("selector", n, |c, j| {
        let k = n - 1 - j;
        let (b, rk) = (&s_bits[k], &r[k]);
        let t = c.mul(b, &c.add(rk, &c.one()));
        let t = c.mul(&t, &p);
        s = c.add(&s, &t);
        p = c.mul(&p, &c.eq1(rk, b));
    });
    s
}
/// The selector sum_(j<s) eq(r', j) with r' = (r, 0), for the count s as a word. It holds the bits of s to be
/// Boolean and to recompose s, the bits above |r| to be zero, no lower bit to be set with bit |r|, and s to
/// be nonzero: 1 <= s <= 2^|r|, as section 8 requires.
pub(crate) fn signer_selector<C: Ctx>(c: &mut C, r: &[C::V], s: &C::V) -> C::V {
    let n = r.len();
    // With s = 0 the selector would drop every constant of the closing rounds.
    c.inv(s);
    let v = c.valk(s);
    let bits: Vec<C::V> = c.each("count bit", 64, |c, i| c.hint_k(v >> i & 1));
    c.each("count bit rows", 64usize.div_ceil(ED), |c, j| {
        c.assert_bits(&bits[ED * j..(ED * (j + 1)).min(64)])
    });
    let t = c.add(s, &c.comb_k(&bits, &(0..64).map(|i| 1u64 << i).collect::<Vec<_>>()));
    c.assert_zero_k(&t, "bits");
    c.each("count high", 63 - n, |c, j| c.assert_zero_k(&bits[n + 1 + j], "signer count"));
    c.each("count cap", n, |c, j| c.assert_mul(&bits[n], &bits[j], &c.zero(), "signer count"));
    selector(c, r, &bits[..n + 1])
}
/// Msg~ at rho = (b', c, idx), the message words' part of the slot circuit's constants. Each message position
/// (an input of a unit, or an expression of a generic row) takes its word's bits weighed by eq(b', .), times
/// the eq factor of its row.
pub(crate) fn msg_at<C: Ctx>(
    c: &mut C,
    cir: &crate::boolean::circuit::Circuit,
    public: &[(usize, usize)],
    words: &[C::V],
    rho: &[C::V],
) -> C::V {
    let es = c.eq_wires(&rho[..6]);
    let (nu, cb, idx) = (cir.units.len(), &rho[6], &rho[7..]);
    let pos: Vec<(bool, usize)> = public
        .iter()
        .map(|p| if p.0 < nu { (true, 32 * p.0 + p.1) } else { (false, 8 * (p.0 - nu) + p.1) })
        .collect();
    assert!(pos.iter().all(|p| p.1 >> idx.len() == 0));
    let t = c.each("msg word", words.len(), |c, i| {
        let (unit, at) = pos[i];
        let bits = c.bits(&words[i]);
        let d = c.dot(&bits, &es);
        let mut f: Vec<C::V> = idx
            .iter()
            .enumerate()
            .map(|(k, x)| if at >> k & 1 == 1 { x.clone() } else { c.add(x, &c.one()) })
            .collect();
        f.push(if unit { cb.clone() } else { c.add(cb, &c.one()) });
        f.push(d);
        c.prod(&f)
    });
    c.sum(&t)
}
/// The end of a wide slot's closing rounds (unregistered-keys.md, section 5): the four values, their test,
/// and the two claims that leave, on the signature circuit's tables and on the block circuit's. se is sel e0.
#[allow(clippy::too_many_arguments)]
pub(super) fn close_wide<C: Ctx>(
    c: &mut C,
    tr: &mut crate::outer::transcript::Verifier<C>,
    rows: &mut super::row_weights::Rows<C::V>,
    b: &super::row_weights::Blocks<C::V>,
    claim: &C::V,
    [v, se]: [&C::V; 2],
    zc: Vec<C::V>,
    p_j: &[C::V],
    p_s: &[C::V],
) -> Vec<TableClaim<C::V>> {
    use crate::boolean::wide::*;
    let m = tr.read_es(c, 4);
    let (tb, kb, ts, ks) = (&m[0], &m[1], &m[2], &m[3]);
    let (wb, ws) = rows.w_row_wide(c, &zc);
    let rho = [0, 1].map(|x| c.add(&b.pi[x], &c.one()));
    let (on_tb, on_kb, on_sig) = (c.dot(&wb, &b.sigma), c.dot(&wb, &rho), c.dot(&ws, &b.pi));
    let (vtb, ekb, eks) = (c.mul(v, tb), c.mul(se, kb), c.mul(se, ks));
    let vts = c.prod(&[v.clone(), b.f.clone(), ts.clone()]);
    let block = c.dot(&[on_tb, on_kb], &[vtb, ekb]);
    c.assert_mul(&on_sig, &c.add(&vts, &eks), &c.add(claim, &block), "closing rounds");
    let lambda = tr.chal(c);
    // The coordinates that both claims read: the bit, the step inside a block and the lane.
    let f: Vec<C::V> = [&own_point(p_j, BL)[..], p_s].concat().iter().map(|x| c.add(x, &c.one())).collect();
    let e_block = super::row_weights::prod_loop(c, &f);
    let e_sig = c.mul(&e_block, &c.add(&p_j[BL], &c.one()));
    let (zero, one) = (c.zero(), c.one());
    let parts = [(SL, vec![zero.clone()], ts, ks, e_sig), (BL, vec![zero, one], tb, kb, e_block)];
    c.each("wide table claim", 2, |c, i| {
        let (tl, pad, t, k, e) = &parts[i];
        let ek = c.mul(e, k);
        let value = c.lerp(t, &ek, &lambda);
        TableClaim {
            row: zc.clone(),
            col: [&own_point(p_j, *tl)[..], pad, p_s].concat(),
            lambda: lambda.clone(),
            value,
        }
    })
}
