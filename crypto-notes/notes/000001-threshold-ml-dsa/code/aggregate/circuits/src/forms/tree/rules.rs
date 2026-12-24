//! The small rules of tree aggregates: the levels of middle proofs and their order, masks, and the
//! verification of children in the inner format (moraine-tree.md).

use crate::forms::common::ToFold;
use crate::forms::common::fold_claims_fixed;
use crate::outer::context::Ctx;
use crate::outer::field::*;
use crate::outer::fold;
use crate::outer::fold::AccProver;
use crate::outer::layout::Stack;
use crate::outer::system::Claim;
use crate::outer::system::Format;
use crate::outer::system::Kind;
use crate::outer::system::Proof;
use crate::outer::system::Verified;
use crate::outer::system::stmt_acc;
use crate::outer::system::verify_inner_format;

/// The fold of the claims, with no fixed coordinate, under the tag level XOR 1.
pub(crate) fn fold_claims<C: Ctx>(st: &Stack, c: &mut C, x: ToFold<C::V>, acc: impl AccProver) {
    fold_claims_fixed(st, c, fold::Fixed::NONE, x, acc)
}
/// A middle level v has v AND MIDDLE_MASK = 65: it is odd and lies from 65 to 127.
pub const MIDDLE_MASK: u64 = !0x3e;
/// The greatest level of a join.
pub const JOIN_MAX: u64 = 127;
/// The level of a wrap, which is also the least middle level.
pub const WRAP_LEVEL: u64 = 65;
/// Requires (a AND mask) = want.
pub(crate) fn assert_masked<C: Ctx>(c: &mut C, a: &C::V, mask: u64, want: u64, what: &'static str) {
    let x = c.and(a, &c.ck(mask));
    c.assert_eq_k(&x, &c.ck(want), what)
}
/// The bits from 16 up.
const HI16: u64 = !0xffff;
/// Requires a < b as integers, both odd and below 2^16, and returns b - a - 1. The sum a + d + 1 = b is
/// checked bit by bit: cin = 2 cout + 1 are the carries in, and the carries out are maj(a, d, cin) = ((a +
/// cin) AND (d + cin)) + cin. The range of d and the range of the carries are each enough alone. With
/// neither of them, 3 < 1 passes.
pub(crate) fn assert_lt16<C: Ctx>(c: &mut C, a: &C::V, b: &C::V) -> C::V {
    let (av, bv) = (c.valk(a), c.valk(b));
    let dv = bv.wrapping_sub(av).wrapping_sub(1);
    lt16_with(c, a, b, dv, (av ^ dv ^ bv) >> 1)
}
/// assert_lt16, with the gap and the carries as the prover gives them.
pub(super) fn lt16_with<C: Ctx>(c: &mut C, a: &C::V, b: &C::V, dv: u64, cv: u64) -> C::V {
    let d = c.hint_k_as(dv, "level gap");
    let cout = c.hint_k_as(cv, "level carry");
    let cin = c.add(&c.scale(&cout, E::from_k(2)), &c.one());
    for x in [a, b] {
        assert_masked(c, x, HI16 | 1, 1, "level range")
    }
    assert_masked(c, &d, HI16, 0, "level gap range");
    assert_masked(c, &cout, HI16, 0, "level carry range");
    let maj = c.and(&c.add(a, &cin), &c.add(&d, &cin));
    c.assert_eq_k(&maj, &c.add(&cout, &cin), "level carry");
    c.assert_eq_k(&c.sum(&[a.clone(), d.clone(), cin]), b, "level order");
    d
}
/// a OR b of words.
pub fn or<C: Ctx>(c: &mut C, a: &C::V, b: &C::V) -> C::V {
    let n = c.and(a, b);
    c.sum(&[a.clone(), b.clone(), n])
}

/// Verifies proofs of one kind in the inner format. Each child's table number has its lowest free bits as
/// witness bits, held to 0 or 1, and the others those of code.
pub(crate) fn verify_children<C: Ctx>(
    st: &Stack,
    k: &Kind,
    free: usize,
    code: usize,
    c: &mut C,
    kids: &[&Proof],
) -> Vec<Verified<C::V>> {
    c.par_each("child", kids.len(), |c, j| verify_inner_format(st, k, c, free, code, kids[j]).0)
}
/// The claims that a parent folds for its children: each child's accumulated claim, then its fresh claims.
pub(crate) fn child_claims<C: Ctx>(c: &C, f: &Format, checks: &[Verified<C::V>]) -> Vec<Claim<C::V>> {
    checks
        .iter()
        .flat_map(|x| core::iter::once(stmt_acc(f, c, &x.stmt)).chain(x.fresh.iter().cloned()))
        .collect()
}
