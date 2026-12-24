//! The range of the entries of `S^T`, in the draft's matrices and in words.

use super::super::params::ParamSet;
use super::super::spec::bits::*;
use super::super::spec::kem::*;
use super::super::spec::kernels::*;
use super::super::spec::sample::*;
use super::super::spec::*;
use super::correct::key_matrices;
use super::matrix::*;
use super::sums::*;
use super::words::*;
use crate::sha3::spec::le64_at;
use vstd::prelude::*;

verus! {

/// The word `w`, read as a signed integer, is at most `d` from zero.
pub(crate) open spec fn within(w: int, d: int) -> bool {
    w <= d || 0x1_0000 - d <= w
}

/// The first `count` words of `m` are [`within`] `d`.
#[verifier::opaque]
pub(crate) open spec fn all_within(m: Seq<u8>, d: int, count: int) -> bool {
    forall|i: int| 0 <= i < count ==> within(#[trigger] word(m, i), d)
}

/// `d` in each 16-bit quarter.
pub(crate) open spec fn four(set: ParamSet) -> u64 {
    column(set.level, 0x000c_000c_000c_000cu64, 0x000a_000a_000a_000a, 0x0006_0006_0006_0006)
}

/// The top bit of each 16-bit quarter says that the quarter of `x` is not [`within`] that of `d`.
pub(crate) open spec fn outside(x: u64, d: u64) -> u64 {
    let low = x & !0x8000_8000_8000_8000u64;
    (low.wrapping_add(!0x8000_8000_8000_8000u64 ^ d) & !x) | (x & !low.wrapping_add(d))
}

/// No words are in range, and nothing has been found.
pub(crate) proof fn lemma_excess_start(m: Seq<u8>, d: int)
    ensures
        all_within(m, d, 0),
        0u64 & 0x8000_8000_8000_8000u64 == 0,
{
    reveal(all_within);
    assert(0u64 & 0x8000_8000_8000_8000u64 == 0) by (bit_vector);
}

/// [`outside`] on four words.
proof fn lemma_outside(x: u64, d: u64, e: u16, w0: u16, w1: u16, w2: u16, w3: u16)
    requires
        e <= 12,
        d == (e as u64) | ((e as u64) << 16u64) | ((e as u64) << 32u64) | ((e as u64) << 48u64),
        x == (w0 as u64) | ((w1 as u64) << 16u64) | ((w2 as u64) << 32u64) | ((w3 as u64) << 48u64),
    ensures
        (outside(x, d) & 0x8000_8000_8000_8000u64 == 0)
            == (within(w0 as int, e as int) && within(w1 as int, e as int) && within(w2 as int, e as int) && within(w3 as int, e as int)),
{
    let low = x & !0x8000_8000_8000_8000u64;
    let (over, near) = (low.wrapping_add(!0x8000_8000_8000_8000u64 ^ d), low.wrapping_add(d));
    let f = (0xffff - e) as u16;
    assert((((over & !x) | (x & !near)) & 0x8000_8000_8000_8000u64 == 0)
        == ((w0 <= e || f < w0) && (w1 <= e || f < w1) && (w2 <= e || f < w2) && (w3 <= e || f < w3))) by (bit_vector)
        requires
            e <= 12,
            f == 0xffff - e,
            d == (e as u64) | ((e as u64) << 16u64) | ((e as u64) << 32u64) | ((e as u64) << 48u64),
            x == (w0 as u64) | ((w1 as u64) << 16u64) | ((w2 as u64) << 32u64) | ((w3 as u64) << 48u64),
            low == x & !0x8000_8000_8000_8000u64,
            over == low.wrapping_add(!0x8000_8000_8000_8000u64 ^ d),
            near == low.wrapping_add(d),
    ;
}

/// Four more words, read as one 64-bit value, in the running result `acc`.
pub(crate) proof fn lemma_excess_step(set: ParamSet, m: Seq<u8>, l: int, acc: u64)
    requires
        0 <= l,
        (acc & 0x8000_8000_8000_8000u64 == 0) == all_within(m, params(set).d as int, 4 * l),
    ensures
        ((acc | outside(le64_at(m, 8 * l), four(set))) & 0x8000_8000_8000_8000u64 == 0)
            == all_within(m, params(set).d as int, 4 * (l + 1)),
{
    hide(outside);
    reveal(all_within);
    let (i, a, x) = (4 * l, 8 * l, le64_at(m, 8 * l));
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (m[a], m[a + 1], m[a + 2], m[a + 3], m[a + 4], m[a + 5], m[a + 6], m[a + 7]);
    let (w0, w1, w2, w3) = (word(m, i) as u16, word(m, i + 1) as u16, word(m, i + 2) as u16, word(m, i + 3) as u16);
    assert(x == (w0 as u64) | ((w1 as u64) << 16u64) | ((w2 as u64) << 32u64) | ((w3 as u64) << 48u64)) by (bit_vector)
        requires
            w0 == b0 + 256 * b1,
            w1 == b2 + 256 * b3,
            w2 == b4 + 256 * b5,
            w3 == b6 + 256 * b7,
            x == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
    ;
    let (d, e) = (four(set), params(set).d as u16);
    assert(d == (e as u64) | ((e as u64) << 16u64) | ((e as u64) << 32u64) | ((e as u64) << 48u64)) by (bit_vector)
        requires
            (e == 12 && d == 0x000c_000c_000c_000c) || (e == 10 && d == 0x000a_000a_000a_000a) || (e == 6 && d == 0x0006_0006_0006_0006),
    ;
    lemma_outside(x, d, e, w0, w1, w2, w3);
    let o = outside(x, d);
    assert(((acc | o) & 0x8000_8000_8000_8000u64 == 0)
        == (acc & 0x8000_8000_8000_8000u64 == 0 && o & 0x8000_8000_8000_8000u64 == 0)) by (bit_vector);
    if o & 0x8000_8000_8000_8000u64 == 0 {
        assert forall|k: int| i <= k < i + 4 implies within(#[trigger] word(m, k), e as int) by {
            assert(k == i || k == i + 1 || k == i + 2 || k == i + 3);
        }
    }
}

/// The matrix of `st` is in the support exactly when its words are in range, and then they are
/// small enough for the products.
pub(crate) proof fn lemma_support_words(set: ParamSet, st: Seq<u8>)
    requires
        st.len() == 16 * params(set).n,
    ensures
        in_support(params(set), st_from_bytes(params(set), st)) == all_within(st, params(set).d as int, 8 * params(set).n as int),
        in_support(params(set), st_from_bytes(params(set), st)) ==> all_small(st),
{
    reveal(in_support);
    reveal(all_within);
    reveal(all_small);
    let p = params(set);
    let (n, d, c) = (p.n, p.d as int, smat(st, 8, p.n));
    lemma_st_bytes(set, st);
    lemma_smat(st, 8, n);
    if in_support(p, c) {
        assert forall|e: int| 0 <= e < 8 * n implies within(#[trigger] word(st, e), d) by {
            lemma_row_column(e, 8, n);
            assert(c[e / n as int][e % n as int] == signed_word(word(st, e)));
        }
    }
    if all_within(st, d, 8 * n as int) {
        assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < n implies -d <= #[trigger] c[i][j] <= d by {
            lemma_index(i, j, 8, n);
            assert(within(word(st, i * n + j), d));
        }
    }
}

/// Key generation samples `S^T` in the support.
pub(crate) proof fn lemma_key_in_support(p: Params, seed_se: Seq<u8>)
    ensures
        in_support(p, key_matrices(p, seed_se).0),
{
    reveal(in_support);
    let r = strings16(bits(shake(p, seq![0x5Fu8] + seed_se, 32 * p.n * p.n_hat)));
    lemma_sample_matrix(p, r.subrange(0, (p.n * p.n_hat) as int), p.n_hat, p.n);
}

} // verus!
