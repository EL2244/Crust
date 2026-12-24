//! The loop invariants of `super::super::tail`, and what they give once the loop ends.

use super::super::spec::kernels::*;
use super::super::spec::*;
use super::packing::*;
use super::sponge::*;
use super::tiles::*;
use super::words::*;
use crate::sha3::spec::*;
use vstd::prelude::*;

verus! {

/// [`lemma_given_next`] for `more` bytes, a whole number of blocks.
pub(crate) proof fn lemma_given_more(start: Seq<u64>, r: nat, len: nat, x: Seq<u64>, more: nat, total: nat)
    requires
        r == 136 || r == 168,
        has_given(start, r, len as int, x),
        more as int % r as int == 0,
        total as int % r as int == 0,
        len + more <= total,
    ensures
        has_given(start, r, (len + more) as int, iter_p(x, (more as int / r as int) as nat)),
        squeezed(x, r, more) == squeezed(start, r, total).subrange(len as int, (len + more) as int),
{
    lemma_given(start, r, len as int, x);
    lemma_whole_difference(0, more as int, r as int);
    lemma_whole_difference(len as int, -more, r as int);
    lemma_whole_difference(total as int, (len + more) as int, r as int);
    let left = (total - len - more) as nat;
    lemma_squeezed_append(start, r, len, more);
    lemma_squeezed_append(start, r, len + more, left);
    lemma_squeezed_len(start, r, len);
    lemma_squeezed_len(x, r, more);
    let (front, part) = (squeezed(start, r, len), squeezed(x, r, more));
    let back = squeezed(iter_p(start, ((len + more) as int / r as int) as nat), r, left);
    assert(part =~= (front + part + back).subrange(len as int, (len + more) as int));
    reveal(has_given);
}

/// [`lemma_taken_next`] for `more` bytes, a whole number of blocks.
pub(crate) proof fn lemma_taken_more(start: Seq<u64>, r: nat, input: Seq<u8>, len: int, y: Seq<u64>, more: nat)
    requires
        r == 136 || r == 168,
        has_taken(start, r, input, len, y),
        more as int % r as int == 0,
        len + more <= input.len(),
    ensures
        has_taken(start, r, input, len + more, absorb_blocks(y, input.subrange(len, len + more), r)),
{
    lemma_taken(start, r, input, len, y);
    lemma_whole_difference(0, more as int, r as int);
    lemma_whole_difference(len, -more, r as int);
    let part = input.subrange(len, len + more);
    lemma_absorb_blocks_append(start, input.take(len), part, r);
    assert(input.take(len) + part =~= input.take(len + more));
    reveal(has_taken);
}

/// The first `count` words of `out` are the sums modulo `2^16` of those of `e` and `product`.
#[verifier::opaque]
pub(crate) open spec fn sums_below(e: Seq<u8>, product: Seq<u8>, out: Seq<u8>, count: int) -> bool {
    forall|i: int| 0 <= i < count ==> #[trigger] word(out, i) == (word(e, i) + word(product, i)) % 0x1_0000
}

/// Bytes that `groups` groups of eight entries pack to.
pub(crate) open spec fn packed_width(p: Params, groups: int) -> int {
    if p.log_q == 15 { 15 * groups } else { 16 * groups }
}

/// The first `groups` groups of eight words are packed in `message` from `offset` on.
#[verifier::opaque]
pub(crate) open spec fn packed_upto(p: Params, words: Seq<u8>, message: Seq<u8>, offset: int, groups: int) -> bool {
    holds_fields(p, words, message.skip(offset), 8 * groups)
}

/// [`sums_below`] and [`packed_upto`] hold at a count of zero.
pub(crate) proof fn lemma_tail_start(p: Params, e: Seq<u8>, product: Seq<u8>, out: Seq<u8>, message: Seq<u8>, offset: int)
    ensures
        sums_below(e, product, out, 0),
        packed_upto(p, out, message, offset, 0),
{
    reveal(sums_below);
    reveal(packed_upto);
}

/// [`packed_width`] in the form that `Pack` of `n1 = 8` rows of `n2` asks for.
pub(crate) proof fn lemma_part_len(p: Params, n1: nat, n2: nat)
    requires
        p.log_q == 15 || p.log_q == 16,
        n1 == 8,
    ensures
        8 * packed_width(p, n2 as int) == p.log_q * (n1 * n2),
        n1 * n2 == 8 * n2,
{
    let (d, w) = (p.log_q, packed_width(p, n2 as int));
    assert(8 * w == d * (n1 * n2) && n1 * n2 == 8 * n2) by (nonlinear_arith)
        requires
            n1 == 8,
            (d == 15 && w == 15 * n2) || (d == 16 && w == 16 * n2),
    ;
}

/// Arrays that begin alike have the same first words.
proof fn lemma_same_words(before: Seq<u8>, after: Seq<u8>, groups: int)
    requires
        0 <= 16 * groups <= before.len(),
        16 * groups <= after.len(),
        after.take(16 * groups) == before.take(16 * groups),
    ensures
        forall|i: int| 0 <= i < 8 * groups ==> #[trigger] word(after, i) == word(before, i),
{
    let (x, y) = (after.take(16 * groups), before.take(16 * groups));
    assert forall|i: int| 0 <= i < 8 * groups implies #[trigger] word(after, i) == word(before, i) by {
        assert(word(after, i) == word(x, i));
        assert(word(before, i) == word(y, i));
    }
}

/// [`sums_below`] reads only the words that it counts.
pub(crate) proof fn lemma_sums_same(e: Seq<u8>, product: Seq<u8>, before: Seq<u8>, after: Seq<u8>, groups: int)
    requires
        0 <= 16 * groups <= before.len(),
        16 * groups <= after.len(),
        after.take(16 * groups) == before.take(16 * groups),
        sums_below(e, product, before, 8 * groups),
    ensures
        sums_below(e, product, after, 8 * groups),
{
    lemma_same_words(before, after, groups);
    reveal(sums_below);
}

/// [`packed_upto`] reads only the words that it counts.
pub(crate) proof fn lemma_packed_words(p: Params, before: Seq<u8>, after: Seq<u8>, message: Seq<u8>, offset: int, groups: int)
    requires
        0 <= 16 * groups <= before.len(),
        16 * groups <= after.len(),
        after.take(16 * groups) == before.take(16 * groups),
        packed_upto(p, before, message, offset, groups),
    ensures
        packed_upto(p, after, message, offset, groups),
{
    lemma_same_words(before, after, groups);
    reveal(packed_upto);
}

/// The words of groups `from .. to` are sampled and added.
pub(crate) proof fn lemma_sums_more(
    cdf: Seq<u8>,
    raw: Seq<u8>,
    product: Seq<u8>,
    out: Seq<u8>,
    from: int,
    to: int,
    sampled: Seq<u8>,
)
    requires
        0 <= from <= to,
        16 * to <= raw.len(),
        16 * to <= product.len(),
        16 * to <= out.len(),
        sums_below(samples_of(cdf, raw), product, out, 8 * from),
        samples(cdf, raw.subrange(16 * from, 16 * to), sampled),
        sums_below(sampled, product.subrange(16 * from, 16 * to), out.subrange(16 * from, 16 * to), 8 * (to - from)),
    ensures
        sums_below(samples_of(cdf, raw), product, out, 8 * to),
{
    let e = samples_of(cdf, raw);
    let (x, y, z) = (raw.subrange(16 * from, 16 * to), product.subrange(16 * from, 16 * to), out.subrange(16 * from, 16 * to));
    lemma_samples_of(cdf, raw);
    reveal(sums_below);
    assert forall|i: int| 0 <= i < 8 * to implies #[trigger] word(out, i) == (word(e, i) + word(product, i)) % 0x1_0000 by {
        if i >= 8 * from {
            let h = i - 8 * from;
            assert(word(z, h) == word(out, i) && word(y, h) == word(product, i) && word(x, h) == word(raw, i));
            assert(word(sampled, h) == word(e, i)) by {
                reveal(samples);
            }
        }
    }
}

/// Groups `from .. to` are packed.
pub(crate) proof fn lemma_packed_more(
    p: Params,
    words: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    offset: int,
    from: int,
    to: int,
    out: Seq<u8>,
)
    requires
        p.log_q == 15 || p.log_q == 16,
        0 <= offset,
        0 <= from <= to,
        16 * to <= words.len(),
        out.len() == packed_width(p, to - from),
        offset + packed_width(p, to) <= before.len(),
        after == before.take(offset + packed_width(p, from)) + out + before.skip(offset + packed_width(p, to)),
        packed_upto(p, words, before, offset, from),
        holds_fields(p, words.subrange(16 * from, 16 * to), out, 8 * (to - from)),
    ensures
        packed_upto(p, words, after, offset, to),
{
    reveal(packed_upto);
    let d = p.log_q;
    let (x, y) = (before.skip(offset), after.skip(offset));
    let (at, len, m) = (packed_width(p, from), out.len() as int, to - from);
    let part = words.subrange(16 * from, 16 * to);
    assert(y.subrange(0, at) =~= x.subrange(0, at));
    assert(y.subrange(at, at + len) =~= out);
    assert forall|e: int| 0 <= e < 8 * to implies #[trigger] word(words, e) % q(p) == field(d, y, e) by {
        if e < 8 * from {
            assert((e + 1) * d <= 8 * at && 0 * d == 0) by (nonlinear_arith)
                requires
                    e + 1 <= 8 * from,
                    (d == 15 && at == 15 * from) || (d == 16 && at == 16 * from),
            ;
            lemma_field_window(d, x, 0, at, 0, e);
            lemma_field_window(d, y, 0, at, 0, e);
        } else {
            let h = e - 8 * from;
            assert((h + 1) * d <= 8 * len && 8 * at == (8 * from) * d) by (nonlinear_arith)
                requires
                    h + 1 <= 8 * m,
                    (d == 15 && at == 15 * from && len == 15 * m) || (d == 16 && at == 16 * from && len == 16 * m),
            ;
            lemma_field_window(d, y, at, len, 8 * from, h);
            assert(word(words, e) == word(part, h));
        }
    }
}

/// All `n` groups are `Pack` of the matrix, whatever the shape of its `8 n` entries.
pub(crate) proof fn lemma_packed_all(p: Params, words: Seq<u8>, message: Seq<u8>, offset: int, n1: nat, n2: nat)
    requires
        0 <= offset <= message.len(),
        n1 * n2 == 8 * p.n,
        8 * (message.len() - offset) == p.log_q * (n1 * n2),
        packed_upto(p, words, message, offset, p.n as int),
    ensures
        message.skip(offset) == codec::pack(p, mat(p, words, n1, n2), n1, n2),
{
    reveal(packed_upto);
    lemma_holds_fields(p, words, message.skip(offset), n1, n2);
}

/// `S A` held row by row, added to `e`.
pub(crate) proof fn lemma_sums_sa(n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, product: Seq<u8>, e: Seq<u8>, sum: Seq<u8>)
    requires
        is_sa(false, n, a, s, product),
        sums_below(e, product, sum, 8 * n as int),
    ensures
        adds_sa(n, a, s, e, sum),
{
    reveal(sums_below);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(sum, k * n + j)
        == (word(e, k * n + j) + word(product, place(false, n, k, j))) % 0x1_0000 by {
        super::sums::lemma_index(k, j, 8, n);
    }
    super::adding::lemma_added_sa(false, n, a, s, product, e, sum);
}

/// The samples of an array of whole words are [`samples_of`] it.
pub(crate) proof fn lemma_samples_unique(cdf: Seq<u8>, raw: Seq<u8>, x: Seq<u8>)
    requires
        raw.len() % 2 == 0,
        samples(cdf, raw, x),
    ensures
        x == samples_of(cdf, raw),
{
    let y = samples_of(cdf, raw);
    lemma_samples_of(cdf, raw);
    reveal(samples);
    assert forall|t: int| 0 <= t < raw.len() implies #[trigger] x[t] == y[t] by {
        assert(word(x, t / 2) == word(y, t / 2));
    }
    assert(x =~= y);
}

} // verus!
