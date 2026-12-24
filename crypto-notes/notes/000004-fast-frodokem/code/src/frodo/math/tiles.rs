//! The loop invariants of `super::super::tiles`, each with its first, next and last step.
//! `super::super::tail` uses those of the first section too.

use super::super::spec::kernels::*;
use super::super::spec::*;
use super::packing::*;
use super::sponge::*;
use super::words::*;
use crate::sha3::group;
use crate::sha3::spec::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

// ---- The two states -----------------------------------------------------------------------------

/// Of a pair of states, those that `first` and `second` select are permuted and the rest stay.
pub(crate) proof fn lemma_pair(before: Seq<u64>, part: Seq<u64>, after: Seq<u64>, first: bool, second: bool)
    requires
        before.len() == 50,
        ({
            let (lo, hi) = (if first { 0int } else { 25 }, if second { 50int } else { 25 });
            &&& permuted(before.subrange(lo, hi), part)
            &&& after == before.subrange(0, lo) + part + before.subrange(hi, 50)
        }),
    ensures
        group(after, 0) == if first { keccak_p(group(before, 0)) } else { group(before, 0) },
        group(after, 1) == if second { keccak_p(group(before, 1)) } else { group(before, 1) },
{
    reveal(permuted);
    let (lo, hi) = (if first { 0int } else { 25 }, if second { 50int } else { 25 });
    let old_part = before.subrange(lo, hi);
    if first {
        assert(group(old_part, 0) =~= group(before, 0));
        assert(group(after, 0) =~= group(part, 0));
        if second {
            assert(group(old_part, 1) =~= group(before, 1));
            assert(group(after, 1) =~= group(part, 1));
        } else {
            assert(group(after, 1) =~= group(before, 1));
        }
    } else {
        assert(group(after, 0) =~= group(before, 0));
        if second {
            assert(group(old_part, 0) =~= group(before, 1));
            assert(group(after, 1) =~= group(part, 0));
        } else {
            assert(group(after, 1) =~= group(before, 1));
        }
    }
}

/// `x` is the state `start` after `len` bytes of output, in whole blocks of `r` bytes.
#[verifier::opaque]
pub(crate) open spec fn has_given(start: Seq<u64>, r: nat, len: int, x: Seq<u64>) -> bool {
    &&& 0 <= len
    &&& len % r as int == 0
    &&& x == iter_p(start, (len / r as int) as nat)
}

/// Nothing has been given at the start.
pub(crate) proof fn lemma_given_start(start: Seq<u64>, r: nat)
    requires
        r == 136 || r == 168,
    ensures
        has_given(start, r, 0, start),
{
    reveal(has_given);
}

/// What [`has_given`] says.
pub(crate) proof fn lemma_given(start: Seq<u64>, r: nat, len: int, x: Seq<u64>)
    requires
        has_given(start, r, len, x),
    ensures
        len % r as int == 0,
        x == iter_p(start, (len / r as int) as nat),
{
    reveal(has_given);
}

/// The next permutation gives the next block of an output of `total` bytes, and the block fits.
pub(crate) proof fn lemma_given_next(start: Seq<u64>, r: nat, len: int, x: Seq<u64>, total: nat)
    requires
        r == 136 || r == 168,
        has_given(start, r, len, x),
        total as int % r as int == 0,
        len < total,
    ensures
        len + r <= total,
        has_given(start, r, len + r, keccak_p(x)),
        state_bytes(keccak_p(x), r) == squeezed(start, r, total).subrange(len, len + r),
{
    reveal(has_given);
    reveal(squeezed);
    let k = len / r as int;
    lemma_fundamental_div_mod(len, r as int);
    lemma_div_pos_is_pos(len, r as int);
    assert(len == k * r && len + r == (k + 1) * r) by (nonlinear_arith)
        requires
            len == r * k,
    ;
    lemma_fundamental_div_mod_converse(len + r, r as int, k + 1, 0);
    lemma_room(len, total as int, r as int);
    assert(iter_p(start, (k + 1) as nat) == keccak_p(x));
    let (want, got) = (squeezed(start, r, total).subrange(len, len + r), state_bytes(keccak_p(x), r));
    assert forall|j: int| 0 <= j < r implies #[trigger] want[j] == got[j] by {
        lemma_block_index(k, j, r as int, total as int);
    }
    assert(want =~= got);
}

/// `y` is the state `start` after the first `len` bytes of `input`, in whole blocks of `r` bytes.
#[verifier::opaque]
pub(crate) open spec fn has_taken(start: Seq<u64>, r: nat, input: Seq<u8>, len: int, y: Seq<u64>) -> bool {
    &&& 0 <= len <= input.len()
    &&& len % r as int == 0
    &&& y == absorb_blocks(start, input.take(len), r)
}

/// Nothing has been taken at the start.
pub(crate) proof fn lemma_taken_start(start: Seq<u64>, r: nat, input: Seq<u8>)
    requires
        r == 136 || r == 168,
    ensures
        has_taken(start, r, input, 0, start),
{
    reveal(has_taken);
}

/// What [`has_taken`] says.
pub(crate) proof fn lemma_taken(start: Seq<u64>, r: nat, input: Seq<u8>, len: int, y: Seq<u64>)
    requires
        has_taken(start, r, input, len, y),
    ensures
        0 <= len <= input.len(),
        len % r as int == 0,
        y == absorb_blocks(start, input.take(len), r),
{
    reveal(has_taken);
}

/// One more block.
pub(crate) proof fn lemma_taken_next(start: Seq<u64>, r: nat, input: Seq<u8>, len: int, y: Seq<u64>)
    requires
        r == 136 || r == 168,
        has_taken(start, r, input, len, y),
        len + r <= input.len(),
    ensures
        has_taken(start, r, input, len + r, keccak_p(xor_block(y, input.subrange(len, len + r)))),
{
    reveal(has_taken);
    let block = input.subrange(len, len + r);
    lemma_absorb_blocks_append(start, input.take(len), block, r);
    lemma_absorb_one_block(y, block, r);
    assert(input.take(len) + block =~= input.take(len + r));
    assert((len + r) % r as int == 0) by {
        lemma_mod_whole(len, r as int);
    }
}

/// Bytes past those taken may change.
pub(crate) proof fn lemma_taken_same(start: Seq<u64>, r: nat, input: Seq<u8>, other: Seq<u8>, len: int, upto: int, y: Seq<u64>)
    requires
        has_taken(start, r, input, len, y),
        len <= upto <= input.len(),
        other.len() == input.len(),
        other.take(upto) == input.take(upto),
    ensures
        has_taken(start, r, other, len, y),
{
    reveal(has_taken);
    assert(other.take(len) =~= other.take(upto).take(len));
    assert(input.take(len) =~= input.take(upto).take(len));
}

/// A whole number of blocks leaves room for the next block, and what is left is whole.
pub(crate) proof fn lemma_room(len: int, total: int, r: int)
    requires
        r == 136 || r == 168,
        len % r == 0,
        total % r == 0,
    ensures
        len < total ==> len + r <= total,
        (total - len) % r == 0,
{
    lemma_whole_difference(total, len, r);
    if 0 < total - len < r {
        lemma_small_mod((total - len) as nat, r as nat);
    }
}

/// `x` and `y` agree from `from` up to `to`.
#[verifier::opaque]
pub(crate) open spec fn agree(x: Seq<u8>, y: Seq<u8>, from: int, to: int) -> bool {
    forall|t: int| from <= t < to ==> #[trigger] x[t] == y[t]
}

/// A block written after the range extends it.
pub(crate) proof fn lemma_agree_next(before: Seq<u8>, after: Seq<u8>, y: Seq<u8>, from: int, to: int, block: Seq<u8>)
    requires
        0 <= from <= to,
        to + block.len() <= before.len(),
        to + block.len() <= y.len(),
        agree(before, y, from, to),
        block == y.subrange(to, to + block.len()),
        after == before.take(to) + block + before.skip(to + block.len()),
    ensures
        agree(after, y, from, to + block.len()),
{
    reveal(agree);
    assert forall|t: int| from <= t < to + block.len() implies #[trigger] after[t] == y[t] by {
        if t < to {
            assert(after[t] == before[t]);
        } else {
            assert(after[t] == block[t - to]);
        }
    }
}

/// An empty range agrees.
pub(crate) proof fn lemma_agree_empty(x: Seq<u8>, y: Seq<u8>, at: int)
    ensures
        agree(x, y, at, at),
{
    reveal(agree);
}

/// An array agrees with its own front, whatever follows.
pub(crate) proof fn lemma_agree_front(x: Seq<u8>, back: Seq<u8>, done: int)
    requires
        0 <= done <= x.len(),
    ensures
        agree(x, x.take(done) + back, 0, done),
{
    reveal(agree);
}

/// The start of a range that agrees.
pub(crate) proof fn lemma_agree_part(x: Seq<u8>, y: Seq<u8>, from: int, to: int, end: int)
    requires
        0 <= from <= end <= to,
        to <= x.len(),
        to <= y.len(),
        agree(x, y, from, to),
    ensures
        x.subrange(from, end) == y.subrange(from, end),
{
    reveal(agree);
    assert(x.subrange(from, end) =~= y.subrange(from, end));
}

/// A write over the start of the range leaves the rest of it.
pub(crate) proof fn lemma_agree_skip(before: Seq<u8>, after: Seq<u8>, y: Seq<u8>, from: int, to: int, part: Seq<u8>)
    requires
        0 <= from,
        from + part.len() <= to <= before.len(),
        agree(before, y, from, to),
        after == before.take(from) + part + before.skip(from + part.len()),
    ensures
        agree(after, y, from + part.len(), to),
{
    reveal(agree);
    assert forall|t: int| from + part.len() <= t < to implies #[trigger] after[t] == y[t] by {
        assert(after[t] == before[t]);
    }
}

/// The bytes given so far and the output of the paused state are the whole output.
pub(crate) proof fn lemma_given_rest(start: Seq<u64>, r: nat, len: int, paused: Seq<u64>, begun: Seq<u8>, left: Seq<u8>)
    requires
        r == 136 || r == 168,
        0 <= len <= begun.len(),
        begun.len() as int % r as int == 0,
        has_given(start, r, len, paused),
        agree(begun, squeezed(start, r, begun.len()), 0, len),
        left == squeezed(paused, r, (begun.len() - len) as nat),
    ensures
        begun.take(len) + left == squeezed(start, r, begun.len()),
{
    reveal(has_given);
    reveal(agree);
    lemma_room(len, begun.len() as int, r as int);
    lemma_squeezed_append(start, r, len as nat, (begun.len() - len) as nat);
    lemma_squeezed_len(start, r, len as nat);
    let (whole, front) = (squeezed(start, r, begun.len()), squeezed(start, r, len as nat));
    assert forall|t: int| 0 <= t < len implies #[trigger] front[t] == begun[t] by {
        assert((front + left)[t] == whole[t]);
    }
    assert(begun.take(len) =~= front);
}

// ---- S A ----------------------------------------------------------------------------------------

/// The columns below `first` of `out`, which is held in tiles, are those of `S A`.
#[verifier::opaque]
pub(crate) open spec fn tiles_below(n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, out: Seq<u8>, first: int) -> bool {
    forall|k: int, j: int| 0 <= k < 8 && 0 <= j < first ==> #[trigger] word(out, place(true, n, k, j))
        == dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000
}

/// No tile is needed at the start, and all of them are the product.
pub(crate) proof fn lemma_tiles_ends(n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, out: Seq<u8>)
    ensures
        tiles_below(n, a, s, out, 0),
        tiles_below(n, a, s, out, n as int) ==> is_sa(true, n, a, s, out),
{
    reveal(tiles_below);
    reveal(is_sa);
}

/// A word before a part that was written, or inside it.
proof fn lemma_spliced_word(before: Seq<u8>, after: Seq<u8>, at: int, part: Seq<u8>, i: int)
    requires
        0 <= i,
        0 <= at,
        part.len() == 128,
        2 * at + 128 <= before.len(),
        after == before.take(2 * at) + part + before.skip(2 * at + 128),
    ensures
        i < at ==> word(after, i) == word(before, i),
        at <= i < at + 64 ==> word(after, i) == word(part, i - at),
{
}

/// Where an entry stands among the tiles.
proof fn lemma_place(n: nat, k: int, j: int, first: int)
    requires
        0 <= k < 8,
        0 <= j < first + 8,
        first % 8 == 0,
    ensures
        j < first ==> 0 <= place(true, n, k, j) < 8 * first,
        first <= j ==> place(true, n, k, j) == 8 * first + 8 * k + (j - first),
{
}

/// One more tile.
pub(crate) proof fn lemma_tiles_next(
    n: nat,
    a: spec_fn(int, int) -> int,
    s: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    first: int,
    tile: Seq<u8>,
)
    requires
        0 <= first,
        first % 8 == 0,
        tile.len() == 128,
        16 * first + 128 <= before.len(),
        after == before.take(16 * first) + tile + before.skip(16 * first + 128),
        tiles_below(n, a, s, before, first),
        is_sa_tile(n, a, first, s, tile),
    ensures
        tiles_below(n, a, s, after, first + 8),
{
    reveal(tiles_below);
    reveal(is_sa_tile);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < first + 8 implies #[trigger] word(after, place(true, n, k, j))
        == dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000 by {
        lemma_place(n, k, j, first);
        lemma_spliced_word(before, after, 8 * first, tile, place(true, n, k, j));
        if j >= first {
            let t = j - first;
            assert(word(after, place(true, n, k, j)) == word(tile, 8 * k + t));
            assert((|i: int| a(i, j)) =~= (|i: int| a(i, first + t)));
        }
    }
}

// ---- A S + E ------------------------------------------------------------------------------------

/// Two tiles of four rows are one of eight.
pub(crate) proof fn lemma_halves(n: nat, a: spec_fn(int, int) -> int, first: int, st: Seq<u8>, upper: Seq<u8>, lower: Seq<u8>)
    requires
        upper.len() == 64,
        lower.len() == 64,
        is_as(n, a, first, 4, st, upper),
        is_as(n, a, first + 4, 4, st, lower),
    ensures
        is_as(n, a, first, 8, st, upper + lower),
{
    reveal(is_as);
    let tile = upper + lower;
    assert forall|r: int, k: int| 0 <= r < 8 && 0 <= k < 8 implies #[trigger] word(tile, 8 * r + k)
        == dot(n, |j: int| a(first + r, j), |j: int| word(st, k * n + j)) % 0x1_0000 by {
        if r < 4 {
            assert(word(tile, 8 * r + k) == word(upper, 8 * r + k));
        } else {
            let h = r - 4;
            assert(word(tile, 8 * r + k) == word(lower, 8 * h + k));
            assert((|j: int| a(first + r, j)) =~= (|j: int| a(first + 4 + h, j)));
        }
    }
}

/// The rows below `first` of `out` are those of `A S + E`.
#[verifier::opaque]
pub(crate) open spec fn rows_below(n: nat, a: spec_fn(int, int) -> int, st: Seq<u8>, e: Seq<u8>, out: Seq<u8>, first: int) -> bool {
    forall|i: int, k: int| 0 <= i < first && 0 <= k < 8 ==> #[trigger] word(out, 8 * i + k)
        == (word(e, 8 * i + k) + dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j))) % 0x1_0000
}

/// No row is needed at the start, and all of them are the sum.
pub(crate) proof fn lemma_rows_ends(n: nat, a: spec_fn(int, int) -> int, st: Seq<u8>, e: Seq<u8>, out: Seq<u8>)
    requires
        16 * n <= out.len(),
    ensures
        rows_below(n, a, st, e, out, 0),
        rows_below(n, a, st, e, out, n as int) ==> adds_as(n, a, st, e, out.take(16 * n as int)),
{
    reveal(rows_below);
    reveal(adds_as);
    let front = out.take(16 * n as int);
    if rows_below(n, a, st, e, out, n as int) {
        assert forall|i: int, k: int| 0 <= i < n && 0 <= k < 8 implies #[trigger] word(front, 8 * i + k)
            == (word(e, 8 * i + k) + dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j))) % 0x1_0000 by {
            assert(word(front, 8 * i + k) == word(out, 8 * i + k));
        }
    }
}

/// Bytes past the rows may change.
pub(crate) proof fn lemma_rows_same(
    n: nat,
    a: spec_fn(int, int) -> int,
    st: Seq<u8>,
    e: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    first: int,
)
    requires
        0 <= 16 * first <= before.len(),
        after.len() == before.len(),
        after.take(16 * first) == before.take(16 * first),
        rows_below(n, a, st, e, before, first),
    ensures
        rows_below(n, a, st, e, after, first),
{
    reveal(rows_below);
    let (x, y) = (after.take(16 * first), before.take(16 * first));
    assert forall|i: int, k: int| 0 <= i < first && 0 <= k < 8 implies #[trigger] word(after, 8 * i + k) == word(before, 8 * i + k) by {
        assert(word(after, 8 * i + k) == word(x, 8 * i + k));
        assert(word(before, 8 * i + k) == word(y, 8 * i + k));
    }
}

/// The samples of eight rows of noise are those rows of `E`.
pub(crate) proof fn lemma_noise_rows(n: nat, cdf: Seq<u8>, raw: Seq<u8>, first: int, sampled: Seq<u8>)
    requires
        0 <= first,
        first + 8 <= n,
        16 * n <= raw.len(),
        samples(cdf, raw.subrange(16 * first, 16 * first + 128), sampled),
    ensures
        forall|i: int| 0 <= i < 64 ==> #[trigger] word(sampled, i) == word(samples_of(cdf, raw.take(16 * n as int)), 8 * first + i),
{
    let front = raw.take(16 * n as int);
    let part = raw.subrange(16 * first, 16 * first + 128);
    lemma_samples_of(cdf, front);
    reveal(samples);
    assert forall|i: int| 0 <= i < 64 implies #[trigger] word(sampled, i) == word(samples_of(cdf, front), 8 * first + i) by {
        assert(word(part, i) == word(front, 8 * first + i));
    }
}

/// Eight more rows.
pub(crate) proof fn lemma_rows_next(
    n: nat,
    a: spec_fn(int, int) -> int,
    st: Seq<u8>,
    e: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
    first: int,
    tile: Seq<u8>,
    rows: Seq<u8>,
)
    requires
        0 <= first,
        rows.len() == 128,
        16 * first + 128 <= before.len(),
        after == before.take(16 * first) + rows + before.skip(16 * first + 128),
        rows_below(n, a, st, e, before, first),
        is_as(n, a, first, 8, st, tile),
        forall|i: int| 0 <= i < 64 ==> #[trigger] word(rows, i) == (word(e, 8 * first + i) + word(tile, i)) % 0x1_0000,
    ensures
        rows_below(n, a, st, e, after, first + 8),
{
    reveal(rows_below);
    reveal(is_as);
    assert forall|i: int, k: int| 0 <= i < first + 8 && 0 <= k < 8 implies #[trigger] word(after, 8 * i + k)
        == (word(e, 8 * i + k) + dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j))) % 0x1_0000 by {
        lemma_spliced_word(before, after, 8 * first, rows, 8 * i + k);
        if i >= first {
            let r = i - first;
            assert(word(after, 8 * i + k) == word(rows, 8 * r + k));
            assert((|j: int| a(i, j)) =~= (|j: int| a(first + r, j)));
            let d = dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j));
            assert(word(tile, 8 * r + k) == d % 0x1_0000);
            lemma_add_mod_noop_right(word(e, 8 * i + k), d, 0x1_0000);
        }
    }
}

// ---- Packing ------------------------------------------------------------------------------------

/// A bit is read from the byte that holds it.
proof fn lemma_bit_window(o: Seq<u8>, at: int, len: int, t: int)
    requires
        0 <= at,
        at + len <= o.len(),
        0 <= t < 8 * len,
    ensures
        packed_bit(o, 8 * at + t) == packed_bit(o.subrange(at, at + len), t),
{
    assert((8 * at + t) / 8 == at + t / 8 && (8 * at + t) % 8 == t % 8);
}

/// A field is read from the bytes that hold it.
pub(crate) proof fn lemma_field_window(d: nat, o: Seq<u8>, at: int, len: int, m: int, e: int)
    requires
        0 <= at,
        0 <= len,
        at + len <= o.len(),
        8 * at == m * d,
        0 <= e,
        (e + 1) * d <= 8 * len,
    ensures
        field(d, o, m + e) == field(d, o.subrange(at, at + len), e),
{
    reveal(field);
    let w = o.subrange(at, at + len);
    let f = |k: int| packed_bit(o, (m + e) * d + k) * pow2((d - 1 - k) as nat);
    let g = |k: int| packed_bit(w, e * d + k) * pow2((d - 1 - k) as nat);
    assert((m + e) * d == 8 * at + e * d && (e + 1) * d == e * d + d && 0 <= e * d) by (nonlinear_arith)
        requires
            8 * at == m * d,
            0 <= e,
    ;
    assert forall|k: int| 0 <= k < d implies #[trigger] f(k) == g(k) by {
        lemma_bit_window(o, at, len, e * d + k);
        assert(packed_bit(o, (m + e) * d + k) == packed_bit(w, e * d + k));
    }
    super::bits::lemma_sum_ext(d, f, g);
}

/// The rows below `first` of `words` are packed in `pk` after its seed.
#[verifier::opaque]
pub(crate) open spec fn packed_below(p: Params, words: Seq<u8>, pk: Seq<u8>, first: int) -> bool {
    holds_fields(p, words, pk.skip(16), 8 * first)
}

/// No row is packed at the start, and all of them are `Pack`.
pub(crate) proof fn lemma_packed_ends(p: Params, words: Seq<u8>, pk: Seq<u8>)
    requires
        16 * p.n <= words.len(),
        pk.len() >= 16,
        8 * (pk.len() - 16) == p.log_q * (p.n * 8),
    ensures
        packed_below(p, words, pk, 0),
        packed_below(p, words, pk, p.n as int)
            ==> pk.skip(16) == codec::pack(p, mat(p, words.take(16 * p.n as int), p.n, 8), p.n, 8),
{
    reveal(packed_below);
    if packed_below(p, words, pk, p.n as int) {
        let front = words.take(16 * p.n as int);
        assert forall|e: int| 0 <= e < p.n * 8 implies #[trigger] word(front, e) % q(p) == field(p.log_q, pk.skip(16), e) by {
            assert(word(front, e) == word(words, e));
        }
        lemma_holds_fields(p, front, pk.skip(16), p.n, 8);
    }
}

/// Bytes past the rows may change.
pub(crate) proof fn lemma_packed_same(p: Params, before: Seq<u8>, after: Seq<u8>, pk: Seq<u8>, first: int)
    requires
        0 <= 16 * first <= before.len(),
        after.len() == before.len(),
        after.take(16 * first) == before.take(16 * first),
        packed_below(p, before, pk, first),
    ensures
        packed_below(p, after, pk, first),
{
    reveal(packed_below);
    let (x, y) = (after.take(16 * first), before.take(16 * first));
    assert forall|e: int| 0 <= e < 8 * first implies #[trigger] word(after, e) % q(p) == field(p.log_q, pk.skip(16), e) by {
        assert(word(after, e) == word(x, e));
        assert(word(before, e) == word(y, e));
    }
}

/// Eight more rows are packed. The words of the earlier rows are unchanged.
pub(crate) proof fn lemma_packed_next(
    p: Params,
    words: Seq<u8>,
    words_after: Seq<u8>,
    pk: Seq<u8>,
    pk_after: Seq<u8>,
    first: int,
    filled: int,
    out: Seq<u8>,
)
    requires
        p.log_q == 15 || p.log_q == 16,
        0 <= first,
        filled == 16 + if p.log_q == 15 { 15 * first } else { 16 * first },
        out.len() == 8 * p.log_q,
        filled + out.len() <= pk.len(),
        pk_after == pk.take(filled) + out + pk.skip(filled + out.len()),
        16 * first + 128 <= words.len(),
        words_after.len() == words.len(),
        words_after.take(16 * first) == words.take(16 * first),
        packed_below(p, words, pk, first),
        holds_fields(p, words_after.subrange(16 * first, 16 * first + 128), out, 64),
    ensures
        packed_below(p, words_after, pk_after, first + 8),
{
    reveal(packed_below);
    let d = p.log_q;
    let (x, y) = (pk.skip(16), pk_after.skip(16));
    let at = filled - 16;
    let rows = words_after.subrange(16 * first, 16 * first + 128);
    let (u, v) = (words_after.take(16 * first), words.take(16 * first));
    assert(y.subrange(0, at) =~= x.subrange(0, at));
    assert(y.subrange(at, at + out.len()) =~= out);
    assert forall|e: int| 0 <= e < 8 * (first + 8) implies #[trigger] word(words_after, e) % q(p) == field(d, y, e) by {
        if e < 8 * first {
            assert((e + 1) * d <= 8 * at && 0 * d == 0) by (nonlinear_arith)
                requires
                    e + 1 <= 8 * first,
                    (d == 15 && at == 15 * first) || (d == 16 && at == 16 * first),
            ;
            lemma_field_window(d, x, 0, at, 0, e);
            lemma_field_window(d, y, 0, at, 0, e);
            assert(word(words_after, e) == word(u, e));
            assert(word(words, e) == word(v, e));
        } else {
            let h = e - 8 * first;
            assert((h + 1) * d <= 8 * (8 * d) && 8 * at == (8 * first) * d) by (nonlinear_arith)
                requires
                    h + 1 <= 64,
                    (d == 15 && at == 15 * first) || (d == 16 && at == 16 * first),
            ;
            lemma_field_window(d, y, at, out.len() as int, 8 * first, h);
            assert(word(words_after, e) == word(rows, h));
        }
    }
}

} // verus!
