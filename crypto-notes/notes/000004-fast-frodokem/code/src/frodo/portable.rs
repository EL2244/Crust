//! Plain-Rust twins of the routines of `super::kernel`, proved to copies of their contracts.
//!
//! They show that each contract can be met. A test holds each copy to the text in `kernel.rs`.
//! Only tests run them, and they are not constant time. The twin of `shake_rows` calls
//! `crate::sha3::shake128`, so it rests on the contracts of the crate's Keccak routines.

use super::hash::add_whole_block;
use super::hash::store_whole_block;
use super::kernel::AesForm;
use super::kernel::Layout;
use super::kernel::RowsForm;
use super::kernel::ShakeRows;
use super::kernel::Squeeze;
#[cfg(verus_keep_ghost)]
use super::kernel::riding_blocks;
#[cfg(verus_keep_ghost)]
use super::kernel::rows_per_call;
#[cfg(verus_keep_ghost)]
use super::kernel::shake_lanes;
#[cfg(verus_keep_ghost)]
use super::kernel::squeeze_lanes;
#[cfg(verus_keep_ghost)]
use super::kernel::tile_rows;
#[cfg(verus_keep_ghost)]
use super::math::bits::lemma_sum_ext;
#[cfg(verus_keep_ghost)]
use super::math::sponge::lemma_block_index;
#[cfg(verus_keep_ghost)]
use super::math::sums::lemma_dot_comm;
#[cfg(verus_keep_ghost)]
use super::spec::generate::aes_input;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
#[cfg(verus_keep_ghost)]
use super::spec::sum;
use crate::aes::portable as aes;
#[cfg(verus_keep_ghost)]
use crate::aes::spec::add_round_key;
#[cfg(verus_keep_ghost)]
use crate::aes::spec::rounds;
use crate::bytes::clear;
use crate::bytes::copy_at;
#[cfg(verus_keep_ghost)]
use crate::sha3::group;
use crate::sha3::load_le64;
use crate::sha3::portable::keccak_f1600;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The entries of a row or a column, by index.
type Terms = spec_fn(int) -> int;

/// One more term of a product, added modulo `2^16`.
proof fn lemma_dot_step(start: int, i: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int)
    ensures
        (start + dot(i + 1, x, y)) % 0x1_0000 == ((start + dot(i, x, y)) % 0x1_0000 + x(i as int) * y(i as int)) % 0x1_0000,
{
    let term = x(i as int) * y(i as int);
    assert(dot(i + 1, x, y) == dot(i, x, y) + term);
    lemma_add_mod_noop_right(term, start + dot(i, x, y), 0x1_0000);
}

/// Entry `[k,j]` of a matrix of 8 rows of `n` has a place of its own.
proof fn lemma_place(n: int, k: int, j: int)
    requires
        0 <= k < 8,
        0 <= j < n,
    ensures
        0 <= k * n,
        k * n + n <= 8 * n,
        (k + 1) * n == k * n + n,
        forall|k2: int, j2: int| 0 <= j2 < n && #[trigger] (k2 * n + j2) == k * n + j ==> k2 == k && j2 == j,
{
    assert(0 <= k * n && k * n + n <= 8 * n && (k + 1) * n == k * n + n) by (nonlinear_arith)
        requires
            0 <= k < 8,
            0 < n,
    ;
    assert forall|k2: int, j2: int| 0 <= j2 < n && #[trigger] (k2 * n + j2) == k * n + j implies k2 == k && j2 == j by {
        lemma_fundamental_div_mod_converse(k * n + j, n, k, j);
        lemma_fundamental_div_mod_converse(k * n + j, n, k2, j2);
    }
}

/// Entry `j` of `f` is the word at byte `at + j step` of `x`.
spec fn strided(x: Seq<u8>, at: int, step: int, f: Terms, j: int) -> bool {
    at + j * step + 2 <= x.len() && f(j) == x[at + j * step] + 256 * x[at + j * step + 1]
}

/// Dot products of vectors that agree are equal.
proof fn lemma_dot_ext(n: nat, x: Terms, x2: Terms, y: Terms, y2: Terms)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] x(k) == x2(k),
        forall|k: int| 0 <= k < n ==> #[trigger] y(k) == y2(k),
    ensures
        dot(n, x, y) == dot(n, x2, y2),
{
    lemma_sum_ext(n, |k: int| x(k) * y(k), |k: int| x2(k) * y2(k));
}

/// Row `r` of `count` ends inside the rows.
proof fn lemma_row(r: int, count: int, stride: int)
    requires
        0 <= r < count,
        0 <= stride,
    ensures
        0 <= r * stride,
        r * stride + stride <= count * stride,
        (r + 1) * stride == r * stride + stride,
{
    assert(0 <= r * stride && r * stride + stride <= count * stride && (r + 1) * stride == r * stride + stride) by (nonlinear_arith)
        requires
            0 <= r < count,
            0 <= stride,
    ;
}

/// Each entry has a place of its own, row by row or in tiles.
proof fn lemma_places(tiled: bool, n: nat, k: int, j: int, k2: int, j2: int)
    requires
        n % 8 == 0,
        0 <= k < 8,
        0 <= j < n,
        0 <= k2 < 8,
        0 <= j2 < n,
    ensures
        0 <= place(tiled, n, k, j) < 8 * n,
        place(tiled, n, k, j) == place(tiled, n, k2, j2) ==> k == k2 && j == j2,
{
    if tiled {
        let (g, t, g2, t2, h) = (j / 8, j % 8, j2 / 8, j2 % 8, n / 8);
        assert(j == 8 * g + t && 0 <= t < 8 && j2 == 8 * g2 + t2 && 0 <= t2 < 8);
        assert(n == 8 * h && 0 <= g < h);
        assert(g < g2 || g == g2 || g2 < g);
    } else {
        lemma_place(n as int, k, j);
    }
}

/// Rows before row `r` keep their bytes when only later bytes change.
proof fn lemma_rows_kept(before: Seq<u8>, after: Seq<u8>, stride: int, len: int, r: int, r2: int)
    requires
        0 <= r2 < r,
        0 <= len <= stride,
        r * stride <= before.len(),
        before.len() == after.len(),
        forall|t: int| 0 <= t < r * stride ==> #[trigger] after[t] == before[t],
    ensures
        after.subrange(r2 * stride, r2 * stride + len) == before.subrange(r2 * stride, r2 * stride + len),
{
    lemma_row(r2, r, stride);
    assert(after.subrange(r2 * stride, r2 * stride + len) =~= before.subrange(r2 * stride, r2 * stride + len));
}

/// Entry `[r,k]` of the product of stored rows with `S`.
#[verifier::opaque]
spec fn entry_as(n: nat, rows: Seq<u8>, stride: nat, st: Seq<u8>, r: int, k: int) -> int {
    dot(n, |j: int| stored(rows, stride)(0 + r, j), |j: int| word(st, k * n + j)) % 0x1_0000
}

/// Entry `[k,j]` after stored rows are added.
#[verifier::opaque]
spec fn entry_sa(tiled: bool, n: nat, rows: Seq<u8>, stride: nat, first: int, count: nat, s: Seq<u8>, before: Seq<u8>, k: int, j: int) -> int {
    (word(before, place(tiled, n, k, j)) + dot(count, |r: int| word(s, k * n + first + r), |r: int| stored(rows, stride)(r, j))) % 0x1_0000
}

/// Entry `[k,j]` of `S A`.
#[verifier::opaque]
spec fn entry_tile(n: nat, rk: Seq<u8>, s: Seq<u8>, k: int, j: int) -> int {
    dot(n, |i: int| word(s, k * n + i), |i: int| aes_matrix(rk)(i, j)) % 0x1_0000
}

/// `rows` holds `count` rows from `first` and `width` columns from `column` of the matrix of `rk`.
spec fn holds_aes(rows: Seq<u8>, rk: Seq<u8>, first: int, count: int, column: int, width: nat) -> bool {
    forall|r: int, j: int| 0 <= r < count && 0 <= j < width ==> #[trigger] stored(rows, 2 * width)(r, j) == aes_entry(rk, first + r, column + j)
}

/// A product with stored rows of `A` is a product with `A`.
proof fn lemma_as(n: nat, rows: Seq<u8>, rk: Seq<u8>, first: int, count: nat, st: Seq<u8>, out: Seq<u8>)
    requires
        holds_aes(rows, rk, first, count as int, 0, n),
        is_as(n, stored(rows, 2 * n), 0, count, st, out),
    ensures
        is_as(n, aes_matrix(rk), first, count, st, out),
{
    reveal(is_as);
    assert forall|r: int, k: int| 0 <= r < count && 0 <= k < 8 implies #[trigger] word(out, 8 * r + k)
        == dot(n, |j: int| aes_matrix(rk)(first + r, j), |j: int| word(st, k * n + j)) % 0x1_0000 by {
        let y = |j: int| word(st, k * n + j);
        lemma_dot_ext(n, |j: int| stored(rows, 2 * n)(0 + r, j), |j: int| aes_matrix(rk)(first + r, j), y, y);
    }
}

/// All rows of `A` added to zero are `S A`.
proof fn lemma_sa(n: nat, rows: Seq<u8>, rk: Seq<u8>, s: Seq<u8>, zero: Seq<u8>, out: Seq<u8>)
    requires
        zero.len() == 16 * n,
        forall|t: int| 0 <= t < zero.len() ==> #[trigger] zero[t] == 0u8,
        holds_aes(rows, rk, 0, n as int, 0, n),
        adds_rows(false, n, stored(rows, 2 * n), 0, n, s, zero, out),
    ensures
        is_sa(false, n, aes_matrix(rk), s, out),
{
    reveal(is_sa);
    reveal(adds_rows);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(out, place(false, n, k, j))
        == dot(n, |i: int| word(s, k * n + i), |i: int| aes_matrix(rk)(i, j)) % 0x1_0000 by {
        lemma_place(n as int, k, j);
        assert(word(zero, place(false, n, k, j)) == 0);
        lemma_dot_ext(
            n,
            |r: int| word(s, k * n + 0 + r),
            |i: int| word(s, k * n + i),
            |r: int| stored(rows, 2 * n)(r, j),
            |i: int| aes_matrix(rk)(i, j),
        );
    }
}

/// Where [`index_term`] of index `i` stands in the table.
spec fn term_at(layout: Layout, i: int) -> int {
    match layout {
        Layout::Mla => 32 * i,
        Layout::Dot => 128 * (i / 4) + 16 * (i % 4),
    }
}

/// Byte `t` of the table belongs to index `i`.
spec fn owns(layout: Layout, i: int, t: int) -> bool {
    match layout {
        Layout::Mla => 32 * i <= t < 32 * i + 32,
        Layout::Dot => term_at(layout, i) <= t < term_at(layout, i) + 16
            || (128 * (i / 4) + 64 <= t < 128 * (i / 4) + 96 && t % 4 == i % 4),
    }
}

/// The table holds entry `[k,i]` of the operand.
spec fn holds_entry(layout: Layout, table: Seq<u8>, s: Seq<u8>, n: nat, k: int, i: int) -> bool {
    match layout {
        Layout::Mla => word(table, 16 * i + 8 + k) == word(s, k * n + i),
        Layout::Dot => table[128 * (i / 4) + 64 + 4 * k + i % 4] == word(s, k * n + i) % 256,
    }
}

/// The table holds all that belongs to index `i`.
#[verifier::opaque]
spec fn holds_index(layout: Layout, table: Seq<u8>, s: Seq<u8>, rk: Seq<u8>, by_column: bool, n: nat, i: int) -> bool {
    &&& table.subrange(term_at(layout, i), term_at(layout, i) + 16) == index_term(rk, by_column, i)
    &&& forall|k: int| 0 <= k < 8 ==> #[trigger] holds_entry(layout, table, s, n, k, i)
}

/// What belongs to index `i` stays while its bytes do.
proof fn lemma_index_kept(layout: Layout, before: Seq<u8>, after: Seq<u8>, s: Seq<u8>, rk: Seq<u8>, by_column: bool, n: nat, i: int)
    requires
        0 <= i < n,
        n % 4 == 0,
        32 * n <= before.len(),
        after.len() == before.len(),
        forall|t: int| 0 <= t < 32 * n && owns(layout, i, t) ==> #[trigger] after[t] == before[t],
        holds_index(layout, before, s, rk, by_column, n, i),
    ensures
        holds_index(layout, after, s, rk, by_column, n, i),
{
    reveal(holds_index);
    let at = term_at(layout, i);
    let (g, r, h) = (i / 4, i % 4, n / 4);
    assert(i == 4 * g + r && 0 <= r < 4 && n == 4 * h && g < h);
    assert forall|t: int| at <= t < at + 16 implies #[trigger] after[t] == before[t] by {
        assert(owns(layout, i, t));
    }
    assert(after.subrange(at, at + 16) =~= before.subrange(at, at + 16));
    assert forall|k: int| 0 <= k < 8 implies #[trigger] holds_entry(layout, after, s, n, k, i) by {
        assert(holds_entry(layout, before, s, n, k, i));
        if layout == Layout::Dot {
            let t = 128 * g + 64 + 4 * k + r;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t, 4, 32 * g + 16 + k, r);
            assert(owns(layout, i, t));
        } else {
            assert(owns(layout, i, 32 * i + 16 + 2 * k) && owns(layout, i, 32 * i + 16 + 2 * k + 1));
        }
    }
}

/// Two indices share no byte.
proof fn lemma_apart(layout: Layout, i: int, i2: int, t: int)
    requires
        0 <= i2 < i,
        owns(layout, i2, t),
    ensures
        !owns(layout, i, t),
{
    let (g, r, g2, r2) = (i / 4, i % 4, i2 / 4, i2 % 4);
    assert(i == 4 * g + r && i2 == 4 * g2 + r2 && 0 <= r < 4 && 0 <= r2 < 4);
    assert(g2 < g || (g2 == g && r2 < r));
}

/// The sum that `Layout::Dot` keeps for row `k`.
#[verifier::opaque]
spec fn row_sum(s: Seq<u8>, n: nat, k: int) -> int {
    (128 * sum(n, |i: int| word(s, k * n + i))) % 0x1_0000
}

/// A table that holds every index, and the sums, is what `prepare` promises.
proof fn lemma_prepared(layout: Layout, table: Seq<u8>, s: Seq<u8>, rk: Seq<u8>, by_column: bool, n: nat)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] holds_index(layout, table, s, rk, by_column, n, i),
        layout == Layout::Dot ==> forall|k: int| 0 <= k < 8 ==> #[trigger] word(table, 16 * n + 120 + k) == row_sum(s, n, k),
    ensures
        holds_operand(layout, table, s, n),
        holds_terms(layout, table, rk, by_column, n),
{
    reveal(holds_operand);
    reveal(holds_terms);
    reveal(row_sum);
    assert forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n implies #[trigger] holds_entry(layout, table, s, n, k, i) by {
        assert(holds_index(layout, table, s, rk, by_column, n, i));
        reveal(holds_index);
    }
    assert forall|k: int, i: int| #![trigger word(s, k * n + i)] 0 <= k < 8 && 0 <= i < n implies match layout {
        Layout::Mla => word(table, 16 * i + 8 + k) == word(s, k * n + i),
        Layout::Dot => table[128 * (i / 4) + 64 + 4 * k + i % 4] == word(s, k * n + i) % 256,
    } by {
        assert(holds_entry(layout, table, s, n, k, i));
    }
    assert forall|i: int| 0 <= i < n implies table.subrange(term_at(layout, i), term_at(layout, i) + 16)
        == #[trigger] index_term(rk, by_column, i) by {
        assert(holds_index(layout, table, s, rk, by_column, n, i));
        reveal(holds_index);
    }
}

/// An entry of the operand is small and is in the table.
proof fn lemma_entry(layout: Layout, table: Seq<u8>, s: Seq<u8>, n: nat, k: int, i: int)
    requires
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, table, s, n),
        0 <= k < 8,
        0 <= i < n,
    ensures
        holds_entry(layout, table, s, n, k, i),
        small(word(s, k * n + i)),
        0 <= word(s, k * n + i) < 0x1_0000,
{
    reveal(holds_operand);
    reveal(all_small);
    lemma_place(n as int, k, i);
}

} // verus!

/// Word `i` of `m`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        2 * i + 2 <= m@.len(),
    ensures
        r == word(m@, i as int),
        r < 0x1_0000,
))]
fn get(m: &[u8], i: usize) -> u64 {
    u64::from(m[2 * i]) + 256 * u64::from(m[2 * i + 1])
}

/// Sets word `i` of `m`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        2 * i + 2 <= old(m)@.len(),
        v < 0x1_0000,
    ensures
        final(m)@.len() == old(m)@.len(),
        word(final(m)@, i as int) == v,
        forall|t: int| 0 <= t && 2 * t + 2 <= old(m)@.len() && t != i ==> #[trigger] word(final(m)@, t) == word(old(m)@, t),
))]
fn put(m: &mut [u8], i: usize, v: u64) {
    m[2 * i] = (v % 256) as u8;
    m[2 * i + 1] = (v / 256) as u8;
}

/// `(start + x y) mod 2^16`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        start < 0x1_0000,
        x < 0x1_0000,
        y < 0x1_0000,
    ensures
        r == (start + x * y) % 0x1_0000,
        r < 0x1_0000,
))]
const fn mul_add(start: u64, x: u64, y: u64) -> u64 {
    proof! {
        assert(x * y <= 0x1_0000_0000) by (nonlinear_arith)
            requires
                x < 0x1_0000,
                y < 0x1_0000,
        ;
    }
    (start + x * y) % 0x1_0000
}

/// The sample of the word `r`, modulo `2^16`.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == sample_word(table@, r as int) % 0x1_0000,
))]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "the prover reads the remainder"
)]
fn sample_one(table: &[u8; 24], r: u64) -> u64 {
    proof! {
        reveal(sample_word);
    }
    let mut e = 0u64;
    let mut i = 0usize;
    proof_decl! {
        let ghost f = |t: int| if r as int / 2 > word(table@, t) { 1int } else { 0int };
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 12,
            e <= i,
            f == (|t: int| if r as int / 2 > word(table@, t) { 1int } else { 0int }),
            e == sum(i as nat, f),
        decreases 12 - i,
    ))]
    while i < 12 {
        if r / 2 > get(table, i) {
            e += 1;
        }
        i += 1;
    }
    if r % 2 == 0 {
        e
    } else {
        (0x1_0000 - e) % 0x1_0000
    }
}

/// The twin of `kernel::sample`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        0 < old(x)@.len() <= 0x1_0000,
        old(x)@.len() % 128 == 0,
        forall|i: int| 0 <= i < 12 ==> #[trigger] word(table@, i) <= 32767,
    ensures
        final(x)@.len() == old(x)@.len(),
        samples(table@, old(x)@, final(x)@),
))]
pub(crate) fn sample(x: &mut [u8], table: &[u8; 24]) {
    let words = x.len() / 2;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words,
            words == old(x)@.len() / 2,
            x@.len() == old(x)@.len(),
            forall|t: int| 0 <= t < i ==> #[trigger] word(x@, t) == sample_word(table@, word(old(x)@, t)) % 0x1_0000,
            forall|t: int| i <= t < words ==> #[trigger] word(x@, t) == word(old(x)@, t),
        decreases words - i,
    ))]
    while i < words {
        let v = sample_one(table, get(x, i));
        put(x, i, v);
        i += 1;
    }
    proof! {
        reveal(samples);
    }
}

/// The input block of row `i` and column `j`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        i <= 1344,
        j <= 1344,
    ensures
        r@ == aes_input(i as int, j as int),
))]
fn input_block(i: usize, j: usize) -> [u8; 16] {
    let mut block = [0u8; 16];
    block[0] = (i % 256) as u8;
    block[1] = (i / 256) as u8;
    block[2] = (j % 256) as u8;
    block[3] = (j / 256) as u8;
    proof! {
        assert(block@ =~= aes_input(i as int, j as int));
    }
    block
}

/// The block that holds entries `j` to `j + 7` of row `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        i <= 1344,
        j <= 1344,
        j % 8 == 0,
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] word(r@, k) == aes_entry(rk@, i as int, j + k),
))]
fn aes_block(rk: &[u8; 176], i: usize, j: usize) -> [u8; 16] {
    let mut block = input_block(i, j);
    aes::encrypt_in_place(rk, &mut block);
    proof! {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] word(block@, k) == aes_entry(rk@, i as int, j + k) by {
            reveal(aes_entry);
            assert((j + k) % 8 == k);
        }
    }
    block
}

/// `count` rows from `first` and `width` columns from `column` of the matrix of `rk`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        first + count <= 1344,
        column + width <= 1344,
        column % 8 == 0,
        width % 8 == 0,
    ensures
        r@.len() == count * (2 * width),
        holds_aes(r@, rk@, first as int, count as int, column as int, width as nat),
))]
fn aes_rows(rk: &[u8; 176], first: usize, count: usize, column: usize, width: usize) -> Vec<u8> {
    proof! {
        assert(count * (2 * width) <= 1344 * 2688) by (nonlinear_arith)
            requires
                count <= 1344,
                width <= 1344,
        ;
    }
    let mut rows: Vec<u8> = alloc::vec![0; count * (2 * width)];
    let mut r = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first + count <= 1344,
            column + width <= 1344,
            column % 8 == 0,
            width % 8 == 0,
            r <= count,
            rows@.len() == count * (2 * width),
            rows@.len() <= 1344 * 2688,
            holds_aes(rows@, rk@, first as int, r as int, column as int, width as nat),
        decreases count - r,
    ))]
    while r < count {
        proof! {
            lemma_row(r as int, count as int, 2 * width);
        }
        let at = r * (2 * width);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first + count <= 1344,
            column + width <= 1344,
            column % 8 == 0,
            width % 8 == 0,
            j % 8 == 0,
            j <= width,
            r < count,
            at == r * (2 * width),
            at + 2 * width <= rows@.len() <= 1344 * 2688,
            rows@.len() == count * (2 * width),
            holds_aes(rows@, rk@, first as int, r as int, column as int, width as nat),
            forall|t: int| 0 <= t < j ==> #[trigger] stored(rows@, (2 * width) as nat)(r as int, t) == aes_entry(rk@, first + r, column + t),
        decreases width - j,
    ))]
        while j < width {
            let block = aes_block(rk, first + r, column + j);
            proof_decl! {
                let ghost before = rows@;
                let ghost w = (2 * width) as nat;
            }
            copy_at(rows.as_mut_slice(), at + 2 * j, &block);
            proof! {
                assert forall|r2: int, t: int| 0 <= r2 < r && 0 <= t < width implies #[trigger] stored(rows@, w)(r2, t)
                    == aes_entry(rk@, first + r2, column + t) by {
                    lemma_row(r2, r as int, w as int);
                    assert(stored(rows@, w)(r2, t) == stored(before, w)(r2, t));
                }
                assert forall|t: int| 0 <= t < j + 8 implies #[trigger] stored(rows@, w)(r as int, t) == aes_entry(rk@, first + r, column + t) by {
                    if t < j {
                        assert(stored(rows@, w)(r as int, t) == stored(before, w)(r as int, t));
                    } else {
                        assert(stored(rows@, w)(r as int, t) == word(block@, t - j));
                    }
                }
            }
            j += 8;
        }
        r += 1;
    }
    rows
}

/// `start` plus the product of `n` words of `x`, from byte `at` in steps of `step` bytes, with the
/// words of `y` from word `from`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(f): Ghost<Terms>, Ghost(g): Ghost<Terms>
    requires
        start < 0x1_0000,
        2 * (from + n) <= y@.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] strided(x@, at as int, step as int, f, j),
        forall|j: int| 0 <= j < n ==> #[trigger] g(j) == word(y@, from + j),
    ensures
        r == (start + dot(n as nat, f, g)) % 0x1_0000,
        r < 0x1_0000,
))]
fn dot_from(start: u64, x: &[u8], at: usize, step: usize, y: &[u8], from: usize, n: usize) -> u64 {
    let mut acc = start;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n,
            2 * (from + n) <= y.len(),
            x@.len() == x.len(),
            forall|t: int| 0 <= t < n ==> #[trigger] strided(x@, at as int, step as int, f, t),
            forall|t: int| 0 <= t < n ==> #[trigger] g(t) == word(y@, from + t),
            acc < 0x1_0000,
            acc == (start + dot(j as nat, f, g)) % 0x1_0000,
        decreases n - j,
    ))]
    while j < n {
        proof! {
            assert(strided(x@, at as int, step as int, f, j as int));
            lemma_dot_step(start as int, j as nat, f, g);
        }
        let p = at + j * step;
        acc = mul_add(
            acc,
            u64::from(x[p]) + 256 * u64::from(x[p + 1]),
            get(y, from + j),
        );
        j += 1;
    }
    acc
}

/// `out :=` the product of `count` stored rows with `S`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        count <= n <= 1344,
        old(out)@.len() == 16 * count,
        st@.len() == 16 * n,
        2 * n <= stride <= 4096,
        rows@.len() == count * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        is_as(n as nat, stored(rows@, stride as nat), 0, count as nat, st@, final(out)@),
))]
fn mul_rows(out: &mut [u8], st: &[u8], rows: &[u8], n: usize, stride: usize, count: usize) {
    let mut at = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count <= n <= 1344,
            at <= 8 * count,
            out@.len() == 16 * count,
            st@.len() == 16 * n,
            2 * n <= stride,
            rows.len() == count * stride,
            forall|t: int| 0 <= t < at ==> #[trigger] word(out@, t) == entry_as(n as nat, rows@, stride as nat, st@, t / 8, t % 8),
        decreases 8 * count - at,
    ))]
    while at < 8 * count {
        let (r, k) = (at / 8, at % 8);
        proof! {
            lemma_place(n as int, k as int, 0);
            lemma_row(r as int, count as int, stride as int);
        }
        proof_decl! {
            let ghost f = |j: int| stored(rows@, stride as nat)(0 + r, j);
        }
        proof! {
            assert(forall|j: int| 0 <= j < n ==> #[trigger] strided(rows@, r * stride, 2, f, j));
        }
        proof_with! { Ghost(f), Ghost(|j: int| word(st@, k * n + j)) }
        let v = dot_from(0, rows, r * stride, 2, st, k * n, n);
        proof! {
            assert(v == entry_as(n as nat, rows@, stride as nat, st@, r as int, k as int)) by {
                reveal(entry_as);
            }
        }
        put(out, at, v);
        at += 1;
    }
    proof! {
        assert forall|r: int, k: int| 0 <= r < count && 0 <= k < 8 implies #[trigger] word(out@, 8 * r + k)
            == entry_as(n as nat, rows@, stride as nat, st@, r, k) by {
            assert((8 * r + k) / 8 == r && (8 * r + k) % 8 == k);
        }
        reveal(entry_as);
        reveal(is_as);
    }
}

/// `out +=` the product of the columns of `S` from `first` on with `count` stored rows.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        first + count <= n,
        2 * n <= stride <= 4096,
        rows@.len() == count * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        adds_rows(tiled, n as nat, stored(rows@, stride as nat), first as int, count as nat, s@, old(out)@, final(out)@),
))]
#[expect(clippy::too_many_arguments, reason = "the arguments of both routines")]
fn add_rows(
    tiled: bool,
    out: &mut [u8],
    s: &[u8],
    first: usize,
    rows: &[u8],
    n: usize,
    stride: usize,
    count: usize,
) {
    let (mut k, mut j) = (0usize, 0usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            k <= 8,
            j < n,
            k == 8 ==> j == 0,
            out@.len() == 16 * n,
            s@.len() == 16 * n,
            first + count <= n,
            2 * n <= stride,
            rows@.len() == count * stride,
            forall|k2: int, j2: int| 0 <= k2 < 8 && 0 <= j2 < n ==> #[trigger] word(out@, place(tiled, n as nat, k2, j2))
                == if k2 < k || (k2 == k && j2 < j) {
                    entry_sa(tiled, n as nat, rows@, stride as nat, first as int, count as nat, s@, old(out)@, k2, j2)
                } else {
                    word(old(out)@, place(tiled, n as nat, k2, j2))
                },
        decreases 8 - k, n - j,
    ))]
    while k < 8 {
        proof_decl! {
            let ghost before = out@;
            let ghost f = |r: int| stored(rows@, stride as nat)(r, j as int);
            let ghost g = |r: int| word(s@, k * n + first + r);
        }
        proof! {
            lemma_place(n as int, k as int, j as int);
            lemma_places(tiled, n as nat, k as int, j as int, 0, 0);
            assert forall|r: int| 0 <= r < count implies #[trigger] strided(rows@, 2 * j, stride as int, f, r) by {
                lemma_row(r, count as int, stride as int);
            }
        }
        let at = if tiled {
            64 * (j / 8) + 8 * k + j % 8
        } else {
            k * n + j
        };
        proof! {
            assert(at == place(tiled, n as nat, k as int, j as int));
        }
        let start = get(out, at);
        proof_with! { Ghost(f), Ghost(g) }
        let v = dot_from(start, rows, 2 * j, stride, s, k * n + first, count);
        put(out, at, v);
        proof! {
            assert(v == entry_sa(tiled, n as nat, rows@, stride as nat, first as int, count as nat, s@, old(out)@, k as int, j as int)) by {
                reveal(entry_sa);
                lemma_dot_comm(count as nat, f, g);
            }
            assert forall|k2: int, j2: int| 0 <= k2 < 8 && 0 <= j2 < n && !(k2 == k && j2 == j) implies
                #[trigger] word(out@, place(tiled, n as nat, k2, j2)) == word(before, place(tiled, n as nat, k2, j2)) by {
                lemma_places(tiled, n as nat, k2, j2, k as int, j as int);
            }
        }
        j += 1;
        if j == n {
            j = 0;
            k += 1;
        }
    }
    proof! {
        reveal(entry_sa);
        reveal(adds_rows);
    }
}

/// A state as an array.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        s@.len() == 25,
    ensures
        r@ == s@,
))]
fn array(s: &[u64]) -> [u64; 25] {
    let mut r = [0u64; 25];
    r.copy_from_slice(s);
    r
}

/// Permutes `s` `blocks` times, and writes a block after each time unless `rate` is zero.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 0 || rate == 136 || rate == 168,
        old(out)@.len() == blocks * rate,
    ensures
        final(out)@.len() == old(out)@.len(),
        rate != 0 ==> final(out)@ == squeezed(old(s)@, rate as nat, old(out)@.len()),
        final(s)@ == iter_p(old(s)@, blocks as nat),
))]
fn squeeze(s: &mut [u64; 25], out: &mut [u8], blocks: usize, rate: usize) {
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rate == 0 || rate == 136 || rate == 168,
            k <= blocks,
            out.len() == blocks * rate,
            out@.len() == old(out)@.len(),
            s@ == iter_p(old(s)@, k as nat),
            forall|t: int| 0 <= t < k * rate ==> #[trigger] out@[t] == state_byte(iter_p(old(s)@, (t / rate as int + 1) as nat), t % rate as int),
        decreases blocks - k,
    ))]
    while k < blocks {
        keccak_f1600(s);
        proof_decl! {
            let ghost before = out@;
        }
        proof! {
            lemma_row(k as int, blocks as int, rate as int);
        }
        if rate != 0 {
            let (_, rest) = out.split_at_mut(k * rate);
            let (block, _) = rest.split_at_mut(rate);
            store_whole_block(s, block);
            proof! {
                assert forall|t: int| 0 <= t < k * rate + rate implies #[trigger] out@[t]
                    == state_byte(iter_p(old(s)@, (t / rate as int + 1) as nat), t % rate as int) by {
                    if t < k * rate {
                        assert(out@[t] == before[t]);
                    } else {
                        lemma_block_index(k as int, t - k * rate, rate as int, 0);
                        assert(out@[t] == block@[t - k * rate]);
                    }
                }
            }
        }
        k += 1;
    }
    proof! {
        reveal(squeezed);
        if rate != 0 {
            assert(out@ =~= squeezed(old(s)@, rate as nat, out@.len()));
        }
    }
}

/// Squeezes from the state that `scratch` begins with.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        200 <= scratch@.len(),
        rate == 136 || rate == 168,
        old(stream)@.len() == blocks * rate,
    ensures
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(lanes(scratch@), rate as nat, old(stream)@.len()),
))]
fn squeeze_scratch(stream: &mut [u8], scratch: &[u8], blocks: usize, rate: usize) {
    let mut s = [0u64; 25];
    let mut l = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            l <= 25,
            200 <= scratch@.len(),
            forall|t: int| 0 <= t < l ==> #[trigger] s@[t] == le64_at(scratch@, 8 * t),
        decreases 25 - l,
    ))]
    while l < 25 {
        s[l] = load_le64(scratch, 8 * l);
        l += 1;
    }
    proof! {
        assert(s@ =~= lanes(scratch@));
    }
    squeeze(&mut s, stream, blocks, rate);
}

/// The twin of `kernel::aes_as`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        st@.len() == 16 * n,
        old(scratch)@.len() == 30976 + 16 * n,
        rate == 136 || rate == 168,
        blocks <= riding_blocks(n as nat),
        old(stream)@.len() == blocks * rate,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_as(n as nat, aes_matrix(rk@), 0, n as nat, st@, final(out)@),
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(lanes(old(scratch)@), rate as nat, old(stream)@.len()),
))]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn aes_as(
    _form: AesForm,
    out: &mut [u8],
    st: &[u8],
    rk: &[u8; 176],
    stream: &mut [u8],
    scratch: &mut [u8],
    n: usize,
    blocks: usize,
    rate: usize,
) {
    squeeze_scratch(stream, scratch, blocks, rate);
    let rows = aes_rows(rk, 0, n, 0, n);
    mul_rows(out, st, rows.as_slice(), n, 2 * n, n);
    proof! {
        lemma_as(n as nat, rows@, rk@, 0, n as nat, st@, out@);
    }
}

/// The twin of `kernel::aes_sa`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        old(scratch)@.len() == 30976 + 16 * n,
        rate == 136 || rate == 168,
        blocks <= riding_blocks(n as nat),
        old(stream)@.len() == blocks * rate,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_sa(false, n as nat, aes_matrix(rk@), s@, final(out)@),
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(lanes(old(scratch)@), rate as nat, old(stream)@.len()),
))]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn aes_sa(
    _form: AesForm,
    out: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    stream: &mut [u8],
    scratch: &mut [u8],
    n: usize,
    blocks: usize,
    rate: usize,
) {
    squeeze_scratch(stream, scratch, blocks, rate);
    let rows = aes_rows(rk, 0, n, 0, n);
    clear(out);
    proof_decl! {
        let ghost zero = out@;
    }
    add_rows(false, out, s, 0, rows.as_slice(), n, 2 * n, n);
    proof! {
        lemma_sa(n as nat, rows@, rk@, s@, zero, out@);
    }
}

/// The twin of `kernel::sponge2`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 1024,
        rate_in == 0 || rate_in == 136 || rate_in == 168,
        rate_out == 0 || rate_out == 136 || rate_out == 168,
        input@.len() == blocks * rate_in,
        old(out)@.len() == blocks * rate_out,
    ensures
        final(out)@.len() == old(out)@.len(),
        rate_in != 0 ==> group(final(states)@, 0) == absorb_blocks(group(old(states)@, 0), input@, rate_in as nat),
        rate_out != 0 ==> final(out)@ == squeezed(group(old(states)@, 1), rate_out as nat, old(out)@.len()),
        group(final(states)@, 1) == iter_p(group(old(states)@, 1), blocks as nat),
))]
pub(crate) fn sponge2(
    states: &mut [u64; 50],
    input: &[u8],
    out: &mut [u8],
    blocks: usize,
    rate_in: usize,
    rate_out: usize,
) {
    let (x, y) = states.split_at_mut(25);
    let (mut a, mut b) = (array(x), array(y));
    proof! {
        assert(a@ =~= group(old(states)@, 0) && b@ =~= group(old(states)@, 1));
    }
    let mut rest = input;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rate_in == 0 || rate_in == 136 || rate_in == 168,
            absorb_blocks(a@, rest@, rate_in as nat) == absorb_blocks(group(old(states)@, 0), input@, rate_in as nat),
        decreases rest@.len(),
    ))]
    while rate_in != 0 && rest.len() >= rate_in {
        let (block, after) = rest.split_at(rate_in);
        proof! {
            assert(block@ =~= rest@.take(rate_in as int) && after@ =~= rest@.skip(rate_in as int));
        }
        add_whole_block(&mut a, block);
        keccak_f1600(&mut a);
        rest = after;
    }
    squeeze(&mut b, out, blocks, rate_out);
    x.copy_from_slice(&a);
    y.copy_from_slice(&b);
    proof! {
        assert(group(states@, 0) =~= a@ && group(states@, 1) =~= b@);
    }
}

/// The twin of `kernel::shake_rows`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 16,
        168 * blocks + 8 <= stride <= 4096,
        old(out)@.len() == shake_lanes(form) * stride,
        first + shake_lanes(form) <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|r: int| 0 <= r < shake_lanes(form) ==> final(out)@.subrange(r * stride, r * stride + 168 * blocks)
            == shake128(#[trigger] row_input(seed@, first + r), (168 * blocks) as nat),
))]
pub(crate) fn shake_rows(
    form: ShakeRows,
    out: &mut [u8],
    seed: &[u8; 16],
    first: usize,
    blocks: usize,
    stride: usize,
) {
    let lanes = match form {
        ShakeRows::Zmm => 8,
        _ => 4,
    };
    let mut r = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= lanes <= 8,
            1 <= blocks <= 16,
            168 * blocks + 8 <= stride <= 4096,
            out@.len() == lanes * stride,
            first + lanes <= 0x1_0000,
            forall|r2: int| 0 <= r2 < r ==> out@.subrange(r2 * stride, r2 * stride + 168 * blocks)
                == shake128(#[trigger] row_input(seed@, first + r2), (168 * blocks) as nat),
        decreases lanes - r,
    ))]
    while r < lanes {
        let mut input = [0u8; 18];
        input[0] = ((first + r) % 256) as u8;
        input[1] = ((first + r) / 256) as u8;
        copy_at(&mut input, 2, seed);
        proof_decl! {
            let ghost before = out@;
        }
        proof! {
            assert(input@ =~= row_input(seed@, first + r));
            lemma_row(r as int, lanes as int, stride as int);
            lemma_row(r as int, 8, stride as int);
        }
        let (_, rest) = out.split_at_mut(r * stride);
        let (row, _) = rest.split_at_mut(168 * blocks);
        crate::sha3::shake128(&input, row);
        proof! {
            assert forall|r2: int| 0 <= r2 < r + 1 implies out@.subrange(r2 * stride, r2 * stride + 168 * blocks)
                == shake128(#[trigger] row_input(seed@, first + r2), (168 * blocks) as nat) by {
                if r2 < r {
                    lemma_rows_kept(before, out@, stride as int, 168 * blocks, r as int, r2);
                } else {
                    assert(out@.subrange(r2 * stride, r2 * stride + 168 * blocks) =~= row@);
                }
            }
        }
        r += 1;
    }
}

/// The twin of `kernel::rows_as`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        count == 4 || count == 8,
        old(out)@.len() == 16 * count,
        st@.len() == 16 * n,
        2 * n <= stride <= 4096,
        rows@.len() == count * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        is_as(n as nat, stored(rows@, stride as nat), 0, count as nat, st@, final(out)@),
))]
pub(crate) fn rows_as(
    _form: RowsForm,
    out: &mut [u8],
    st: &[u8],
    rows: &[u8],
    n: usize,
    stride: usize,
    count: usize,
) {
    mul_rows(out, st, rows, n, stride, count);
}

/// The twin of `kernel::rows_sa`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        first + rows_per_call(form) <= n,
        2 * n <= stride <= 4096,
        rows@.len() == rows_per_call(form) * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        adds_rows(false, n as nat, stored(rows@, stride as nat), first as int, rows_per_call(form), s@, old(out)@, final(out)@),
))]
pub(crate) fn rows_sa(
    form: RowsForm,
    out: &mut [u8],
    s: &[u8],
    first: usize,
    rows: &[u8],
    n: usize,
    stride: usize,
) {
    let count = match form {
        RowsForm::Avx2 => 4,
        _ => 8,
    };
    add_rows(false, out, s, first, rows, n, stride, count);
}

/// Two rounds of AES on the input block of row `i` and column `j`, before round key 2.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        i <= 1344,
        j <= 1344,
    ensures
        r@ == two_rounds(rk@, aes_input(i as int, j as int)),
))]
fn two(rk: &[u8; 176], i: usize, j: usize) -> [u8; 16] {
    let mut x = input_block(i, j);
    aes::add_round_key_in_place(&mut x, rk, 0);
    proof! {
        assert(x@ == rounds(aes_input(i as int, j as int), rk@, 0));
    }
    aes::sub_bytes_in_place(&mut x);
    aes::shift_rows_in_place(&mut x);
    aes::mix_columns_in_place(&mut x);
    aes::add_round_key_in_place(&mut x, rk, 1);
    aes::sub_bytes_in_place(&mut x);
    aes::shift_rows_in_place(&mut x);
    aes::mix_columns_in_place(&mut x);
    x
}

/// `index_term` of index `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        i <= 1344,
    ensures
        r@ == index_term(rk@, by_column, i as int),
))]
fn term(rk: &[u8; 176], by_column: bool, i: usize) -> [u8; 16] {
    let x = if by_column {
        two(rk, 0, i)
    } else {
        two(rk, i, 0)
    };
    let y = two(rk, 0, 0);
    let mut r = [0u8; 16];
    let mut t = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t <= 16,
            forall|u: int| 0 <= u < t ==> #[trigger] r@[u] == x@[u] ^ y@[u],
        decreases 16 - t,
    ))]
    while t < 16 {
        r[t] = x[t] ^ y[t];
        t += 1;
    }
    proof! {
        assert(r@ =~= add_round_key(x@, y@));
        reveal(index_term);
    }
    r
}

/// Writes what belongs to index `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        i < n,
        old(table)@.len() == 32 * n + 256,
        s@.len() == 16 * n,
    ensures
        final(table)@.len() == old(table)@.len(),
        holds_index(layout, final(table)@, s@, rk@, by_column, n as nat, i as int),
        forall|t: int| 0 <= t < old(table)@.len() && !owns(layout, i as int, t) ==> #[trigger] final(table)@[t] == old(table)@[t],
))]
fn write_index(
    layout: Layout,
    table: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    n: usize,
    by_column: bool,
    i: usize,
) {
    let at = match layout {
        Layout::Mla => 32 * i,
        Layout::Dot => 128 * (i / 4) + 16 * (i % 4),
    };
    let x = term(rk, by_column, i);
    copy_at(table, at, &x);
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            i < n,
            k <= 8,
            at == term_at(layout, i as int),
            table@.len() == 32 * n + 256,
            old(table)@.len() == 32 * n + 256,
            s@.len() == 16 * n,
            forall|t: int| at <= t < at + 16 ==> #[trigger] table@[t] == x@[t - at],
            forall|k2: int| 0 <= k2 < k ==> #[trigger] holds_entry(layout, table@, s@, n as nat, k2, i as int),
            forall|t: int| 0 <= t < table@.len() && !owns(layout, i as int, t) ==> #[trigger] table@[t] == old(table)@[t],
        decreases 8 - k,
    ))]
    while k < 8 {
        proof_decl! {
            let ghost before = table@;
        }
        proof! {
            lemma_place(n as int, k as int, i as int);
        }
        let w = get(s, k * n + i);
        match layout {
            Layout::Mla => {
                table[32 * i + 16 + 2 * k] = (w % 256) as u8;
                table[32 * i + 17 + 2 * k] = (w / 256) as u8;
            }
            Layout::Dot => table[128 * (i / 4) + 64 + 4 * k + i % 4] = (w % 256) as u8,
        }
        proof! {
            assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] holds_entry(layout, table@, s@, n as nat, k2, i as int) by {
                if k2 < k {
                    assert(holds_entry(layout, before, s@, n as nat, k2, i as int));
                }
            }
        }
        k += 1;
    }
    proof! {
        assert(table@.subrange(at as int, at + 16) =~= x@);
        reveal(holds_index);
    }
}

/// The sum that `Layout::Dot` keeps for row `k`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid_n(n as nat),
        k < 8,
        s@.len() == 16 * n,
    ensures
        r == row_sum(s@, n as nat, k as int),
        r < 0x1_0000,
))]
fn sum_of_row(s: &[u8], n: usize, k: usize) -> u64 {
    proof! {
        lemma_place(n as int, k as int, 0);
        reveal(row_sum);
    }
    let at = k * n;
    let (mut total, mut i) = (0u64, 0);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= 1344,
            at == k * n,
            at + n <= 8 * n,
            s@.len() == 16 * n,
            total <= 0x1_0000 * i,
            total == sum(i as nat, |t: int| word(s@, k * n + t)),
        decreases n - i,
    ))]
    while i < n {
        total += get(s, at + i);
        i += 1;
    }
    (128 * total) % 0x1_0000
}

/// The twin of `kernel::prepare`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(table)@.len() == 32 * n + 256,
        s@.len() == 16 * n,
        all_small(s@),
    ensures
        final(table)@.len() == old(table)@.len(),
        holds_operand(layout, final(table)@, s@, n as nat),
        holds_terms(layout, final(table)@, rk@, by_column, n as nat),
))]
pub(crate) fn prepare(
    layout: Layout,
    table: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    n: usize,
    by_column: bool,
) {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            i <= n,
            table@.len() == 32 * n + 256,
            s@.len() == 16 * n,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] holds_index(layout, table@, s@, rk@, by_column, n as nat, i2),
        decreases n - i,
    ))]
    while i < n {
        proof_decl! {
            let ghost before = table@;
        }
        write_index(layout, table, s, rk, n, by_column, i);
        proof! {
            assert forall|i2: int| 0 <= i2 < i implies #[trigger] holds_index(layout, table@, s@, rk@, by_column, n as nat, i2) by {
                assert forall|t: int| 0 <= t < 32 * n && owns(layout, i2, t) implies #[trigger] table@[t] == before[t] by {
                    lemma_apart(layout, i as int, i2, t);
                }
                lemma_index_kept(layout, before, table@, s@, rk@, by_column, n as nat, i2);
            }
        }
        i += 1;
    }
    proof_decl! {
        let ghost filled = table@;
    }
    let (_, tail) = table.split_at_mut(32 * n + 240);
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            k <= 8,
            tail@.len() == 16,
            s@.len() == 16 * n,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] word(tail@, k2) == row_sum(s@, n as nat, k2),
        decreases 8 - k,
    ))]
    while k < 8 {
        put(tail, k, sum_of_row(s, n, k));
        k += 1;
    }
    proof! {
        assert forall|i2: int| 0 <= i2 < n implies #[trigger] holds_index(layout, table@, s@, rk@, by_column, n as nat, i2) by {
            lemma_index_kept(layout, filled, table@, s@, rk@, by_column, n as nat, i2);
        }
        assert forall|k2: int| 0 <= k2 < 8 implies #[trigger] word(table@, 16 * n + 120 + k2) == row_sum(s@, n as nat, k2) by {
            assert(word(table@, 16 * n + 120 + k2) == word(tail@, k2));
        }
        lemma_prepared(layout, table@, s@, rk@, by_column, n as nat);
    }
}

/// The operand that `table` holds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, table@, s, n as nat),
    ensures
        r@ == s,
))]
fn operand(layout: Layout, table: &[u8], n: usize) -> Vec<u8> {
    let mut r: Vec<u8> = alloc::vec![0; 16 * n];
    let (mut k, mut i, mut at) = (0usize, 0usize, 0usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            table@.len() == 32 * n + 256,
            s.len() == 16 * n,
            r@.len() == 16 * n,
            all_small(s),
            holds_operand(layout, table@, s, n as nat),
            k <= 8,
            i < n,
            k == 8 ==> i == 0,
            at == k * n + i,
            forall|t: int| 0 <= t < at ==> #[trigger] word(r@, t) == word(s, t),
        decreases 8 - k, n - i,
    ))]
    while k < 8 {
        proof! {
            lemma_place(n as int, k as int, i as int);
            lemma_entry(layout, table@, s, n as nat, k as int, i as int);
        }
        let w = match layout {
            Layout::Mla => get(table, 16 * i + 8 + k),
            Layout::Dot => {
                let low = u64::from(table[128 * (i / 4) + 64 + 4 * k + i % 4]);
                if low < 128 { low } else { low + 0xff00 }
            }
        };
        put(r.as_mut_slice(), at, w);
        at += 1;
        i += 1;
        if i == n {
            i = 0;
            k += 1;
        }
    }
    proof! {
        assert forall|t: int| 0 <= t < 16 * n implies #[trigger] r@[t] == s[t] by {
            assert(word(r@, t / 2) == word(s, t / 2));
        }
        assert(r@ =~= s);
    }
    r
}

/// Permutes up to two states.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(states)@.len() == 0 || old(states)@.len() == 25 || old(states)@.len() == 50,
    ensures
        final(states)@.len() == old(states)@.len(),
        permuted(old(states)@, final(states)@),
))]
fn permute_states(states: &mut [u64]) {
    let mut u = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            states@.len() == old(states)@.len(),
            states@.len() == 0 || states@.len() == 25 || states@.len() == 50,
            25 * u <= states@.len(),
            forall|v: int| 0 <= v < u ==> #[trigger] group(states@, v) == keccak_p(group(old(states)@, v)),
            forall|t: int| 25 * u <= t < states@.len() ==> #[trigger] states@[t] == old(states)@[t],
        decreases 2 - u,
    ))]
    while 25 * u < states.len() {
        proof_decl! {
            let ghost before = states@;
        }
        let (_, rest) = states.split_at_mut(25 * u);
        let (one, _) = rest.split_at_mut(25);
        let mut a = array(one);
        proof! {
            assert(a@ =~= group(old(states)@, u as int));
        }
        keccak_f1600(&mut a);
        one.copy_from_slice(&a);
        proof! {
            assert(group(states@, u as int) =~= a@);
            assert(u == 1 ==> group(states@, 0) =~= group(before, 0));
        }
        u += 1;
    }
    proof! {
        reveal(permuted);
    }
}

/// The twin of `kernel::sa_tile`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        old(table)@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, old(table)@, s, n as nat),
        holds_terms(layout, old(table)@, rk@, false, n as nat),
        old(out)@.len() == 128,
        first % 8 == 0,
        first < n,
        old(states)@.len() == 0 || old(states)@.len() == 25 || old(states)@.len() == 50,
    ensures
        final(out)@.len() == 128,
        final(table)@.len() == old(table)@.len(),
        holds_operand(layout, final(table)@, s, n as nat),
        holds_terms(layout, final(table)@, rk@, false, n as nat),
        is_sa_tile(n as nat, aes_matrix(rk@), first as int, s, final(out)@),
        final(states)@.len() == old(states)@.len(),
        permuted(old(states)@, final(states)@),
))]
pub(crate) fn sa_tile(
    layout: Layout,
    out: &mut [u8],
    table: &mut [u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    proof_with! { Ghost(s) }
    let copy = operand(layout, table, n);
    let strip = aes_rows(rk, 0, n, first, 8);
    let mut at = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            at <= 64,
            out@.len() == 128,
            copy@ == s,
            s.len() == 16 * n,
            strip@.len() == n * 16,
            holds_aes(strip@, rk@, 0, n as int, first as int, 8),
            forall|t: int| 0 <= t < at ==> #[trigger] word(out@, t) == entry_tile(n as nat, rk@, s, t / 8, first + t % 8),
        decreases 64 - at,
    ))]
    while at < 64 {
        let (k, t) = (at / 8, at % 8);
        proof_decl! {
            let ghost f = |i: int| aes_matrix(rk@)(i, first + t);
            let ghost g = |i: int| word(s, k * n + i);
        }
        proof! {
            lemma_place(n as int, k as int, 0);
            assert forall|i: int| 0 <= i < n implies #[trigger] strided(strip@, 2 * t, 16, f, i) by {
                assert(stored(strip@, 2 * 8nat)(i, t as int) == aes_entry(rk@, 0 + i, first + t));
            }
        }
        proof_with! { Ghost(f), Ghost(g) }
        let v = dot_from(0, strip.as_slice(), 2 * t, 16, copy.as_slice(), k * n, n);
        proof! {
            assert(v == entry_tile(n as nat, rk@, s, k as int, first + t)) by {
                reveal(entry_tile);
                lemma_dot_comm(n as nat, f, g);
            }
        }
        put(out, at, v);
        at += 1;
    }
    permute_states(states);
    proof! {
        assert forall|k: int, t: int| 0 <= k < 8 && 0 <= t < 8 implies #[trigger] word(out@, 8 * k + t)
            == entry_tile(n as nat, rk@, s, k, first + t) by {
            assert((8 * k + t) / 8 == k && (8 * k + t) % 8 == t);
        }
        reveal(entry_tile);
        reveal(is_sa_tile);
    }
}

/// The twin of `kernel::as_tile`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, table@, s, n as nat),
        holds_terms(layout, table@, rk@, true, n as nat),
        old(out)@.len() == 16 * tile_rows(layout),
        first + tile_rows(layout) <= n,
        old(states)@.len() == 0 || old(states)@.len() == 25 || (old(states)@.len() == 50 && layout == Layout::Mla),
    ensures
        final(out)@.len() == old(out)@.len(),
        is_as(n as nat, aes_matrix(rk@), first as int, tile_rows(layout), s, final(out)@),
        final(states)@.len() == old(states)@.len(),
        permuted(old(states)@, final(states)@),
))]
pub(crate) fn as_tile(
    layout: Layout,
    out: &mut [u8],
    table: &[u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    proof_with! { Ghost(s) }
    let copy = operand(layout, table, n);
    let count = match layout {
        Layout::Mla => 8,
        Layout::Dot => 4,
    };
    let rows = aes_rows(rk, first, count, 0, n);
    mul_rows(out, copy.as_slice(), rows.as_slice(), n, 2 * n, count);
    permute_states(states);
    proof! {
        lemma_as(n as nat, rows@, rk@, first as int, count as nat, s, out@);
    }
}

/// The twin of `kernel::table_rows_as`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, table@, s, n as nat),
        old(out)@.len() == 64,
        2 * n <= stride <= 4096,
        rows@.len() == 4 * stride,
    ensures
        final(out)@.len() == 64,
        is_as(n as nat, stored(rows@, stride as nat), 0, 4, s, final(out)@),
))]
pub(crate) fn table_rows_as(
    layout: Layout,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    n: usize,
) {
    proof_with! { Ghost(s) }
    let copy = operand(layout, table, n);
    mul_rows(out, copy.as_slice(), rows, n, stride, 4);
}

/// The twin of `kernel::table_rows_sa`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout, table@, s, n as nat),
        old(out)@.len() == 16 * n,
        first % 4 == 0,
        count % 4 == 0,
        4 <= count <= 24,
        first + count <= n,
        2 * n <= stride <= 4096,
        rows@.len() == count * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        adds_rows(true, n as nat, stored(rows@, stride as nat), first as int, count as nat, s, old(out)@, final(out)@),
))]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn table_rows_sa(
    layout: Layout,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    first: usize,
    n: usize,
    count: usize,
) {
    proof_with! { Ghost(s) }
    let copy = operand(layout, table, n);
    add_rows(true, out, copy.as_slice(), first, rows, n, stride, count);
}

/// The twin of `kernel::squeeze_rows`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 16,
        168 * blocks <= stride <= 4096,
        states@.len() == 25 * squeeze_lanes(form),
        old(out)@.len() == squeeze_lanes(form) * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|r: int| 0 <= r < squeeze_lanes(form) ==> final(out)@.subrange(r * stride, r * stride + 168 * blocks)
            == squeezed(#[trigger] group(states@, r), 168, (168 * blocks) as nat),
))]
pub(crate) fn squeeze_rows(
    form: Squeeze,
    out: &mut [u8],
    stride: usize,
    states: &[u64],
    blocks: usize,
) {
    let count = match form {
        Squeeze::Two => 2,
        Squeeze::Three => 3,
        Squeeze::Four => 4,
    };
    let mut r = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= count <= 4,
            1 <= blocks <= 16,
            168 * blocks <= stride <= 4096,
            states@.len() == 25 * count,
            out.len() == count * stride,
            forall|r2: int| 0 <= r2 < r ==> out@.subrange(r2 * stride, r2 * stride + 168 * blocks)
                == squeezed(#[trigger] group(states@, r2), 168, (168 * blocks) as nat),
        decreases count - r,
    ))]
    while r < count {
        proof_decl! {
            let ghost before = out@;
        }
        proof! {
            lemma_row(r as int, count as int, stride as int);
        }
        let (_, one) = states.split_at(25 * r);
        let (one, _) = one.split_at(25);
        let mut a = array(one);
        proof! {
            assert(a@ =~= group(states@, r as int));
        }
        let (_, rest) = out.split_at_mut(r * stride);
        let (row, _) = rest.split_at_mut(168 * blocks);
        squeeze(&mut a, row, blocks, 168);
        proof! {
            assert forall|r2: int| 0 <= r2 < r + 1 implies out@.subrange(r2 * stride, r2 * stride + 168 * blocks)
                == squeezed(#[trigger] group(states@, r2), 168, (168 * blocks) as nat) by {
                if r2 < r {
                    lemma_rows_kept(before, out@, stride as int, 168 * blocks, r as int, r2);
                } else {
                    assert(out@.subrange(r2 * stride, r2 * stride + 168 * blocks) =~= row@);
                }
            }
        }
        r += 1;
    }
}
