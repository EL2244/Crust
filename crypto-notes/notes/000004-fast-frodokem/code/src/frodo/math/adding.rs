//! A product added to a matrix of noise, and a product of eight rows built from its halves.

use super::super::spec::kernels::*;
use super::bits::lemma_sum_ext;
use super::sums::*;
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {

/// `x` is `start`, held row by row, with the entries of `tiles` added to its first `done` words.
#[verifier::opaque]
pub(crate) open spec fn tiles_added(start: Seq<u8>, x: Seq<u8>, tiles: Seq<u8>, n: nat, done: int) -> bool {
    &&& forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n && k * n + j < done ==> #[trigger] word(x, k * n + j)
        == (word(start, k * n + j) + word(tiles, place(true, n, k, j))) % 0x1_0000
    &&& forall|i: int| done <= i < 8 * n ==> #[trigger] word(x, i) == word(start, i)
}

/// Nothing is added at first.
pub(crate) proof fn lemma_tiles_start(x: Seq<u8>, tiles: Seq<u8>, n: nat)
    ensures
        tiles_added(x, x, tiles, n, 0),
{
    reveal(tiles_added);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] (k * n + j) >= 0 by {
        lemma_index(k, j, 8, n);
    }
}

/// Eight more words are added.
pub(crate) proof fn lemma_tiles_step(start: Seq<u8>, before: Seq<u8>, after: Seq<u8>, tiles: Seq<u8>, n: nat, k: int, j: int)
    requires
        valid_n(n),
        0 <= k < 8,
        0 <= j < n,
        j % 8 == 0,
        before.len() == 16 * n,
        tiles_added(start, before, tiles, n, k * n + j),
        forall|i: int| k * n + j <= i < k * n + j + 8 ==> #[trigger] word(after, i)
            == (word(before, i) + word(tiles, 8 * (j + k) + (i - (k * n + j)))) % 0x1_0000,
        forall|i: int| 0 <= i < before.len() / 2 && !(k * n + j <= i < k * n + j + 8) ==> #[trigger] word(after, i) == word(before, i),
    ensures
        tiles_added(start, after, tiles, n, k * n + j + 8),
{
    reveal(tiles_added);
    let at = k * n + j;
    lemma_index(k, j + 7, 8, n);
    lemma_index(k, j, 8, n);
    assert forall|k2: int, j2: int| 0 <= k2 < 8 && 0 <= j2 < n && k2 * n + j2 < at + 8 implies #[trigger] word(after, k2 * n + j2)
        == (word(start, k2 * n + j2) + word(tiles, place(true, n, k2, j2))) % 0x1_0000 by {
        let i = k2 * n + j2;
        lemma_index(k2, j2, 8, n);
        if i >= at {
            lemma_fundamental_div_mod_converse(i, n as int, k2, j2);
            lemma_fundamental_div_mod_converse(i, n as int, k, j + (i - at));
            assert(place(true, n, k, j2) == 8 * (j + k) + (i - at));
            assert(word(before, i) == word(start, i));
        } else {
            assert(word(after, i) == word(before, i));
        }
    }
    assert forall|i: int| at + 8 <= i < 8 * n implies #[trigger] word(after, i) == word(start, i) by {
        assert(word(after, i) == word(before, i));
    }
}

/// Every word is added.
pub(crate) proof fn lemma_tiles_end(start: Seq<u8>, x: Seq<u8>, tiles: Seq<u8>, n: nat)
    requires
        tiles_added(start, x, tiles, n, (8 * n) as int),
    ensures
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(x, k * n + j)
            == (word(start, k * n + j) + word(tiles, place(true, n, k, j))) % 0x1_0000,
{
    reveal(tiles_added);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(x, k * n + j)
        == (word(start, k * n + j) + word(tiles, place(true, n, k, j))) % 0x1_0000 by {
        lemma_index(k, j, 8, n);
    }
}

/// A sum with a reduced term.
proof fn lemma_add_reduced(e: int, d: int)
    ensures
        (e + d % 0x1_0000) % 0x1_0000 == (e + d) % 0x1_0000,
{
    lemma_mod_word(d, 0x1_0000);
    lemma_add_cong(e, e, d % 0x1_0000, d, 0x1_0000);
}

/// `S A` added to `before`.
pub(crate) proof fn lemma_added_sa(
    tiled: bool,
    n: nat,
    a: spec_fn(int, int) -> int,
    s: Seq<u8>,
    product: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
)
    requires
        is_sa(tiled, n, a, s, product),
        forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(after, k * n + j)
            == (word(before, k * n + j) + word(product, place(tiled, n, k, j))) % 0x1_0000,
    ensures
        adds_sa(n, a, s, before, after),
{
    reveal(is_sa);
    reveal(adds_sa);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(after, k * n + j)
        == (word(before, k * n + j) + dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j))) % 0x1_0000 by {
        let d = dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j));
        assert(word(product, place(tiled, n, k, j)) == d % 0x1_0000);
        lemma_add_reduced(word(before, k * n + j), d);
    }
}

/// `A S` added to the samples of `raw`, which `e` and `same` both hold.
pub(crate) proof fn lemma_added_as(
    n: nat,
    a: spec_fn(int, int) -> int,
    st: Seq<u8>,
    product: Seq<u8>,
    table: Seq<u8>,
    raw: Seq<u8>,
    e: Seq<u8>,
    same: Seq<u8>,
    after: Seq<u8>,
)
    requires
        raw.len() == 16 * n,
        is_as(n, a, 0, n, st, product),
        samples(table, raw, e),
        samples(table, raw, same),
        forall|i: int| 0 <= i < 8 * n ==> #[trigger] word(after, i) == (word(e, i) + word(product, i)) % 0x1_0000,
    ensures
        adds_as(n, a, st, same, after),
{
    reveal(adds_as);
    assert forall|i: int, k: int| 0 <= i < n && 0 <= k < 8 implies #[trigger] word(after, 8 * i + k)
        == (word(same, 8 * i + k) + dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j))) % 0x1_0000 by {
        let y = |j: int| word(st, k * n + j);
        let (x, x0) = (|j: int| a(i, j), |j: int| a(0 + i, j));
        assert(word(product, 8 * i + k) == dot(n, x0, y) % 0x1_0000) by {
            reveal(is_as);
        }
        lemma_dot_ext(n, x, x0, y, y);
        assert(word(e, 8 * i + k) == word(same, 8 * i + k)) by {
            reveal(samples);
        }
        lemma_add_reduced(word(e, 8 * i + k), dot(n, x, y));
    }
}

/// Dot products of vectors that agree are equal.
pub(crate) proof fn lemma_dot_ext(n: nat, x: spec_fn(int) -> int, x2: spec_fn(int) -> int, y: spec_fn(int) -> int, y2: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] x(k) == x2(k),
        forall|k: int| 0 <= k < n ==> #[trigger] y(k) == y2(k),
    ensures
        dot(n, x, y) == dot(n, x2, y2),
{
    lemma_sum_ext(n, |k: int| x(k) * y(k), |k: int| x2(k) * y2(k));
}

/// Entry `[first + a, b]` of `X S^T`, from the product `part` of the `count` rows of `X` in `rows`.
pub(crate) proof fn lemma_dot8_rows(n: nat, x: Seq<u8>, s: Seq<u8>, rows: Seq<u8>, part: Seq<u8>, first: int, count: nat, a: int, b: int)
    requires
        valid_n(n),
        x.len() == 16 * n,
        0 <= first,
        first + count <= 8,
        rows == x.subrange(first * (2 * n), (first + count) * (2 * n)),
        is_as(n, stored(rows, 2 * n), 0, count, s, part),
        0 <= a < count,
        0 <= b < 8,
    ensures
        word(part, 8 * a + b) == dot(n, |j: int| word(x, (first + a) * n + j), |j: int| word(s, b * n + j)) % 0x1_0000,
{
    let m = stored(rows, 2 * n);
    let y = |j: int| word(s, b * n + j);
    let (f, g) = (|j: int| m(0 + a, j), |j: int| word(x, (first + a) * n + j));
    assert(word(part, 8 * a + b) == dot(n, f, y) % 0x1_0000) by {
        reveal(is_as);
    }
    let (lo, hi, at, row) = (first * (2 * n), (first + count) * (2 * n), a * (2 * n), (first + a) * n);
    assert(0 <= lo && 0 <= at && lo + at == 2 * row && lo + at + 2 * n <= hi <= 16 * n) by (nonlinear_arith)
        requires
            lo == first * (2 * n),
            hi == (first + count) * (2 * n),
            at == a * (2 * n),
            row == (first + a) * n,
            0 <= first,
            first + count <= 8,
            0 <= a < count,
    ;
    assert forall|j: int| 0 <= j < n implies #[trigger] f(j) == g(j) by {
        assert(f(j) == rows[at + 2 * j] + 256 * rows[at + 2 * j + 1]);
    }
    lemma_dot_ext(n, f, g, y, y);
}

/// `X S^T` from the product of its first `count` rows, all eight or four, and of the other four.
pub(crate) proof fn lemma_dot8(
    n: nat,
    x: Seq<u8>,
    s: Seq<u8>,
    out: Seq<u8>,
    front: Seq<u8>,
    upper: Seq<u8>,
    count: nat,
    back: Seq<u8>,
    lower: Seq<u8>,
)
    requires
        valid_n(n),
        x.len() == 16 * n,
        count == 8 ==> front == x && out == upper,
        count == 4 ==> front == x.subrange(0, 8 * n as int) && back == x.subrange(8 * n as int, 16 * n as int),
        count == 4 ==> upper.len() == 64 && lower.len() == 64 && out == upper + lower,
        count == 4 ==> is_as(n, stored(back, 2 * n), 0, 4, s, lower),
        count == 4 || count == 8,
        is_as(n, stored(front, 2 * n), 0, count, s, upper),
    ensures
        is_dot8(n, x, s, out),
{
    assert(0int * (2 * n) == 0 && (0int + 8) * (2 * n) == 16 * n && (0int + 4) * (2 * n) == 8 * n && 4int * (2 * n) == 8 * n
        && (4int + 4) * (2 * n) == 16 * n) by (nonlinear_arith);
    assert(x =~= x.subrange(0, 16 * n as int));
    assert forall|a: int, b: int| 0 <= a < 8 && 0 <= b < 8 implies #[trigger] word(out, 8 * a + b)
        == dot(n, |j: int| word(x, a * n + j), |j: int| word(s, b * n + j)) % 0x1_0000 by {
        let y = |j: int| word(s, b * n + j);
        let f = |j: int| word(x, a * n + j);
        if a < count {
            lemma_dot8_rows(n, x, s, front, upper, 0, count, a, b);
            lemma_dot_ext(n, f, |j: int| word(x, (0 + a) * n + j), y, y);
            assert(word(out, 8 * a + b) == word(upper, 8 * a + b));
        } else {
            lemma_dot8_rows(n, x, s, back, lower, 4, 4, a - 4, b);
            lemma_dot_ext(n, f, |j: int| word(x, (4 + (a - 4)) * n + j), y, y);
            assert(word(out, 8 * a + b) == word(lower, 8 * (a - 4) + b));
        }
    }
    reveal(is_dot8);
}

} // verus!
