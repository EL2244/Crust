//! Rows of the `A` of SHAKE128, in memory, and products built a few rows at a time.

use super::super::spec::kernels::*;
use super::sponge::*;
use crate::sha3::SHAKE_PAD;
use crate::sha3::spec::*;
use vstd::prelude::*;

verus! {

/// Where row `r + k` starts, and that later rows start later.
pub(crate) proof fn lemma_rows_apart(r: int, k: int, stride: int)
    requires
        0 <= r,
        0 <= k,
        0 <= stride,
    ensures
        (r + k) * stride == r * stride + k * stride,
        0 <= r * stride,
        0 <= k * stride,
        1 <= k ==> stride <= k * stride,
{
    assert((r + k) * stride == r * stride + k * stride && 0 <= r * stride && 0 <= k * stride
        && (1 <= k ==> stride <= k * stride)) by (nonlinear_arith)
        requires
            0 <= r,
            0 <= k,
            0 <= stride,
    ;
}

/// The state after the padded input of row `i` is added, before the first permutation.
pub(crate) open spec fn row_state(seed: Seq<u8>, i: int) -> Seq<u64> {
    xor_block(zero_lanes(), pad(row_input(seed, i), 168, SHAKE_PAD))
}

/// The bytes of the padded input of row `i`.
proof fn lemma_row_bytes(seed: Seq<u8>, i: int)
    requires
        seed.len() == 16,
    ensures
        ({
            let p = pad(row_input(seed, i), 168, SHAKE_PAD);
            &&& p.len() == 168
            &&& p[0] == (i % 256) as u8
            &&& p[1] == (i / 256) as u8
            &&& forall|t: int| 0 <= t < 16 ==> p[t + 2] == #[trigger] seed[t]
            &&& p[18] == 0x1fu8
            &&& p[167] == 0x80u8
            &&& forall|t: int| 18 < t < 167 ==> #[trigger] p[t] == 0u8
        }),
{
    let m = row_input(seed, i);
    assert(m.len() == 18);
    assert((0x1fu8 | 0u8) == 0x1fu8 && (0u8 | 0u8) == 0u8 && (0u8 | 0x80u8) == 0x80u8) by (bit_vector);
}

/// The lanes of [`row_state`].
pub(crate) proof fn lemma_row_state(seed: Seq<u8>, i: u64, s: Seq<u64>)
    requires
        seed.len() == 16,
        i < 0x1_0000,
        s.len() == 25,
        s[0] == (le64_at(seed, 0) << 16u64) | i,
        s[1] == le64_at(seed, 6),
        s[2] == (le64_at(seed, 8) >> 48u64) | (0x1fu64 << 16u64),
        s[20] == 0x8000_0000_0000_0000u64,
        forall|l: int| 3 <= l < 25 && l != 20 ==> #[trigger] s[l] == 0,
    ensures
        s == row_state(seed, i as int),
{
    let p = pad(row_input(seed, i as int), 168, SHAKE_PAD);
    lemma_row_bytes(seed, i as int);
    let want = row_state(seed, i as int);
    assert(forall|x: u64| #[trigger] (0u64 ^ x) == x) by (bit_vector);
    let z = 0u8;
    assert((z as u64) | ((z as u64) << 8u64) | ((z as u64) << 16u64) | ((z as u64) << 24u64) | ((z as u64) << 32u64)
        | ((z as u64) << 40u64) | ((z as u64) << 48u64) | ((z as u64) << 56u64) == 0u64) by (bit_vector)
        requires
            z == 0u8,
    ;
    assert forall|l: int| 3 <= l < 25 && l != 20 implies #[trigger] want[l] == 0 by {
        if l < 20 {
            let a = 8 * l;
            assert(p[a] == z && p[a + 1] == z && p[a + 2] == z && p[a + 3] == z);
            assert(p[a + 4] == z && p[a + 5] == z && p[a + 6] == z && p[a + 7] == z);
        }
    }
    let top = 0x80u8;
    assert((z as u64) | ((z as u64) << 8u64) | ((z as u64) << 16u64) | ((z as u64) << 24u64) | ((z as u64) << 32u64)
        | ((z as u64) << 40u64) | ((z as u64) << 48u64) | ((top as u64) << 56u64) == 0x8000_0000_0000_0000u64) by (bit_vector)
        requires
            z == 0u8,
            top == 0x80u8,
    ;
    assert(p[160] == z && p[161] == z && p[162] == z && p[163] == z && p[164] == z && p[165] == z && p[166] == z);
    assert(want[20] == s[20]);
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (seed[0], seed[1], seed[2], seed[3], seed[4], seed[5], seed[6], seed[7]);
    let (lo, hi) = (p[0], p[1]);
    assert(lo == i % 256 && hi == i / 256);
    assert(p[2] == b0 && p[3] == b1 && p[4] == b2 && p[5] == b3 && p[6] == b4 && p[7] == b5);
    assert((((b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)) << 16u64) | i
        == (lo as u64) | ((hi as u64) << 8u64) | ((b0 as u64) << 16u64) | ((b1 as u64) << 24u64) | ((b2 as u64) << 32u64)
        | ((b3 as u64) << 40u64) | ((b4 as u64) << 48u64) | ((b5 as u64) << 56u64)) by (bit_vector)
        requires
            i < 0x1_0000,
            lo as u64 == i % 256,
            hi as u64 == i / 256,
    ;
    assert(want[0] == s[0]);
    assert(p[8] == seed[6] && p[9] == seed[7] && p[10] == seed[8] && p[11] == seed[9]);
    assert(p[12] == seed[10] && p[13] == seed[11] && p[14] == seed[12] && p[15] == seed[13]);
    assert(want[1] == s[1]);
    let (c0, c1, c2, c3, c4, c5, c6, c7) = (seed[8], seed[9], seed[10], seed[11], seed[12], seed[13], seed[14], seed[15]);
    let ds = 0x1fu8;
    assert(p[16] == c6 && p[17] == c7 && p[19] == z && p[20] == z && p[21] == z && p[22] == z && p[23] == z);
    assert((((c0 as u64) | ((c1 as u64) << 8u64) | ((c2 as u64) << 16u64) | ((c3 as u64) << 24u64) | ((c4 as u64) << 32u64)
        | ((c5 as u64) << 40u64) | ((c6 as u64) << 48u64) | ((c7 as u64) << 56u64)) >> 48u64) | (0x1fu64 << 16u64)
        == (c6 as u64) | ((c7 as u64) << 8u64) | ((ds as u64) << 16u64) | ((z as u64) << 24u64) | ((z as u64) << 32u64)
        | ((z as u64) << 40u64) | ((z as u64) << 48u64) | ((z as u64) << 56u64)) by (bit_vector)
        requires
            z == 0u8,
            ds == 0x1fu8,
    ;
    assert(want[2] == s[2]);
    assert(s =~= want);
}

/// What is squeezed from [`row_state`] is the row.
pub(crate) proof fn lemma_row_output(seed: Seq<u8>, i: int, len: nat)
    requires
        seed.len() == 16,
    ensures
        squeezed(row_state(seed, i), 168, len) == shake128(row_input(seed, i), len),
{
    let m = row_input(seed, i);
    lemma_pad_len(m, 168);
    lemma_absorb_one_block(zero_lanes(), pad(m, 168, SHAKE_PAD), 168);
    lemma_squeezed(row_state(seed, i), 168, len);
}

/// The `len` bytes of `m` from `at` on are `want`.
#[verifier::opaque]
pub(crate) open spec fn holds_at(m: Seq<u8>, at: int, len: nat, want: Seq<u8>) -> bool {
    0 <= at && at + len <= m.len() && m.subrange(at, at + len) == want
}

/// [`holds_at`] from a part of `m`.
pub(crate) proof fn lemma_holds_in_part(m: Seq<u8>, from: int, part: Seq<u8>, at: int, len: nat)
    requires
        0 <= from,
        0 <= at,
        at + len <= part.len(),
        from + part.len() <= m.len(),
        forall|t: int| 0 <= t < part.len() ==> m[from + t] == #[trigger] part[t],
    ensures
        holds_at(m, from + at, len, part.subrange(at, at + len)),
{
    reveal(holds_at);
    let (x, y) = (m.subrange(from + at, from + at + len), part.subrange(at, at + len));
    assert forall|t: int| 0 <= t < len implies #[trigger] x[t] == y[t] by {
        assert(m[from + (at + t)] == part[at + t]);
    }
    assert(x =~= y);
}

/// [`holds_at`] after a write to `lo .. hi` that lies elsewhere.
pub(crate) proof fn lemma_holds_kept(before: Seq<u8>, after: Seq<u8>, lo: int, hi: int, at: int, len: nat, want: Seq<u8>)
    requires
        holds_at(before, at, len, want),
        after.len() == before.len(),
        at + len <= lo || hi <= at,
        forall|t: int| 0 <= t < before.len() && !(lo <= t < hi) ==> #[trigger] after[t] == before[t],
    ensures
        holds_at(after, at, len, want),
{
    reveal(holds_at);
    assert(after.subrange(at, at + len) =~= before.subrange(at, at + len));
}

/// The `count` rows of `a` are the rows of `b` from `first` on.
#[verifier::opaque]
pub(crate) open spec fn agrees(n: nat, a: spec_fn(int, int) -> int, b: spec_fn(int, int) -> int, first: int, count: nat) -> bool {
    forall|r: int, j: int| 0 <= r < count && 0 <= j < n ==> #[trigger] a(r, j) == b(first + r, j)
}

/// An entry of a stored row of `A`.
pub(crate) proof fn lemma_stored_entry(rows: Seq<u8>, at: int, seed: Seq<u8>, i: int, len: nat, n: nat, j: int)
    requires
        holds_at(rows, at, len, shake128(row_input(seed, i), len)),
        2 * n <= len,
        0 <= j < n,
    ensures
        rows[at + 2 * j] + 256 * rows[at + 2 * j + 1] == shake_matrix(seed, n)(i, j),
        0 <= at && at + len <= rows.len(),
{
    reveal(holds_at);
    reveal(shake_entry);
    let m = row_input(seed, i);
    lemma_prefix(m, 168, 2 * n, len);
    let (long, short) = (shake128(m, len), shake128(m, 2 * n));
    assert(long.take(2 * n as int) == short);
    assert(short[2 * j] == long[2 * j] && short[2 * j + 1] == long[2 * j + 1]);
    assert(rows.subrange(at, at + len)[2 * j] == rows[at + 2 * j]);
    assert(rows.subrange(at, at + len)[2 * j + 1] == rows[at + 2 * j + 1]);
}

/// Dot products of vectors that agree are equal.
proof fn lemma_dot_ext(n: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int, x2: spec_fn(int) -> int, y2: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] x(k) == x2(k),
        forall|k: int| 0 <= k < n ==> #[trigger] y(k) == y2(k),
    ensures
        dot(n, x, y) == dot(n, x2, y2),
    decreases n,
{
    if n > 0 {
        lemma_dot_ext((n - 1) as nat, x, y, x2, y2);
        assert(x(n - 1) == x2(n - 1) && y(n - 1) == y2(n - 1));
    }
}

/// A dot product in two parts.
proof fn lemma_dot_split(m: nat, c: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int, x2: spec_fn(int) -> int, y2: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < c ==> #[trigger] x2(k) == x(m + k),
        forall|k: int| 0 <= k < c ==> #[trigger] y2(k) == y(m + k),
    ensures
        dot(m + c, x, y) == dot(m, x, y) + dot(c, x2, y2),
    decreases c,
{
    if c > 0 {
        let d = (c - 1) as nat;
        lemma_dot_split(m, d, x, y, x2, y2);
        assert(x2(d as int) == x((m + d) as int) && y2(d as int) == y((m + d) as int));
        assert(dot(m + c, x, y) == dot(m + d, x, y) + x((m + d) as int) * y((m + d) as int));
        assert(dot(c, x2, y2) == dot(d, x2, y2) + x2(d as int) * y2(d as int));
    }
}

/// No rows of `A S` yet.
pub(crate) proof fn lemma_as_start(n: nat, a: spec_fn(int, int) -> int, st: Seq<u8>, out: Seq<u8>)
    ensures
        is_as(n, a, 0, 0, st, out),
{
    reveal(is_as);
}

/// `count` more rows of `A S`.
pub(crate) proof fn lemma_as_step(
    n: nat,
    a: spec_fn(int, int) -> int,
    rows: spec_fn(int, int) -> int,
    first: nat,
    count: nat,
    st: Seq<u8>,
    before: Seq<u8>,
    part: Seq<u8>,
    after: Seq<u8>,
)
    requires
        is_as(n, a, 0, first, st, before),
        is_as(n, rows, 0, count, st, part),
        agrees(n, rows, a, first as int, count),
        forall|t: int| 0 <= t < 16 * first ==> #[trigger] after[t] == before[t],
        forall|t: int| 0 <= t < 16 * count ==> after[16 * first + t] == #[trigger] part[t],
    ensures
        is_as(n, a, 0, first + count, st, after),
{
    reveal(is_as);
    reveal(agrees);
    assert forall|r: int, k: int| 0 <= r < first + count && 0 <= k < 8 implies #[trigger] word(after, 8 * r + k)
        == dot(n, |j: int| a(0 + r, j), |j: int| word(st, k * n + j)) % 0x1_0000 by {
        if r < first {
            assert(word(after, 8 * r + k) == word(before, 8 * r + k));
        } else {
            let q = r - first;
            let e = 8 * q + k;
            assert(after[16 * first + 2 * e] == part[2 * e] && after[16 * first + (2 * e + 1)] == part[2 * e + 1]);
            assert(word(after, 8 * r + k) == word(part, 8 * q + k));
            let (x, x2, y) = (|j: int| rows(0 + q, j), |j: int| a(0 + r, j), |j: int| word(st, k * n + j));
            assert forall|j: int| 0 <= j < n implies #[trigger] x(j) == x2(j) by {
                assert(rows(q, j) == a(first + q, j));
            }
            lemma_dot_ext(n, x, y, x2, y);
        }
    }
}

/// `out` is the part of `S A` that the first `first` rows of `A` give.
#[verifier::opaque]
pub(crate) open spec fn sa_upto(tiled: bool, n: nat, a: spec_fn(int, int) -> int, first: nat, s: Seq<u8>, out: Seq<u8>) -> bool {
    forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(out, place(tiled, n, k, j))
        == dot(first, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000
}

/// Zeros are the part that no rows give.
pub(crate) proof fn lemma_sa_start(tiled: bool, n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, out: Seq<u8>)
    requires
        n % 8 == 0,
        out.len() == 16 * n,
        forall|t: int| 0 <= t < out.len() ==> #[trigger] out[t] == 0u8,
    ensures
        sa_upto(tiled, n, a, 0, s, out),
{
    reveal(sa_upto);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(out, place(tiled, n, k, j))
        == dot(0, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000 by {
        assert(j == 8 * (j / 8) + j % 8 && n == 8 * (n / 8) && j / 8 < n / 8);
        super::sums::lemma_index(k, j, 8, n);
        let e = place(tiled, n, k, j);
        assert(0 <= e < 8 * n);
        assert(out[2 * e] == 0 && out[2 * e + 1] == 0);
    }
}

/// `count` more rows of `A`.
pub(crate) proof fn lemma_sa_step(
    tiled: bool,
    n: nat,
    a: spec_fn(int, int) -> int,
    rows: spec_fn(int, int) -> int,
    first: nat,
    count: nat,
    s: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
)
    requires
        sa_upto(tiled, n, a, first, s, before),
        adds_rows(tiled, n, rows, first as int, count, s, before, after),
        agrees(n, rows, a, first as int, count),
    ensures
        sa_upto(tiled, n, a, first + count, s, after),
{
    hide(word);
    hide(place);
    reveal(sa_upto);
    reveal(adds_rows);
    reveal(agrees);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(after, place(tiled, n, k, j))
        == dot(first + count, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000 by {
        let (x, y) = (|i: int| word(s, k * n + i), |i: int| a(i, j));
        let f = first as int;
        let (x2, y2) = (|r: int| word(s, k * n + f + r), |r: int| rows(r, j));
        assert forall|r: int| 0 <= r < count implies #[trigger] y2(r) == y(first + r) by {
            assert(rows(r, j) == a(first + r, j));
        }
        lemma_dot_split(first, count, x, y, x2, y2);
        let (u, v) = (dot(first, x, y), dot(count, x2, y2));
        assert(word(before, place(tiled, n, k, j)) == u % 0x1_0000);
        assert(word(after, place(tiled, n, k, j)) == (u % 0x1_0000 + v) % 0x1_0000);
        vstd::arithmetic::div_mod::lemma_add_mod_noop_right(v, u, 0x1_0000);
    }
}

/// All `n` rows give `S A`.
pub(crate) proof fn lemma_sa_end(tiled: bool, n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, out: Seq<u8>)
    requires
        sa_upto(tiled, n, a, n, s, out),
    ensures
        is_sa(tiled, n, a, s, out),
{
    reveal(sa_upto);
    reveal(is_sa);
}

} // verus!
