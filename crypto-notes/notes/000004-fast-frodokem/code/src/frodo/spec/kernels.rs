//! The definitions that the contracts of the assembly routines and of their callers are written in.
//! They are not from the draft. `lean/Spec/Frodo.lean` repeats those that the routines'
//! contracts read, and `lean/Proof/Verus/` proves that the two agree. `super::super::math` proves
//! how they relate to the draft's.
//!
//! A matrix in memory is an array of bytes, two to an entry in little-endian order, and the
//! routines compute modulo `2^16`.

use super::generate::aes_input;
use super::sum;
use crate::aes::spec::add_round_key;
use crate::aes::spec::cipher;
use crate::aes::spec::mix_columns;
use crate::aes::spec::rounds;
use crate::aes::spec::shift_rows;
use crate::aes::spec::sub_bytes;
use crate::kernels::frodo::Layout;
use crate::sha3::group;
use crate::sha3::spec::iter_p;
use crate::sha3::spec::keccak_p;
use crate::sha3::spec::le64_at;
use crate::sha3::spec::shake128;
use crate::sha3::spec::state_byte;
use vstd::prelude::*;

verus! {

/// Entry `i` of an array of 16-bit words.
pub(crate) open spec fn word(m: Seq<u8>, i: int) -> int {
    m[2 * i] + 256 * m[2 * i + 1]
}

/// `C[i,j]` of section 6.7.1, before its reduction modulo `q`, for the schedule `rk` of `seedA`.
#[verifier::opaque]
pub(crate) open spec fn aes_entry(rk: Seq<u8>, i: int, j: int) -> int {
    word(cipher(aes_input(i, j - j % 8), 10, rk), j % 8)
}

/// `i || seedA` of section 6.7.2.
pub(crate) open spec fn row_input(seed_a: Seq<u8>, i: int) -> Seq<u8> {
    seq![(i % 256) as u8, (i / 256) as u8] + seed_a
}

/// `C[i,j]` of section 6.7.2, before its reduction modulo `q`.
#[verifier::opaque]
pub(crate) open spec fn shake_entry(seed_a: Seq<u8>, n: nat, i: int, j: int) -> int {
    word(shake128(row_input(seed_a, i), 2 * n), j)
}

/// The matrix of [`aes_entry`].
pub(crate) open spec fn aes_matrix(rk: Seq<u8>) -> spec_fn(int, int) -> int {
    |i: int, j: int| aes_entry(rk, i, j)
}

/// The matrix of [`shake_entry`].
pub(crate) open spec fn shake_matrix(seed_a: Seq<u8>, n: nat) -> spec_fn(int, int) -> int {
    |i: int, j: int| shake_entry(seed_a, n, i, j)
}

/// `x(0) y(0) + ... + x(n - 1) y(n - 1)`.
pub(crate) open spec fn dot(n: nat, x: spec_fn(int) -> int, y: spec_fn(int) -> int) -> int {
    sum(n, |k: int| x(k) * y(k))
}

/// `after = before + A S` for the `n` by `n` matrix `a` and `S^T` in `st`: `n` rows of 8.
#[verifier::opaque]
pub(crate) open spec fn adds_as(n: nat, a: spec_fn(int, int) -> int, st: Seq<u8>, before: Seq<u8>, after: Seq<u8>) -> bool {
    forall|i: int, k: int| 0 <= i < n && 0 <= k < 8 ==> #[trigger] word(after, 8 * i + k)
        == (word(before, 8 * i + k) + dot(n, |j: int| a(i, j), |j: int| word(st, k * n + j))) % 0x1_0000
}

/// `after = before + S A` for `S` in `s` and the `n` by `n` matrix `a`: 8 rows of `n`.
#[verifier::opaque]
pub(crate) open spec fn adds_sa(n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, before: Seq<u8>, after: Seq<u8>) -> bool {
    forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(after, k * n + j)
        == (word(before, k * n + j) + dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j))) % 0x1_0000
}

/// `out = X Y^T` for `X` and `Y` of 8 rows of `n`.
#[verifier::opaque]
pub(crate) open spec fn is_dot8(n: nat, x: Seq<u8>, y: Seq<u8>, out: Seq<u8>) -> bool {
    forall|a: int, b: int| 0 <= a < 8 && 0 <= b < 8 ==> #[trigger] word(out, 8 * a + b)
        == dot(n, |j: int| word(x, a * n + j), |j: int| word(y, b * n + j)) % 0x1_0000
}

/// The sample of the word `r` under the 12 words of `table`, as a signed integer.
#[verifier::opaque]
pub(crate) open spec fn sample_word(table: Seq<u8>, r: int) -> int {
    let e = sum(12, |i: int| if r / 2 > word(table, i) { 1int } else { 0int });
    if r % 2 == 0 { e } else { -e }
}

/// Each word of `after` is the sample of that word of `before`.
#[verifier::opaque]
pub(crate) open spec fn samples(table: Seq<u8>, before: Seq<u8>, after: Seq<u8>) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int| 0 <= i < before.len() / 2 ==> #[trigger] word(after, i) == sample_word(table, word(before, i)) % 0x1_0000
}

/// The word `w`, read as a signed integer, is at most 12 from zero.
pub(crate) open spec fn small(w: int) -> bool {
    w <= 12 || 0x1_0000 - 12 <= w
}

/// Every word of `m` is [`small`].
#[verifier::opaque]
pub(crate) open spec fn all_small(m: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < m.len() / 2 ==> small(#[trigger] word(m, i))
}

/// `len` bytes of output from the state `s`, with a permutation before each block of `rate` bytes.
#[verifier::opaque]
pub(crate) open spec fn squeezed(s: Seq<u64>, rate: nat, len: nat) -> Seq<u8> {
    Seq::new(len, |t: int| state_byte(iter_p(s, (t / rate as int + 1) as nat), t % rate as int))
}

/// The dimensions that the routines are proved at.
pub(crate) open spec fn valid_n(n: nat) -> bool {
    n == 640 || n == 976 || n == 1344
}

/// The matrix whose row `r` is the words from byte `r * stride` of `rows`.
pub(crate) open spec fn stored(rows: Seq<u8>, stride: nat) -> spec_fn(int, int) -> int {
    |r: int, j: int| rows[r * stride + 2 * j] + 256 * rows[r * stride + 2 * j + 1]
}

/// `out` is rows `first .. first + count` of `A S`, for `S^T` in `st`: `count` rows of 8.
#[verifier::opaque]
pub(crate) open spec fn is_as(n: nat, a: spec_fn(int, int) -> int, first: int, count: nat, st: Seq<u8>, out: Seq<u8>) -> bool {
    forall|r: int, k: int| 0 <= r < count && 0 <= k < 8 ==> #[trigger] word(out, 8 * r + k)
        == dot(n, |j: int| a(first + r, j), |j: int| word(st, k * n + j)) % 0x1_0000
}

/// Where entry `[k,j]` of a matrix of 8 rows of `n` is held: row by row, or in tiles of 8 columns.
pub(crate) open spec fn place(tiled: bool, n: nat, k: int, j: int) -> int {
    if tiled { 64 * (j / 8) + 8 * k + j % 8 } else { k * n + j }
}

/// `out` is `S A`, for `S` in `s`.
#[verifier::opaque]
pub(crate) open spec fn is_sa(tiled: bool, n: nat, a: spec_fn(int, int) -> int, s: Seq<u8>, out: Seq<u8>) -> bool {
    forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(out, place(tiled, n, k, j))
        == dot(n, |i: int| word(s, k * n + i), |i: int| a(i, j)) % 0x1_0000
}

/// `out` is columns `first .. first + 8` of `S A`: 8 rows of 8.
#[verifier::opaque]
pub(crate) open spec fn is_sa_tile(n: nat, a: spec_fn(int, int) -> int, first: int, s: Seq<u8>, out: Seq<u8>) -> bool {
    forall|k: int, t: int| 0 <= k < 8 && 0 <= t < 8 ==> #[trigger] word(out, 8 * k + t)
        == dot(n, |i: int| word(s, k * n + i), |i: int| a(i, first + t)) % 0x1_0000
}

/// `after` is `before` plus the product of columns `first .. first + count` of `S` with the `count`
/// rows of `a`.
#[verifier::opaque]
pub(crate) open spec fn adds_rows(
    tiled: bool,
    n: nat,
    a: spec_fn(int, int) -> int,
    first: int,
    count: nat,
    s: Seq<u8>,
    before: Seq<u8>,
    after: Seq<u8>,
) -> bool {
    forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n ==> #[trigger] word(after, place(tiled, n, k, j))
        == (word(before, place(tiled, n, k, j)) + dot(count, |r: int| word(s, k * n + first + r), |r: int| a(r, j))) % 0x1_0000
}

/// The Keccak state in the first 200 bytes of `b`.
pub(crate) open spec fn lanes(b: Seq<u8>) -> Seq<u64> {
    Seq::new(25, |l: int| le64_at(b, 8 * l))
}

/// Each state of `after` is the permutation of that state of `before`.
#[verifier::opaque]
pub(crate) open spec fn permuted(before: Seq<u64>, after: Seq<u64>) -> bool {
    &&& after.len() == before.len()
    &&& forall|u: int| 0 <= u < before.len() / 25 ==> #[trigger] group(after, u) == keccak_p(group(before, u))
}

/// `table` holds the matrix `s` of 8 rows of `n` as the aarch64 products read it. The layout for
/// 8-bit products holds the low byte of each entry, and 128 times the sum of each row.
#[verifier::opaque]
pub(crate) open spec fn holds_operand(layout: Layout, table: Seq<u8>, s: Seq<u8>, n: nat) -> bool {
    match layout {
        Layout::Mla => forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n ==> word(table, 16 * i + 8 + k) == #[trigger] word(s, k * n + i),
        Layout::Dot => {
            &&& forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n ==> table[128 * (i / 4) + 64 + 4 * k + i % 4] == #[trigger] word(s, k * n + i) % 256
            &&& forall|k: int| 0 <= k < 8 ==> #[trigger] word(table, 16 * n + 120 + k) == (128 * sum(n, |i: int| word(s, k * n + i))) % 0x1_0000
        },
    }
}

/// The state of AES after two rounds on `block`, before the second round's key is added.
pub(crate) open spec fn two_rounds(rk: Seq<u8>, block: Seq<u8>) -> Seq<u8> {
    mix_columns(shift_rows(sub_bytes(rounds(block, rk, 1))))
}

/// What index `i`, as a column or as a row, adds to [`two_rounds`].
#[verifier::opaque]
pub(crate) open spec fn index_term(rk: Seq<u8>, by_column: bool, i: int) -> Seq<u8> {
    let block = if by_column { aes_input(0, i) } else { aes_input(i, 0) };
    add_round_key(two_rounds(rk, block), two_rounds(rk, aes_input(0, 0)))
}

/// `table` holds [`index_term`] of every index below `n`.
#[verifier::opaque]
pub(crate) open spec fn holds_terms(layout: Layout, table: Seq<u8>, rk: Seq<u8>, by_column: bool, n: nat) -> bool {
    forall|i: int| 0 <= i < n ==> {
        let at = match layout {
            Layout::Mla => 32 * i,
            Layout::Dot => 128 * (i / 4) + 16 * (i % 4),
        };
        table.subrange(at, at + 16) == #[trigger] index_term(rk, by_column, i)
    }
}

} // verus!
