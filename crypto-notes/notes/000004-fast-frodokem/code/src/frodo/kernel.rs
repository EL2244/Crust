//! The calls of `super` into the assembly routines, each under a contract that Verus trusts.
//!
//! Each `external_body` function with a contract is one call of one routine. `lean/Gen/Verus.lean`
//! prints the contract in Lean, from Verus's log of this crate, and the routine's
//! `_SUBROUTINE_CONTRACT` theorem says that its machine code meets it, given the arguments that
//! `lean/Spec/Contracts.lean` lists for the wrapper.
//! The constants of Keccak, which a theorem also assumes, are tables that the wrappers pass and
//! tests check. The AES contracts read an S-box that `crate::aes::spec` defines by choosing an
//! inverse, and `crate::aes::portable` proves that a byte has only one.
//!
//! Where a function takes a variant, each variant is a routine with its own theorems. [`sample`]
//! has a routine on both architectures, [`aes_as`] to [`rows_sa`] on x86-64 and the rest on
//! aarch64. All compile on both, and all but [`sample`] take a [`Runs`] value, which exists only
//! where the processor runs the routine.

#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
use crate::kernels::frodo as k;
pub(crate) use crate::kernels::frodo::AesForm;
pub(crate) use crate::kernels::frodo::Form;
pub(crate) use crate::kernels::frodo::Layout;
pub(crate) use crate::kernels::frodo::RowsForm;
pub(crate) use crate::kernels::frodo::Runs;
pub(crate) use crate::kernels::frodo::ShakeRows;
pub(crate) use crate::kernels::frodo::Sponge2;
pub(crate) use crate::kernels::frodo::Squeeze;
#[cfg(verus_keep_ghost)]
use crate::sha3::group;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// The most blocks that the interleaved Keccak of [`aes_as`] and [`aes_sa`] squeezes.
pub(crate) open spec fn riding_blocks(n: nat) -> nat {
    if n == 640 { 46 } else if n == 976 { 116 } else { 159 }
}

/// The rows that one call of [`shake_rows`] writes.
pub(crate) open spec fn shake_lanes(form: ShakeRows) -> nat {
    if form == ShakeRows::Zmm { 8 } else { 4 }
}

/// The rows that one call of [`rows_sa`] takes.
pub(crate) open spec fn rows_per_call(form: RowsForm) -> nat {
    if form == RowsForm::Avx2 { 4 } else { 8 }
}

/// The rows that one call of [`as_tile`] computes.
pub(crate) open spec fn tile_rows(layout: Layout) -> nat {
    if layout == Layout::Mla { 8 } else { 4 }
}

/// The states that one call of [`squeeze_rows`] takes.
pub(crate) open spec fn squeeze_lanes(form: Squeeze) -> nat {
    if form == Squeeze::Two { 2 } else if form == Squeeze::Three { 3 } else { 4 }
}

} // verus!

/// The variants for this processor.
// Trusted by the Verus proofs: nothing is claimed of the value.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[must_use]
#[inline]
pub(crate) fn detect() -> Form {
    Form::detect()
}

/// On x86-64, holds MXCSR at the value under which Intel says that vector multiplication takes the
/// same time on any operands. Every product on secrets is to run while a value lives, which a test
/// checks and no contract states. It does nothing on aarch64.
// Trusted by the Verus proofs: nothing is claimed of it.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[must_use = "bind the guard to a named local so that it lives to the end of the work"]
pub(crate) struct SteadyMultiply(#[allow(dead_code)] k::SteadyMultiply);

impl SteadyMultiply {
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[inline]
    pub(crate) fn begin() -> Self {
        Self(k::SteadyMultiply::begin())
    }
}

/// Replaces each word of `x` by its sample.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        0 < old(x)@.len() <= 0x1_0000,
        old(x)@.len() % 128 == 0,
        forall|i: int| 0 <= i < 12 ==> #[trigger] word(table@, i) <= 32767,
    ensures
        final(x)@.len() == old(x)@.len(),
        samples(table@, old(x)@, final(x)@),
))]
#[inline]
pub(crate) fn sample(x: &mut [u8], table: &[u8; 24]) {
    k::sample(x, table);
}

/// `out := A S` for the `A` of the key schedule `rk` and `S^T` in `st`. Beside it, `stream :=` the
/// output of the Keccak state that `scratch` begins with.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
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
#[inline]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn aes_as(
    form: Runs<AesForm>,
    out: &mut [u8],
    st: &[u8],
    rk: &[u8; 176],
    stream: &mut [u8],
    scratch: &mut [u8],
    n: usize,
    blocks: usize,
    rate: usize,
) {
    k::aes_as(form.get(), out, st, rk, stream, scratch, n, blocks, rate);
}

/// `out := S A` for `S` in `s` and the `A` of the key schedule `rk`. Beside it, `stream :=` the
/// output of the Keccak state that `scratch` begins with.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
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
#[inline]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn aes_sa(
    form: Runs<AesForm>,
    out: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    stream: &mut [u8],
    scratch: &mut [u8],
    n: usize,
    blocks: usize,
    rate: usize,
) {
    k::aes_sa(form.get(), out, s, rk, stream, scratch, n, blocks, rate);
}

/// Steps two sponges `blocks` times: the first state absorbs `input` and the second fills `out`.
/// A side whose rate is zero has no data. If `rate_in` is zero, the first state is unspecified.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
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
#[inline]
pub(crate) fn sponge2(
    _runs: Runs<Sponge2>,
    states: &mut [u64; 50],
    input: &[u8],
    out: &mut [u8],
    blocks: usize,
    rate_in: usize,
    rate_out: usize,
) {
    k::sponge2(states, input, out, blocks, rate_in, rate_out);
}

/// Writes `blocks` blocks of each of four or eight rows of the `A` of `seed`, from `first` on.
/// The seed must be public: this function does not clear the frame of its routine.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 16,
        168 * blocks + 8 <= stride <= 4096,
        old(out)@.len() == shake_lanes(form@) * stride,
        first + shake_lanes(form@) <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|r: int| 0 <= r < shake_lanes(form@) ==> final(out)@.subrange(r * stride, r * stride + 168 * blocks)
            == shake128(#[trigger] row_input(seed@, first + r), (168 * blocks) as nat),
))]
#[inline(always)]
pub(crate) fn shake_rows(
    form: Runs<ShakeRows>,
    out: &mut [u8],
    seed: &[u8; 16],
    first: usize,
    blocks: usize,
    stride: usize,
) {
    k::shake_rows(form.get(), out, seed, first, blocks, stride);
}

/// `out :=` the product of `count` stored rows with `S`, for `S^T` in `st`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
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
#[inline(always)]
pub(crate) fn rows_as(
    form: Runs<RowsForm>,
    out: &mut [u8],
    st: &[u8],
    rows: &[u8],
    n: usize,
    stride: usize,
    count: usize,
) {
    k::rows_as(form.get(), out, st, rows, n, stride, count);
}

/// `out +=` the product of four or eight columns of `S`, from `first` on, with the stored rows.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        first + rows_per_call(form@) <= n,
        2 * n <= stride <= 4096,
        rows@.len() == rows_per_call(form@) * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        adds_rows(false, n as nat, stored(rows@, stride as nat), first as int, rows_per_call(form@), s@, old(out)@, final(out)@),
))]
#[inline(always)]
pub(crate) fn rows_sa(
    form: Runs<RowsForm>,
    out: &mut [u8],
    s: &[u8],
    first: usize,
    rows: &[u8],
    n: usize,
    stride: usize,
) {
    k::rows_sa(form.get(), out, s, first, rows, n, stride);
}

/// Lays out `s` and the terms of the row or column indices for the products below.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(table)@.len() == 32 * n + 256,
        s@.len() == 16 * n,
        all_small(s@),
    ensures
        final(table)@.len() == old(table)@.len(),
        holds_operand(layout@, final(table)@, s@, n as nat),
        holds_terms(layout@, final(table)@, rk@, by_column, n as nat),
))]
#[inline]
pub(crate) fn prepare(
    layout: Runs<Layout>,
    table: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    n: usize,
    by_column: bool,
) {
    k::prepare(layout.get(), table, s, rk, n, by_column);
}

/// `out :=` columns `first .. first + 8` of `S A`. Beside it, permutes up to two Keccak states.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        old(table)@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, old(table)@, s, n as nat),
        holds_terms(layout@, old(table)@, rk@, false, n as nat),
        old(out)@.len() == 128,
        first % 8 == 0,
        first < n,
        old(states)@.len() == 0 || old(states)@.len() == 25 || old(states)@.len() == 50,
    ensures
        final(out)@.len() == 128,
        final(table)@.len() == old(table)@.len(),
        holds_operand(layout@, final(table)@, s, n as nat),
        holds_terms(layout@, final(table)@, rk@, false, n as nat),
        is_sa_tile(n as nat, aes_matrix(rk@), first as int, s, final(out)@),
        final(states)@.len() == old(states)@.len(),
        permuted(old(states)@, final(states)@),
))]
#[inline]
pub(crate) fn sa_tile(
    layout: Runs<Layout>,
    out: &mut [u8],
    table: &mut [u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    k::sa_tile(layout.get(), out, table, rk, n, first, states);
}

/// `out :=` four or eight rows of `A S`, from `first` on. Beside it, permutes up to one Keccak
/// state for each four rows.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, table@, s, n as nat),
        holds_terms(layout@, table@, rk@, true, n as nat),
        old(out)@.len() == 16 * tile_rows(layout@),
        first + tile_rows(layout@) <= n,
        old(states)@.len() == 0 || old(states)@.len() == 25 || (old(states)@.len() == 50 && layout@ == Layout::Mla),
    ensures
        final(out)@.len() == old(out)@.len(),
        is_as(n as nat, aes_matrix(rk@), first as int, tile_rows(layout@), s, final(out)@),
        final(states)@.len() == old(states)@.len(),
        permuted(old(states)@, final(states)@),
))]
#[inline]
pub(crate) fn as_tile(
    layout: Runs<Layout>,
    out: &mut [u8],
    table: &[u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    states: &mut [u64],
) {
    k::as_tile(layout.get(), out, table, rk, n, first, states);
}

/// `out :=` the product of four stored rows with `S`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, table@, s, n as nat),
        old(out)@.len() == 64,
        2 * n <= stride <= 4096,
        rows@.len() == 4 * stride,
    ensures
        final(out)@.len() == 64,
        is_as(n as nat, stored(rows@, stride as nat), 0, 4, s, final(out)@),
))]
#[inline]
pub(crate) fn table_rows_as(
    layout: Runs<Layout>,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    n: usize,
) {
    k::table_rows_as(layout.get(), out, rows, stride, table, n);
}

/// `out +=` the product of `count` columns of `S`, from `first` on, with the stored rows. `out` is
/// laid out in tiles of eight columns.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, table@, s, n as nat),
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
#[inline]
#[expect(clippy::too_many_arguments, reason = "the routine's own arguments")]
pub(crate) fn table_rows_sa(
    layout: Runs<Layout>,
    out: &mut [u8],
    rows: &[u8],
    stride: usize,
    table: &[u8],
    first: usize,
    n: usize,
    count: usize,
) {
    k::table_rows_sa(layout.get(), out, rows, stride, table, first, n, count);
}

/// Writes `blocks` blocks of 168 bytes of the output of each of two, three or four Keccak states.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 16,
        168 * blocks <= stride <= 4096,
        states@.len() == 25 * squeeze_lanes(form@),
        old(out)@.len() == squeeze_lanes(form@) * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|r: int| 0 <= r < squeeze_lanes(form@) ==> final(out)@.subrange(r * stride, r * stride + 168 * blocks)
            == squeezed(#[trigger] group(states@, r), 168, (168 * blocks) as nat),
))]
#[inline]
pub(crate) fn squeeze_rows(
    form: Runs<Squeeze>,
    out: &mut [u8],
    stride: usize,
    states: &[u64],
    blocks: usize,
) {
    k::squeeze_rows(form.get(), out, stride, states, blocks);
}
