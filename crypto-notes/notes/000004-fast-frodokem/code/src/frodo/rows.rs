//! The products with the `A` of SHAKE128, a few rows of `A` at a time.

use super::hash::Engine;
use super::kernel;
use super::kernel::Form;
use super::kernel::RowsForm;
use super::kernel::ShakeRows;
use super::kernel::Squeeze;
#[cfg(verus_keep_ghost)]
use super::math::rows::*;
#[cfg(verus_keep_ghost)]
use super::product::ready;
#[cfg(verus_keep_ghost)]
use super::product::tiled;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
use crate::sha3::RATE_128;
use crate::sha3::SHAKE_PAD;
#[cfg(verus_keep_ghost)]
use crate::sha3::group;
use crate::sha3::load_le64;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

/// Blocks of SHAKE128 output that hold a row.
pub(crate) open spec fn spec_blocks(n: nat) -> nat {
    if n == 640 { 8 } else if n == 976 { 12 } else { 16 }
}

/// Bytes from one stored row to the next.
pub(crate) open spec fn spec_stride(form: Form, n: nat) -> nat {
    match form {
        Form::X86 { .. } => if n == 640 { 1472 } else if n == 976 { 2112 } else { 2752 },
        Form::Arm { .. } => 168 * spec_blocks(n),
    }
}

/// Rows that are squeezed side by side.
pub(crate) open spec fn spec_lanes(form: Form) -> nat {
    match form {
        Form::X86 { shake, .. } => kernel::shake_lanes(shake@),
        Form::Arm { squeeze, .. } => kernel::squeeze_lanes(squeeze@),
    }
}

/// Rows that are stored at a time.
pub(crate) open spec fn spec_batch(form: Form) -> nat {
    match form {
        Form::X86 { rows, .. } => if spec_lanes(form) == 8 || rows@ != RowsForm::Avx2 { 8 } else { 4 },
        Form::Arm { squeeze, .. } => if squeeze@ == Squeeze::Two { 16 } else if squeeze@ == Squeeze::Three { 12 } else { 24 },
    }
}

/// Bytes of scratch before the stored rows.
pub(crate) open spec fn spec_lead(form: Form, n: nat) -> nat {
    match form {
        Form::X86 { .. } => if n == 976 { 32 } else { 0 },
        Form::Arm { .. } => 32 * n + 256,
    }
}

/// Bytes of scratch that the products take.
pub(crate) open spec fn spec_scratch_len(form: Form, n: nat) -> nat {
    spec_lead(form, n) + spec_batch(form) * spec_stride(form, n)
}

/// `rows` holds the rows `first .. first + count` of `A`, each to the end of its last block.
#[verifier::opaque]
spec fn holds_rows(rows: Seq<u8>, stride: nat, seed: Seq<u8>, first: int, count: nat, blocks: nat) -> bool {
    forall|r: int| 0 <= r < count ==> holds_at(rows, r * stride, 168 * blocks, shake128(#[trigger] row_input(seed, first + r), 168 * blocks))
}

/// Bounds on the blocks, the stride and the bytes of a batch.
proof fn lemma_shape(form: Form, n: nat)
    requires
        valid_n(n),
    ensures
        1 <= spec_blocks(n) <= 16,
        2 * n <= 168 * spec_blocks(n) <= spec_stride(form, n) <= 2752,
        form is X86 ==> 168 * spec_blocks(n) + 8 <= spec_stride(form, n),
        spec_batch(form) * spec_stride(form, n) <= 24 * 2752,
        n % 8 == 0,
{
    let (b, s) = (spec_batch(form) as int, spec_stride(form, n) as int);
    assert(b * s <= 24 * 2752) by (nonlinear_arith)
        requires
            0 <= b <= 24,
            0 <= s <= 2752,
    ;
}

/// No rows yet.
proof fn lemma_no_rows(rows: Seq<u8>, stride: nat, seed: Seq<u8>, first: int, blocks: nat)
    ensures
        holds_rows(rows, stride, seed, first, 0, blocks),
{
    reveal(holds_rows);
}

/// The first `fewer` rows.
proof fn lemma_fewer_rows(rows: Seq<u8>, stride: nat, seed: Seq<u8>, first: int, count: nat, fewer: nat, blocks: nat)
    requires
        holds_rows(rows, stride, seed, first, count, blocks),
        fewer <= count,
    ensures
        holds_rows(rows, stride, seed, first, fewer, blocks),
{
    reveal(holds_rows);
}

/// `lanes` more rows, written as `part` after the first `count`.
proof fn lemma_more_rows(
    before: Seq<u8>,
    part: Seq<u8>,
    after: Seq<u8>,
    stride: nat,
    seed: Seq<u8>,
    first: int,
    count: nat,
    lanes: nat,
    blocks: nat,
)
    requires
        holds_rows(before, stride, seed, first, count, blocks),
        168 * blocks <= stride,
        part.len() == lanes * stride,
        after.len() == before.len(),
        count * stride + part.len() <= after.len(),
        forall|t: int| 0 <= t < count * stride ==> #[trigger] after[t] == before[t],
        forall|t: int| 0 <= t < part.len() ==> after[count * stride + t] == #[trigger] part[t],
        forall|t: int| count * stride + part.len() <= t < after.len() ==> #[trigger] after[t] == before[t],
        forall|r: int| 0 <= r < lanes ==> part.subrange(r * stride, r * stride + 168 * blocks)
            == shake128(#[trigger] row_input(seed, first + count + r), 168 * blocks),
    ensures
        holds_rows(after, stride, seed, first, count + lanes, blocks),
{
    reveal(holds_rows);
    let len = 168 * blocks;
    let from = (count * stride) as int;
    assert forall|r: int| 0 <= r < count + lanes implies
        holds_at(after, r * stride, len, shake128(#[trigger] row_input(seed, first + r), len)) by {
        if r < count {
            lemma_rows_apart(r, count - r, stride as int);
            lemma_holds_kept(before, after, from, from + part.len(), r * stride, len, shake128(row_input(seed, first + r), len));
        } else {
            let q = r - count;
            lemma_rows_apart(count as int, q, stride as int);
            lemma_rows_apart(q, lanes - q, stride as int);
            lemma_holds_in_part(after, from, part, q * stride, len);
            assert(row_input(seed, first + count + q) == row_input(seed, first + r));
        }
    }
}

/// The `k` stored rows from `from` on are rows of `A`.
proof fn lemma_part(rows: Seq<u8>, part: Seq<u8>, stride: nat, seed: Seq<u8>, first: int, count: nat, blocks: nat, n: nat, from: nat, k: nat)
    requires
        holds_rows(rows, stride, seed, first, count, blocks),
        2 * n <= 168 * blocks <= stride,
        from + k <= count,
        part.len() == k * stride,
        forall|t: int| 0 <= t < part.len() ==> #[trigger] part[t] == rows[from * stride + t],
    ensures
        agrees(n, stored(part, stride), shake_matrix(seed, n), first + from, k),
{
    reveal(holds_rows);
    reveal(agrees);
    assert forall|r: int, j: int| 0 <= r < k && 0 <= j < n implies #[trigger] stored(part, stride)(r, j)
        == shake_matrix(seed, n)(first + from + r, j) by {
        let q = from + r;
        lemma_rows_apart(from as int, r, stride as int);
        lemma_rows_apart(r, k - r, stride as int);
        assert(row_input(seed, first + q) == row_input(seed, first + from + r));
        lemma_stored_entry(rows, q * stride, seed, first + q, 168 * blocks, n, j);
        let at = r * stride + 2 * j;
        assert(part[at] == rows[from * stride + at] && part[at + 1] == rows[from * stride + (at + 1)]);
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_blocks(n as nat)))]
const fn blocks(n: usize) -> usize {
    if n == 640 {
        8
    } else if n == 976 {
        12
    } else {
        16
    }
}

/// On x86-64 the stride is an odd multiple of 64, so that the rows fall in different cache sets.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_stride(form, n as nat)))]
const fn stride(form: Form, n: usize) -> usize {
    match form {
        Form::X86 { .. } => {
            if n == 640 {
                1472
            } else if n == 976 {
                2112
            } else {
                2752
            }
        }
        Form::Arm { .. } => RATE_128 * blocks(n),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_lanes(form)))]
const fn lanes(form: Form) -> usize {
    match form {
        Form::X86 { shake, .. } => match shake.get() {
            ShakeRows::Zmm => 8,
            _ => 4,
        },
        Form::Arm { squeeze, .. } => match squeeze.get() {
            Squeeze::Two => 2,
            Squeeze::Three => 3,
            Squeeze::Four => 4,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_batch(form)))]
const fn batch(form: Form) -> usize {
    match form {
        Form::X86 { rows, .. } => match rows.get() {
            RowsForm::Avx2 => lanes(form),
            _ => 8,
        },
        Form::Arm { squeeze, .. } => match squeeze.get() {
            Squeeze::Two => 16,
            Squeeze::Three => 12,
            Squeeze::Four => 24,
        },
    }
}

/// The rows of the next batch, of `left` rows. On x86-64 the batch divides them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        left > 0,
        form is X86 ==> left % 4 == 0 && (spec_batch(form) == 8 ==> left % 8 == 0),
    ensures
        r == if left < spec_batch(form) { left as nat } else { spec_batch(form) },
))]
const fn part(form: Form, left: usize) -> usize {
    match form {
        Form::Arm { .. } if left < batch(form) => left,
        _ => batch(form),
    }
}

/// At `n = 976` the 512-bit routines read the first 32 bytes of a row alone, so rows start half a
/// cache line in. On aarch64 the table that [`kernel::prepare`] writes comes first.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid_n(n as nat),
    ensures
        r == spec_lead(form, n as nat),
))]
const fn lead(form: Form, n: usize) -> usize {
    match form {
        Form::X86 { .. } => {
            if n == 976 {
                32
            } else {
                0
            }
        }
        Form::Arm { .. } => 32 * n + 256,
    }
}

/// Bytes of scratch that [`mul_as`] and [`mul_sa`] take.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        valid_n(n as nat),
    ensures
        r == spec_scratch_len(form, n as nat),
        r <= 0x2_0000,
))]
pub(crate) const fn scratch_len(form: Form, n: usize) -> usize {
    proof! {
        lemma_shape(form, n as nat);
    }
    lead(form, n) + batch(form) * stride(form, n)
}

/// Sets the first `count` states to the padded inputs of the rows from `first` on.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        count <= 4,
        first + count <= 0x1_0000,
    ensures
        forall|r: int| 0 <= r < count ==> #[trigger] group(final(states)@, r)
            == row_state(seed@, first + r),
))]
fn start_rows(states: &mut [u64; 100], seed: &[u8; 16], first: usize, count: usize) {
    let (low, middle) = (load_le64(seed, 0), load_le64(seed, 6));
    let high = (load_le64(seed, 8) >> 48) | (u64::from(SHAKE_PAD) << 16);
    let mut r = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= count <= 4,
            first + count <= 0x1_0000,
            low == le64_at(seed@, 0),
            middle == le64_at(seed@, 6),
            high == (le64_at(seed@, 8) >> 48u64) | (0x1fu64 << 16u64),
            forall|q: int| 0 <= q < r ==> #[trigger] group(states@, q) == row_state(seed@, first + q),
        decreases count - r,
    ))]
    while r < count {
        proof_decl! {
            let ghost before = states@;
        }
        let (_, s) = states.split_at_mut(25 * r);
        let (s, _) = s.split_at_mut(25);
        let mut l = 3;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                3 <= l <= 25,
                s@.len() == 25,
                forall|t: int| 3 <= t < l ==> #[trigger] s@[t] == 0,
            decreases 25 - l,
        ))]
        while l < 25 {
            s[l] = 0;
            l += 1;
        }
        s[0] = (low << 16) | (first + r) as u64;
        s[1] = middle;
        s[2] = high;
        s[20] = 0x8000_0000_0000_0000;
        proof! {
            lemma_row_state(seed@, (first + r) as u64, s@);
            assert(group(states@, r as int) =~= s@);
            assert forall|q: int| 0 <= q < r implies #[trigger] group(states@, q) == group(before, q) by {
                assert(group(states@, q) =~= group(before, q));
            }
        }
        r += 1;
    }
}

/// Stores as many rows of `A` as are squeezed side by side, from `first` on.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        1 <= blocks <= 16,
        168 * blocks <= stride <= 4096,
        engine.form is X86 ==> 168 * blocks + 8 <= stride,
        first <= 1344,
        old(out)@.len() == spec_lanes(engine.form) * stride,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|q: int| 0 <= q < spec_lanes(engine.form) ==> final(out)@.subrange(q * stride, q * stride + 168 * blocks)
            == shake128(#[trigger] row_input(seed@, first + q), (168 * blocks) as nat),
))]
#[inline(always)]
fn generate(
    engine: Engine,
    out: &mut [u8],
    stride: usize,
    states: &mut [u64; 100],
    seed: &[u8; 16],
    first: usize,
    blocks: usize,
) {
    let squeeze = match engine.form {
        Form::X86 { shake, .. } => {
            kernel::shake_rows(shake, out, seed, first, blocks, stride);
            return;
        }
        Form::Arm { squeeze, .. } => squeeze,
    };
    let lanes = lanes(engine.form);
    start_rows(states, seed, first, lanes);
    let (used, _) = states.split_at(25 * lanes);
    kernel::squeeze_rows(squeeze, out, stride, used, blocks);
    proof! {
        assert forall|q: int| 0 <= q < lanes implies out@.subrange(q * stride, q * stride + 168 * blocks)
            == shake128(#[trigger] row_input(seed@, first + q), (168 * blocks) as nat) by {
            assert(group(used@, q) =~= group(states@, q));
            assert(group(states@, q) == row_state(seed@, first + q));
            lemma_row_output(seed@, first + q, (168 * blocks) as nat);
        }
    }
}

/// Stores the rows `first .. first + count` of `A`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        first + count <= n,
        count <= spec_batch(engine.form),
        old(rows)@.len() == spec_batch(engine.form) * spec_stride(engine.form, n as nat),
    ensures
        final(rows)@.len() == old(rows)@.len(),
        holds_rows(final(rows)@, spec_stride(engine.form, n as nat), seed@, first as int, count as nat, spec_blocks(n as nat)),
))]
#[inline(always)]
fn fill(
    engine: Engine,
    rows: &mut [u8],
    states: &mut [u64; 100],
    seed: &[u8; 16],
    n: usize,
    first: usize,
    count: usize,
) {
    let (stride, blocks) = (stride(engine.form, n), blocks(n));
    proof_decl! {
        let ghost all = spec_batch(engine.form);
    }
    proof! {
        lemma_shape(engine.form, n as nat);
        lemma_no_rows(rows@, stride as nat, seed@, first as int, blocks as nat);
    }
    let lanes = lanes(engine.form);
    // `lanes` divides the batch, so the last group fits.
    let mut r = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first + count <= 1344,
            count <= all <= 24,
            r <= all,
            1 <= blocks <= 16,
            168 * blocks <= stride <= 2752,
            rows@.len() == all * stride,
            rows@.len() <= 24 * 2752,
            rows@.len() == old(rows)@.len(),
            (lanes == 2 && all == 16 && r % 2 == 0) || (lanes == 3 && all == 12 && r % 3 == 0) || (lanes == 4 && all % 4 == 0 && r % 4 == 0) || (lanes == 8 && all == 8 && r % 8 == 0),
            lanes == spec_lanes(engine.form),
            engine.form is X86 ==> 168 * blocks + 8 <= stride,
            holds_rows(rows@, stride as nat, seed@, first as int, r as nat, blocks as nat),
        decreases all - r,
    ))]
    while r < count {
        proof_decl! {
            let ghost before = rows@;
        }
        proof! {
            lemma_rows_apart(r as int, lanes as int, stride as int);
            lemma_rows_apart(r + lanes, all - r - lanes, stride as int);
        }
        let (_, out) = rows.split_at_mut(r * stride);
        let (out, _) = out.split_at_mut(lanes * stride);
        generate(engine, out, stride, states, seed, first + r, blocks);
        proof! {
            lemma_more_rows(before, out@, rows@, stride as nat, seed@, first as int, r as nat, lanes as nat, blocks as nat);
        }
        r += lanes;
    }
    proof! {
        lemma_fewer_rows(rows@, stride as nat, seed@, first as int, r as nat, count as nat, blocks as nat);
    }
}

/// On x86-64, one copy of the loop for each dimension and choice of routines. What the loop keeps
/// then fits the registers that a call preserves, and no pointer or count is reloaded from the
/// stack (`tools/reload`).
macro_rules! specialized {
    ($f:ident($engine:ident, $out:ident, $s:ident, $seed:ident, $n:ident, $scratch:ident)) => {
        specialized!(@ $f($engine, $out, $s, $seed, $n, $scratch):
            (Zmm, Vnni) (Zmm, VnniYmm) (Zmm, Avx2)
            (Vl, Vnni) (Vl, VnniYmm) (Vl, Avx2)
            (Avx2, Vnni) (Avx2, VnniYmm) (Avx2, Avx2))
    };
    (@ $f:ident($engine:ident, $out:ident, $s:ident, $seed:ident, $n:ident, $scratch:ident):
        $(($shake:ident, $rows:ident))*) => {
        match $engine.form {
            Form::X86 { aes, rows, shake, sponge2, ride } => match (shake.get(), rows.get()) {
                $((ShakeRows::$shake, RowsForm::$rows) => {
                    let (shake, rows) = (shake.named(ShakeRows::$shake), rows.named(RowsForm::$rows));
                    let form = Form::X86 { aes, rows, shake, sponge2, ride };
                    let engine = Engine { form, perm: $engine.perm };
                    if $n == 640 {
                        $f(engine, $out, $s, $seed, 640, $scratch)
                    } else if $n == 976 {
                        $f(engine, $out, $s, $seed, 976, $scratch)
                    } else {
                        $f(engine, $out, $s, $seed, 1344, $scratch)
                    }
                })*
            },
            Form::Arm { .. } => $f($engine, $out, $s, $seed, $n, $scratch),
        }
    };
}

/// `out := A S`, for `S^T` in `s`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(engine.form, n as nat),
        ready(engine.form, old(scratch)@, s@, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_as(n as nat, shake_matrix(seed@, n as nat), 0, n as nat, s@, final(out)@),
))]
#[inline(never)]
pub(crate) fn mul_as(
    engine: Engine,
    out: &mut [u8],
    s: &[u8],
    seed: &[u8; 16],
    n: usize,
    scratch: &mut [u8],
) {
    specialized!(mul_as_at(engine, out, s, seed, n, scratch))
}

/// [`mul_as`], in one copy for each case of `specialized`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(engine.form, n as nat),
        ready(engine.form, old(scratch)@, s@, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_as(n as nat, shake_matrix(seed@, n as nat), 0, n as nat, s@, final(out)@),
))]
#[inline(always)]
fn mul_as_at(
    engine: Engine,
    out: &mut [u8],
    s: &[u8],
    seed: &[u8; 16],
    n: usize,
    scratch: &mut [u8],
) {
    let stride = stride(engine.form, n);
    if out.len() != 16 * n || s.len() != 16 * n || scratch.len() != scratch_len(engine.form, n) {
        crate::error::refuse("frodo::rows", "a length is out of range");
    }
    let (table, rows) = scratch.split_at_mut(lead(engine.form, n));
    let mut states = [0u64; 100];
    // The address of a copy in the frame takes no register.
    let copy = *seed;
    let mut first = 0;
    proof_decl! {
        let ghost a = shake_matrix(seed@, n as nat);
        let ghost batch = spec_batch(engine.form);
    }
    proof! {
        assert(engine.form is Arm ==> table@ =~= old(scratch)@.take(32 * n + 256));
        lemma_as_start(n as nat, a, s@, out@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            out@.len() == 16 * n,
            s@.len() == 16 * n,
            all_small(s@),
            stride == spec_stride(engine.form, n as nat),
            batch == spec_batch(engine.form),
            rows@.len() == batch * stride,
            a == shake_matrix(seed@, n as nat),
            copy@ == seed@,
            engine.form matches Form::Arm { layout, .. } ==> table@.len() == 32 * n + 256 && holds_operand(layout@, table@, s@, n as nat),
            first <= n,
            first % 4 == 0,
            engine.form is X86 && batch == 8 ==> first % 8 == 0,
            is_as(n as nat, a, 0, first as nat, s@, out@),
        decreases n - first,
    ))]
    while first < n {
        proof! {
            lemma_shape(engine.form, n as nat);
        }
        let count = part(engine.form, n - first);
        fill(engine, rows, &mut states, &copy, n, first, count);
        match engine.form {
            Form::X86 { rows: form, .. } => {
                proof_decl! {
                    let ghost before = out@;
                }
                let (_, part) = out.split_at_mut(16 * first);
                let (part, _) = part.split_at_mut(16 * count);
                kernel::rows_as(form, part, s, rows, n, stride, count);
                proof! {
                    assert(0 * (stride as nat) == 0);
                    lemma_part(rows@, rows@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat), n as nat, 0, count as nat);
                    lemma_as_step(n as nat, a, stored(rows@, stride as nat), first as nat, count as nat, s@, before, part@, out@);
                }
            }
            Form::Arm { layout, .. } => {
                let mut r = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        valid_n(n as nat),
                        out@.len() == 16 * n,
                        s@.len() == 16 * n,
                        all_small(s@),
                        stride == spec_stride(engine.form, n as nat),
                        batch == spec_batch(engine.form),
                        rows@.len() == batch * stride,
                        a == shake_matrix(seed@, n as nat),
                        table@.len() == 32 * n + 256,
                        holds_operand(layout@, table@, s@, n as nat),
                        r <= count <= batch,
                        first + count <= n,
                        r % 4 == 0,
                        count % 4 == 0,
                        holds_rows(rows@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat)),
                        is_as(n as nat, a, 0, (first + r) as nat, s@, out@),
                    decreases count - r,
                ))]
                while r < count {
                    proof_decl! {
                        let ghost before = out@;
                    }
                    proof! {
                        lemma_shape(engine.form, n as nat);
                        lemma_rows_apart(r as int, 4, stride as int);
                        lemma_rows_apart(r + 4, batch - r - 4, stride as int);
                    }
                    let (_, part) = out.split_at_mut(16 * (first + r));
                    let (part, _) = part.split_at_mut(64);
                    let (_, four) = rows.split_at(r * stride);
                    let (four, _) = four.split_at(4 * stride);
                    proof_with! { Ghost(s@) }
                    kernel::table_rows_as(layout, part, four, stride, table, n);
                    proof! {
                        lemma_part(rows@, four@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat), n as nat, r as nat, 4);
                        lemma_as_step(n as nat, a, stored(four@, stride as nat), (first + r) as nat, 4, s@, before, part@, out@);
                    }
                    r += 4;
                }
            }
        }
        first += count;
    }
}

/// `out := S A`, for `S` in `s`, in tiles of 8 columns on aarch64.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(engine.form, n as nat),
        ready(engine.form, old(scratch)@, s@, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_sa(tiled(engine.form), n as nat, shake_matrix(seed@, n as nat), s@, final(out)@),
        ready(engine.form, final(scratch)@, s@, n as nat),
))]
#[inline(never)]
pub(crate) fn mul_sa(
    engine: Engine,
    out: &mut [u8],
    s: &[u8],
    seed: &[u8; 16],
    n: usize,
    scratch: &mut [u8],
) {
    specialized!(mul_sa_at(engine, out, s, seed, n, scratch))
}

/// [`mul_sa`], in one copy for each case of `specialized`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        valid_n(n as nat),
        old(out)@.len() == 16 * n,
        s@.len() == 16 * n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(engine.form, n as nat),
        ready(engine.form, old(scratch)@, s@, n as nat),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_sa(tiled(engine.form), n as nat, shake_matrix(seed@, n as nat), s@, final(out)@),
        ready(engine.form, final(scratch)@, s@, n as nat),
))]
#[inline(always)]
fn mul_sa_at(
    engine: Engine,
    out: &mut [u8],
    s: &[u8],
    seed: &[u8; 16],
    n: usize,
    scratch: &mut [u8],
) {
    let stride = stride(engine.form, n);
    if out.len() != 16 * n || s.len() != 16 * n || scratch.len() != scratch_len(engine.form, n) {
        crate::error::refuse("frodo::rows", "a length is out of range");
    }
    let (table, rows) = scratch.split_at_mut(lead(engine.form, n));
    let mut states = [0u64; 100];
    // The address of a copy in the frame takes no register.
    let copy = *seed;
    crate::bytes::clear(out);
    let mut first = 0;
    proof_decl! {
        let ghost a = shake_matrix(seed@, n as nat);
        let ghost batch = spec_batch(engine.form);
    }
    proof! {
        assert(engine.form is Arm ==> table@ =~= old(scratch)@.take(32 * n + 256));
        lemma_sa_start(tiled(engine.form), n as nat, a, s@, out@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            out@.len() == 16 * n,
            s@.len() == 16 * n,
            all_small(s@),
            stride == spec_stride(engine.form, n as nat),
            batch == spec_batch(engine.form),
            rows@.len() == batch * stride,
            a == shake_matrix(seed@, n as nat),
            copy@ == seed@,
            engine.form matches Form::Arm { layout, .. } ==> table@.len() == 32 * n + 256 && holds_operand(layout@, table@, s@, n as nat),
            first <= n,
            first % 4 == 0,
            engine.form is X86 && batch == 8 ==> first % 8 == 0,
            sa_upto(tiled(engine.form), n as nat, a, first as nat, s@, out@),
        decreases n - first,
    ))]
    while first < n {
        proof! {
            lemma_shape(engine.form, n as nat);
        }
        let count = part(engine.form, n - first);
        fill(engine, rows, &mut states, &copy, n, first, count);
        match engine.form {
            Form::X86 { rows: form, .. } => {
                let step = match form.get() {
                    RowsForm::Avx2 => 4,
                    _ => 8,
                };
                let mut r = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        valid_n(n as nat),
                        out@.len() == 16 * n,
                        s@.len() == 16 * n,
                        all_small(s@),
                        stride == spec_stride(engine.form, n as nat),
                        batch == spec_batch(engine.form),
                        rows@.len() == batch * stride,
                        a == shake_matrix(seed@, n as nat),
                        step == kernel::rows_per_call(form@),
                        r <= count <= batch,
                        first + count <= n,
                        (step == 4 && r % 4 == 0 && count % 4 == 0) || (step == 8 && r % 8 == 0 && count % 8 == 0),
                        holds_rows(rows@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat)),
                        sa_upto(false, n as nat, a, (first + r) as nat, s@, out@),
                    decreases count - r,
                ))]
                while r < count {
                    proof_decl! {
                        let ghost before = out@;
                    }
                    proof! {
                        lemma_shape(engine.form, n as nat);
                        lemma_rows_apart(r as int, step as int, stride as int);
                        lemma_rows_apart(r + step, batch - r - step, stride as int);
                    }
                    let (_, part) = rows.split_at(r * stride);
                    let (part, _) = part.split_at(step * stride);
                    kernel::rows_sa(form, out, s, first + r, part, n, stride);
                    proof! {
                        lemma_part(rows@, part@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat), n as nat, r as nat, step as nat);
                        lemma_sa_step(false, n as nat, a, stored(part@, stride as nat), (first + r) as nat, step as nat, s@, before, out@);
                    }
                    r += step;
                }
            }
            Form::Arm { layout, .. } => {
                proof_decl! {
                    let ghost before = out@;
                }
                proof! {
                    lemma_rows_apart(count as int, batch - count, stride as int);
                }
                let (part, _) = rows.split_at(count * stride);
                proof_with! { Ghost(s@) }
                kernel::table_rows_sa(layout, out, part, stride, table, first, n, count);
                proof! {
                    assert(0 * (stride as nat) == 0);
                    lemma_part(rows@, part@, stride as nat, seed@, first as int, count as nat, spec_blocks(n as nat), n as nat, 0, count as nat);
                    lemma_sa_step(true, n as nat, a, stored(part@, stride as nat), first as nat, count as nat, s@, before, out@);
                }
            }
        }
        first += count;
    }
    proof! {
        lemma_sa_end(tiled(engine.form), n as nat, a, s@, out@);
        assert(engine.form is Arm ==> scratch@.take(32 * n + 256) =~= table@);
    }
}
