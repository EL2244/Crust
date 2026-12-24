//! The products with `A` and with the matrices of a key or a ciphertext, over the routines of
//! either architecture, with the hashing that runs beside them.

use super::codec;
use super::hash;
use super::hash::Engine;
use super::kernel;
use super::kernel::AesForm;
use super::kernel::Form;
use super::kernel::Runs;
#[cfg(verus_keep_ghost)]
use super::kernel::riding_blocks;
#[cfg(verus_keep_ghost)]
use super::math::adding::*;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::sponge::*;
#[cfg(verus_keep_ghost)]
use super::math::tail::*;
#[cfg(verus_keep_ghost)]
use super::math::words::*;
use super::params::ParamSet;
use super::params::Prg;
use super::params::SEED_A_LEN;
use super::params::SMALL_LEN;
use super::rows;
use super::schedule::SCHEDULE_LEN;
use super::schedule::expand_public_key;
#[cfg(verus_keep_ghost)]
use super::spec::codec::pack;
#[cfg(verus_keep_ghost)]
use super::spec::kem::packed_len;
#[cfg(verus_keep_ghost)]
use super::spec::kem::pk_len;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
#[cfg(verus_keep_ghost)]
use super::spec::params;
use super::tail;
use super::tiles;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
use crate::sha3::store_lanes;
use crate::support::wipe_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// What expands the matrix `A`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Generator {
    /// `seedA`.
    pub(crate) seed: [u8; SEED_A_LEN],
    /// Its key schedule, at the sets that use AES.
    pub(crate) schedule: [u8; SCHEDULE_LEN],
}

#[cfg(verus_keep_ghost)]
verus! {

impl Generator {
    /// The schedule is the seed's where it is used, and zeros elsewhere.
    pub(crate) open spec fn wf(&self, set: ParamSet) -> bool {
        self.schedule@ == if set.prg == Prg::Aes { crate::aes::spec::schedule_128(self.seed@) } else { zero_bytes(176) }
    }
}

/// Whether `S A` comes out in tiles of 8 columns.
pub(crate) open spec fn tiled(form: Form) -> bool {
    form is Arm
}

/// `scratch` begins with what the products with stored rows need of the operand `s`.
pub(crate) open spec fn ready(form: Form, scratch: Seq<u8>, s: Seq<u8>, n: nat) -> bool {
    match form {
        Form::X86 { .. } => true,
        Form::Arm { layout, .. } => scratch.len() >= 32 * n + 256 && holds_operand(layout@, scratch.take((32 * n + 256) as int), s, n),
    }
}

/// Bytes of scratch.
pub(crate) open spec fn spec_scratch_len(form: Form, set: ParamSet) -> nat {
    let n = params(set).n;
    match (set.prg, form) {
        (Prg::Shake, _) => rows::spec_scratch_len(form, n),
        (Prg::Aes, Form::X86 { .. }) => 30976 + 16 * n,
        (Prg::Aes, Form::Arm { .. }) => 32 * n + 256,
    }
}

/// Bytes that [`public_matrix`] holds a product in.
pub(crate) open spec fn spec_product_len(form: Form, set: ParamSet) -> nat {
    if set.prg == Prg::Aes && form is Arm { 128 } else { 16 * params(set).n }
}

/// The noise is the same after `rest` has been filled up to `end`.
proof fn lemma_filled(r: nat, before: Seq<u8>, after: Seq<u8>, done: int, end: int, start: Seq<u64>, now: Seq<u64>, stream: Seq<u8>)
    requires
        r == 136 || r == 168,
        0 <= done <= end <= before.len(),
        (before.len() - done) % r as int == 0,
        stream == squeezed(start, r, (end - done) as nat),
        after == before.take(done) + stream + before.skip(end),
        end == before.len() || (end == done && now == start),
    ensures
        (before.len() - end) % r as int == 0,
        after.take(end) + squeezed(now, r, (before.len() - end) as nat) == before.take(done) + squeezed(start, r, (before.len() - done) as nat),
{
    lemma_squeezed_len(start, r, (end - done) as nat);
    lemma_squeezed_len(now, r, (before.len() - end) as nat);
    assert(0int % 136 == 0 && 0int % 168 == 0);
    assert(after.take(end) + squeezed(now, r, (before.len() - end) as nat) =~= before.take(done) + squeezed(start, r, (before.len() - done) as nat));
}

} // verus!

impl Generator {
    /// The generator of `seed_a`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            seed_a@.len() == 16,
        ensures
            r.seed@ == seed_a@,
            r.wf(set),
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub(crate) fn new(set: ParamSet, seed_a: &[u8]) -> Self {
        let mut seed = [0; SEED_A_LEN];
        seed.copy_from_slice(seed_a);
        let mut schedule = [0; SCHEDULE_LEN];
        proof! {
            assert(schedule@ =~= zero_bytes(176));
        }
        if let Prg::Aes = set.prg {
            expand_public_key(&seed, &mut schedule);
        }
        Self { seed, schedule }
    }

    /// Wipes the seed and its schedule.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).seed@ =~= zero_bytes(16),
            final(self).schedule@ =~= zero_bytes(176),
    ))]
    pub(crate) fn wipe(&mut self) {
        wipe_bytes(&mut self.seed);
        wipe_bytes(&mut self.schedule);
    }
}

/// Bytes of scratch that the functions below take.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == spec_scratch_len(form, set),
        r <= 0x2_0000,
))]
pub(crate) const fn scratch_len(form: Form, set: ParamSet) -> usize {
    let n = set.n();
    match (set.prg, form) {
        (Prg::Shake, _) => rows::scratch_len(form, n),
        (Prg::Aes, Form::X86 { .. }) => 30_976 + 16 * n,
        (Prg::Aes, Form::Arm { .. }) => 32 * n + 256,
    }
}

/// Whether the products with `A` absorb an input beside their own work.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (set.prg == Prg::Aes && form is Arm)))]
pub(crate) const fn absorbs(form: Form, set: ParamSet) -> bool {
    matches!((set.prg, form), (Prg::Aes, Form::Arm { .. }))
}

/// How far a stream of `len` bytes, with `done` written, is filled before [`tail::finish`]: no
/// further where [`kernel::sponge2`] can squeeze it beside an absorb, and else to its end.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == len || (r == done && form is X86),
))]
const fn filled_before_tail(form: Form, done: usize, len: usize) -> usize {
    match form {
        Form::X86 {
            sponge2: Some(_), ..
        } => done,
        _ => len,
    }
}

/// Bytes that [`public_matrix`] holds a product in.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_product_len(form, set)))]
pub(crate) const fn product_len(form: Form, set: ParamSet) -> usize {
    if absorbs(form, set) {
        SMALL_LEN
    } else {
        set.wide_len()
    }
}

/// Makes `scratch` ready for products of stored rows with `s`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        s@.len() == 16 * params(set).n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(form, set),
    ensures
        final(scratch)@.len() == old(scratch)@.len(),
        ready(form, final(scratch)@, s@, params(set).n),
))]
pub(crate) fn prepare(form: Form, set: ParamSet, scratch: &mut [u8], s: &[u8]) {
    if let Form::Arm { layout, .. } = form {
        let (table, _) = scratch.split_at_mut(32 * set.n() + 256);
        // The products with stored rows do not use the schedule's part of the table.
        let unused = [0; SCHEDULE_LEN];
        kernel::prepare(layout, table, s, &unused, set.n(), false);
        proof! {
            assert(scratch@.take(table@.len() as int) =~= table@);
        }
    }
}

/// `out := X S^T`, for `X` and `S` of 8 rows.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out)@.len() == 128,
        x@.len() == 16 * params(set).n,
        s@.len() == 16 * params(set).n,
        all_small(s@),
        ready(form, scratch@, s@, params(set).n),
    ensures
        final(out)@.len() == 128,
        is_dot8(params(set).n, x@, s@, final(out)@),
))]
pub(crate) fn dot8(form: Form, set: ParamSet, out: &mut [u8], x: &[u8], s: &[u8], scratch: &[u8]) {
    let n = set.n();
    match form {
        Form::X86 { rows, .. } => {
            kernel::rows_as(rows, out, s, x, n, 2 * n, 8);
            proof! {
                lemma_dot8(n as nat, x@, s@, out@, x@, out@, 8, x@, out@);
            }
        }
        Form::Arm { layout, .. } => {
            let (table, _) = scratch.split_at(32 * n + 256);
            let (upper, lower) = out.split_at_mut(64);
            let (front, back) = x.split_at(8 * n);
            proof! {
                assert(table@ =~= scratch@.take(table@.len() as int));
            }
            proof_with! { Ghost(s@) }
            kernel::table_rows_as(layout, upper, front, 2 * n, table, n);
            proof_with! { Ghost(s@) }
            kernel::table_rows_as(layout, lower, back, 2 * n, table, n);
            proof! {
                assert(out@ =~= upper@ + lower@);
                lemma_dot8(n as nat, x@, s@, out@, front@, upper@, 4, back@, lower@);
            }
        }
    }
}

/// The x86-64 product `S A` if `left`, else `A S`, and `stream :=` the output of `b`. The routine
/// of the product squeezes the last blocks if the configuration's `ride` is set.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out)@.len() == 16 * params(set).n,
        s@.len() == 16 * params(set).n,
        old(scratch)@.len() == 30976 + 16 * params(set).n,
        old(stream)@.len() as int % rate(set) as int == 0,
        old(stream)@.len() <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        left ==> is_sa(false, params(set).n, aes_matrix(rk@), s@, final(out)@),
        !left ==> is_as(params(set).n, aes_matrix(rk@), 0, params(set).n, s@, final(out)@),
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(old(b)@, rate(set), old(stream)@.len()),
        old(stream)@.len() == 0 ==> final(b)@ == old(b)@,
))]
#[expect(clippy::too_many_arguments, reason = "a product and a sponge")]
fn whole(
    engine: Engine,
    form: Runs<AesForm>,
    left: bool,
    set: ParamSet,
    out: &mut [u8],
    s: &[u8],
    rk: &[u8; SCHEDULE_LEN],
    scratch: &mut [u8],
    b: &mut [u64; 25],
    stream: &mut [u8],
) {
    let (n, rate) = (set.n(), set.rate());
    let all = hash::blocks_in(stream.len(), rate);
    let most = match engine.form {
        Form::X86 { ride: true, .. } => set.riding_blocks(),
        _ => 0,
    };
    let blocks = if all < most { all } else { most };
    proof! {
        lemma_split_blocks(stream@.len() as int, all as int, blocks as int, rate as int);
    }
    let (before, inside) = stream.split_at_mut((all - blocks) * rate);
    hash::squeeze(engine, b, rate, before);
    let (state, _) = scratch.split_at_mut(200);
    store_lanes(b, state);
    proof! {
        assert(scratch@.take(200) =~= state@);
        lemma_lanes_of_bytes(b@, scratch@);
        lemma_squeezed_append(old(b)@, rate as nat, before@.len(), inside@.len());
    }
    if left {
        kernel::aes_sa(form, out, s, rk, inside, scratch, n, blocks, rate);
    } else {
        kernel::aes_as(form, out, s, rk, inside, scratch, n, blocks, rate);
    }
    proof! {
        assert(stream@ =~= before@ + inside@);
    }
}

/// `out := S A`, in tiles on aarch64, `stream :=` the output of `b`, and `a` absorbs `input`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        generator.wf(set),
        old(out)@.len() == 16 * params(set).n,
        s@.len() == 16 * params(set).n,
        all_small(s@),
        old(scratch)@.len() == spec_scratch_len(engine.form, set),
        old(stream)@.len() as int % rate(set) as int == 0,
        old(stream)@.len() <= 0x1_0000,
        input@.len() as int % rate(set) as int == 0,
        input@.len() <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        is_sa(tiled(engine.form), params(set).n, entries(set, generator.seed@), s@, final(out)@),
        ready(engine.form, final(scratch)@, s@, params(set).n),
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(old(b)@, rate(set), old(stream)@.len()),
        final(a)@ == absorb_blocks(old(a)@, input@, rate(set)),
        old(stream)@.len() == 0 && engine.form is X86 ==> final(b)@ == old(b)@,
))]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
pub(crate) fn mul_sa(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    out: &mut [u8],
    s: &[u8],
    scratch: &mut [u8],
    b: &mut [u64; 25],
    stream: &mut [u8],
    a: &mut [u64; 25],
    input: &[u8],
) {
    let rk = &generator.schedule;
    match (set.prg, engine.form) {
        (Prg::Aes, Form::Arm { layout, .. }) => {
            tiles::mul_sa(
                engine, layout, set, out, s, rk, scratch, b, stream, a, input,
            );
            proof! {
                assert(scratch@.take(scratch@.len() as int) =~= scratch@);
            }
        }
        (Prg::Aes, Form::X86 { aes, .. }) => {
            whole(engine, aes, true, set, out, s, rk, scratch, b, stream);
            hash::absorb(engine, a, set.rate(), input);
        }
        (Prg::Shake, _) => {
            hash::squeeze(engine, b, set.rate(), stream);
            hash::absorb(engine, a, set.rate(), input);
            prepare(engine.form, set, scratch, s);
            rows::mul_sa(engine, out, s, &generator.seed, set.n(), scratch);
        }
    }
}

/// `e += S A`, for the product that [`mul_sa`] left in `product`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(seed): Ghost<Seq<u8>>, Ghost(s): Ghost<Seq<u8>>
    requires
        old(e)@.len() == 16 * params(set).n,
        product@.len() == 16 * params(set).n,
        is_sa(tiled(form), params(set).n, entries(set, seed), s, product@),
    ensures
        final(e)@.len() == old(e)@.len(),
        adds_sa(params(set).n, entries(set, seed), s, old(e)@, final(e)@),
))]
pub(crate) fn add_sa(form: Form, set: ParamSet, e: &mut [u8], product: &[u8]) {
    match form {
        Form::X86 { .. } => codec::add_words(e, product),
        Form::Arm { .. } => codec::add_tiles(e, product, set.n()),
    }
    proof! {
        let n = params(set).n;
        assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n implies #[trigger] word(e@, k * n + j)
            == (word(old(e)@, k * n + j) + word(product@, place(tiled(form), n, k, j))) % 0x1_0000 by {
            super::math::sums::lemma_index(k, j, 8, n);
        }
        lemma_added_sa(tiled(form), n, entries(set, seed), s, product@, old(e)@, e@);
    }
}

/// Completes the public key `pk`, which begins with `seedA`. The noise of `E` is the first `done`
/// bytes of `rest` and then the output of `b`. The start of `rest` becomes `A S + E`. Returns how
/// many bytes of `pk` the state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        generator.wf(set),
        old(pk)@.len() == pk_len(params(set)),
        st@.len() == 16 * params(set).n,
        all_small(st@),
        is_table(set, cdf@),
        old(scratch)@.len() == spec_scratch_len(engine.form, set),
        old(product)@.len() == spec_product_len(engine.form, set),
        16 * params(set).n <= old(rest)@.len() <= 0x1_0000,
        done <= old(rest)@.len(),
        (old(rest)@.len() - done) % rate(set) as int == 0,
        old(a)@ == zero_lanes(),
    ensures
        final(pk)@.len() == old(pk)@.len(),
        final(rest)@.len() == old(rest)@.len(),
        final(pk)@.take(16) == old(pk)@.take(16),
        adds_as(
            params(set).n,
            entries(set, generator.seed@),
            st@,
            samples_of(cdf@, (old(rest)@.take(done as int) + squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat)).take(16 * params(set).n as int)),
            final(rest)@.take(16 * params(set).n as int),
        ),
        final(pk)@.skip(16) == pack(params(set), mat(params(set), final(rest)@.take(16 * params(set).n as int), params(set).n, 8), params(set).n, 8),
        r <= final(pk)@.len(),
        r as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(pk)@.take(r as int), rate(set)),
))]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
pub(crate) fn public_matrix(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    pk: &mut [u8],
    st: &[u8],
    cdf: &[u8; 24],
    scratch: &mut [u8],
    product: &mut [u8],
    b: &mut [u64; 25],
    rest: &mut [u8],
    done: usize,
    a: &mut [u64; 25],
) -> usize {
    let rk = &generator.schedule;
    if let (Prg::Aes, Form::Arm { layout, .. }) = (set.prg, engine.form) {
        return tiles::public_matrix(
            layout, set, pk, st, rk, cdf, scratch, product, b, rest, done, a,
        );
    }
    let end = filled_before_tail(engine.form, done, rest.len());
    let (_, stream) = rest.split_at_mut(done);
    let (stream, _) = stream.split_at_mut(end - done);
    proof! {
        assert(0int % 136 == 0 && 0int % 168 == 0 && 0int / 136 == 0 && 0int / 168 == 0);
    }
    if let (Prg::Aes, Form::X86 { aes, .. }) = (set.prg, engine.form) {
        whole(engine, aes, false, set, product, st, rk, scratch, b, stream);
    } else {
        hash::squeeze(engine, b, set.rate(), stream);
        prepare(engine.form, set, scratch, st);
        rows::mul_as(engine, product, st, &generator.seed, set.n(), scratch);
    }
    proof! {
        assert(rest@ =~= old(rest)@.take(done as int) + stream@ + old(rest)@.skip(end as int));
        lemma_filled(rate(set), old(rest)@, rest@, done as int, end as int, old(b)@, b@, stream@);
    }
    let r = tail::finish(engine, set, pk, SEED_A_LEN, product, cdf, b, rest, end, a);
    proof! {
        let n = params(set).n;
        let raw = (old(rest)@.take(done as int) + squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat)).take(16 * n as int);
        let (e, sum) = (samples_of(cdf@, raw), rest@.take(16 * n as int));
        lemma_squeezed_len(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
        lemma_samples_of(cdf@, raw);
        assert(adds_as(n, entries(set, generator.seed@), st@, e, sum)) by {
            reveal(sums_below);
            lemma_added_as(n, entries(set, generator.seed@), st@, product@, cdf@, raw, e, e, sum);
        }
        lemma_sizes(set);
        lemma_packed_all(params(set), sum, pk@, 16, n, 8);
    }
    r
}

/// Writes `c1`. The noise of `E'` and what follows it is the first `done` bytes of `rest` and then
/// the output of `b`. The start of `rest` becomes `S' A + E'`. Returns how many bytes of `c1` the
/// state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        generator.wf(set),
        old(c1)@.len() == packed_len(params(set)),
        s@.len() == 16 * params(set).n,
        all_small(s@),
        is_table(set, cdf@),
        old(scratch)@.len() == spec_scratch_len(engine.form, set),
        old(product)@.len() == 16 * params(set).n,
        16 * params(set).n <= old(rest)@.len() <= 0x1_0000,
        done <= old(rest)@.len(),
        (old(rest)@.len() - done) % rate(set) as int == 0,
        old(a)@ == zero_lanes(),
    ensures
        final(c1)@.len() == old(c1)@.len(),
        final(rest)@.len() == old(rest)@.len(),
        ready(engine.form, final(scratch)@, s@, params(set).n),
        ({
            let raw = old(rest)@.take(done as int) + squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
            let wide = 16 * params(set).n as int;
            &&& adds_sa(params(set).n, entries(set, generator.seed@), s@, samples_of(cdf@, raw.take(wide)), final(rest)@.take(wide))
            &&& final(c1)@ == pack(params(set), mat(params(set), final(rest)@.take(wide), 8, params(set).n), 8, params(set).n)
            &&& final(rest)@.skip(wide) == raw.skip(wide)
        }),
        r <= final(c1)@.len(),
        r as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(c1)@.take(r as int), rate(set)),
))]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
pub(crate) fn cipher_matrix(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    c1: &mut [u8],
    s: &[u8],
    cdf: &[u8; 24],
    scratch: &mut [u8],
    product: &mut [u8],
    b: &mut [u64; 25],
    rest: &mut [u8],
    done: usize,
    a: &mut [u64; 25],
) -> usize {
    let end = filled_before_tail(engine.form, done, rest.len());
    let (_, stream) = rest.split_at_mut(done);
    let (stream, _) = stream.split_at_mut(end - done);
    let none: &[u8] = &[];
    proof! {
        assert(0int % 136 == 0 && 0int % 168 == 0);
    }
    mul_sa(
        engine, set, generator, product, s, scratch, b, stream, a, none,
    );
    proof_decl! {
        let ghost n = params(set).n;
        let ghost whole = old(rest)@.take(done as int) + squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
        let ghost raw = whole.take(16 * n as int);
        let ghost matrix = entries(set, generator.seed@);
    }
    proof! {
        assert(rest@ =~= old(rest)@.take(done as int) + stream@ + old(rest)@.skip(end as int));
        lemma_filled(rate(set), old(rest)@, rest@, done as int, end as int, old(b)@, b@, stream@);
        lemma_samples_of(cdf@, raw);
    }
    if let Form::X86 { .. } = engine.form {
        let r = tail::finish(engine, set, c1, 0, product, cdf, b, rest, end, a);
        proof! {
            let sum = rest@.take(16 * n as int);
            lemma_sums_sa(n, matrix, s@, product@, samples_of(cdf@, raw), sum);
            lemma_sizes(set);
            lemma_packed_all(params(set), sum, c1@, 0, 8, n);
            assert(c1@.skip(0) =~= c1@);
        }
        return r;
    }
    proof! {
        assert(rest@ =~= whole);
    }
    let (e, _) = rest.split_at_mut(set.wide_len());
    proof! {
        assert(e@ =~= raw);
    }
    kernel::sample(e, cdf);
    proof! {
        lemma_samples_unique(cdf@, raw, e@);
        lemma_sizes(set);
    }
    proof_with! { Ghost(generator.seed@), Ghost(s@) }
    add_sa(engine.form, set, e, product);
    proof_with! { Ghost(8), Ghost(n) }
    codec::pack(set, c1, e);
    proof! {
        assert(rest@.take(16 * n as int) =~= e@);
        assert(rest@.skip(16 * n as int) =~= whole.skip(16 * n as int));
    }
    0
}
