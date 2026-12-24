//! The aarch64 products with the `A` of AES, a tile of 8 by 8 entries at a time. Each step also
//! permutes the Keccak state that squeezes noise and the one that absorbs the public key or the
//! ciphertext, while they have work.

use super::buf::Lanes;
use super::codec;
use super::hash;
use super::hash::Engine;
use super::kernel;
use super::kernel::Layout;
use super::kernel::Runs;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::sponge::*;
#[cfg(verus_keep_ghost)]
use super::math::tiles::*;
#[cfg(verus_keep_ghost)]
use super::math::words::*;
use super::params::ParamSet;
use super::params::SEED_A_LEN;
use super::params::SMALL_LEN;
#[cfg(verus_keep_ghost)]
use super::spec::codec::pack;
#[cfg(verus_keep_ghost)]
use super::spec::kem::pk_len;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
#[cfg(verus_keep_ghost)]
use super::spec::params;
#[cfg(verus_keep_ghost)]
use crate::sha3::group;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The first state of `pair` if `first`, and the second if `second`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@ == old(pair)@.subrange(if first { 0int } else { 25 }, if second { 50int } else { 25 }),
        final(pair)@ =~= old(pair)@.subrange(0, if first { 0int } else { 25 }) + final(r)@
            + old(pair)@.subrange(if second { 50int } else { 25 }, 50),
))]
#[inline(always)]
fn working(pair: &mut [u64; 50], first: bool, second: bool) -> &mut [u64] {
    let (front, _) = pair.split_at_mut(if second { 50 } else { 25 });
    let (_, r) = front.split_at_mut(if first { 0 } else { 25 });
    r
}

/// Copies the states `x` and `y` to `pair`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        group(final(pair)@, 0) == x@,
        group(final(pair)@, 1) == y@,
))]
#[inline(always)]
fn join(pair: &mut [u64; 50], x: &[u64; 25], y: &[u64; 25]) {
    let (first, second) = pair.split_at_mut(25);
    first.copy_from_slice(x);
    second.copy_from_slice(y);
    proof! {
        assert(group(pair@, 0) =~= x@);
        assert(group(pair@, 1) =~= y@);
    }
}

/// Adds the block of `input` at `read` to the second state.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        read + rate <= input@.len(),
    ensures
        group(final(pair)@, 0) == group(old(pair)@, 0),
        group(final(pair)@, 1) == xor_block(group(old(pair)@, 1), input@.subrange(read as int, read + rate)),
))]
#[inline(always)]
fn take_block(pair: &mut [u64; 50], input: &[u8], read: usize, rate: usize) {
    let (_, block) = input.split_at(read);
    let (block, _) = block.split_at(rate);
    let (_, y) = pair.split_at_mut(25);
    proof! {
        assert(block@ =~= input@.subrange(read as int, read + rate));
        assert(y@ =~= group(old(pair)@, 1));
    }
    hash::add_whole_block(y, block);
    proof! {
        assert(group(pair@, 0) =~= group(old(pair)@, 0));
        assert(group(pair@, 1) =~= y@);
    }
}

/// Writes the block of the first state to `stream` at `written`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        written + rate <= old(stream)@.len(),
    ensures
        final(stream)@ == old(stream)@.take(written as int) + state_bytes(group(pair@, 0), rate as nat) + old(stream)@.skip(written + rate),
))]
#[inline(always)]
fn give_block(pair: &[u64; 50], stream: &mut [u8], written: usize, rate: usize) {
    let (_, block) = stream.split_at_mut(written);
    let (block, _) = block.split_at_mut(rate);
    let (x, _) = pair.split_at(25);
    hash::store_whole_block(x, block);
    proof! {
        assert(x@ =~= group(pair@, 0));
        assert(stream@ =~= old(stream)@.take(written as int) + block@ + old(stream)@.skip(written + rate));
    }
}

/// The tile of `S A` at column `first`, and the permutations of the states that have work.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        old(table)@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, old(table)@, s, n as nat),
        holds_terms(layout@, old(table)@, rk@, false, n as nat),
        old(out)@.len() == 16 * n,
        first % 8 == 0,
        first < n,
        tiles_below(n as nat, aes_matrix(rk@), s, old(out)@, first as int),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(table)@.len() == old(table)@.len(),
        holds_operand(layout@, final(table)@, s, n as nat),
        holds_terms(layout@, final(table)@, rk@, false, n as nat),
        tiles_below(n as nat, aes_matrix(rk@), s, final(out)@, first + 8),
        group(final(pair)@, 0) == if squeezing { keccak_p(group(old(pair)@, 0)) } else { group(old(pair)@, 0) },
        group(final(pair)@, 1) == if absorbing { keccak_p(group(old(pair)@, 1)) } else { group(old(pair)@, 1) },
))]
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
fn sa_step(
    layout: Runs<Layout>,
    out: &mut [u8],
    table: &mut [u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    pair: &mut [u64; 50],
    squeezing: bool,
    absorbing: bool,
) {
    let (_, tile) = out.split_at_mut(16 * first);
    let (tile, _) = tile.split_at_mut(SMALL_LEN);
    let states = working(pair, squeezing, absorbing);
    proof_with! { Ghost(s) }
    kernel::sa_tile(layout, tile, table, rk, n, first, states);
    proof! {
        lemma_pair(old(pair)@, states@, pair@, squeezing, absorbing);
        assert(out@ =~= old(out)@.take(16 * first) + tile@ + old(out)@.skip(16 * first + 128));
        lemma_tiles_next(n as nat, aes_matrix(rk@), s, old(out)@, out@, first as int, tile@);
    }
}

/// The eight rows of `A S` from `first` on, and the permutations of the states that have work.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(s): Ghost<Seq<u8>>
    requires
        valid_n(n as nat),
        table@.len() == 32 * n + 256,
        s.len() == 16 * n,
        all_small(s),
        holds_operand(layout@, table@, s, n as nat),
        holds_terms(layout@, table@, rk@, true, n as nat),
        old(tile)@.len() == 128,
        first + 8 <= n,
    ensures
        final(tile)@.len() == 128,
        is_as(n as nat, aes_matrix(rk@), first as int, 8, s, final(tile)@),
        group(final(pair)@, 0) == if squeezing { keccak_p(group(old(pair)@, 0)) } else { group(old(pair)@, 0) },
        group(final(pair)@, 1) == if absorbing { keccak_p(group(old(pair)@, 1)) } else { group(old(pair)@, 1) },
))]
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
fn as_step(
    layout: Runs<Layout>,
    tile: &mut [u8],
    table: &[u8],
    rk: &[u8; 176],
    n: usize,
    first: usize,
    pair: &mut [u64; 50],
    squeezing: bool,
    absorbing: bool,
) {
    match layout.get() {
        Layout::Mla => {
            let states = working(pair, squeezing, absorbing);
            proof_with! { Ghost(s) }
            kernel::as_tile(layout, tile, table, rk, n, first, states);
            proof! {
                lemma_pair(old(pair)@, states@, pair@, squeezing, absorbing);
            }
        }
        Layout::Dot => {
            let (upper, lower) = tile.split_at_mut(64);
            let states = working(pair, squeezing, false);
            proof_with! { Ghost(s) }
            kernel::as_tile(layout, upper, table, rk, n, first, states);
            proof_decl! {
                let ghost between = pair@;
            }
            proof! {
                lemma_pair(old(pair)@, states@, between, squeezing, false);
            }
            let states = working(pair, false, absorbing);
            proof_with! { Ghost(s) }
            kernel::as_tile(layout, lower, table, rk, n, first + 4, states);
            proof! {
                lemma_pair(between, states@, pair@, false, absorbing);
                lemma_halves(n as nat, aes_matrix(rk@), first as int, s, upper@, lower@);
                assert(tile@ =~= upper@ + lower@);
            }
        }
    }
}

/// Replaces the noise `rows` of the eight rows from `first` on by its samples plus `tile`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(n): Ghost<nat>, Ghost(raw): Ghost<Seq<u8>>, Ghost(first): Ghost<int>
    requires
        0 <= first,
        first + 8 <= n,
        16 * n <= raw.len(),
        tile@.len() == 128,
        old(rows)@ == raw.subrange(16 * first, 16 * first + 128),
        forall|i: int| 0 <= i < 12 ==> #[trigger] word(cdf@, i) <= 32767,
    ensures
        final(rows)@.len() == 128,
        forall|i: int| 0 <= i < 64 ==> #[trigger] word(final(rows)@, i)
            == (word(samples_of(cdf@, raw.take(16 * n as int)), 8 * first + i) + word(tile@, i)) % 0x1_0000,
))]
#[inline(always)]
fn add_noise(rows: &mut [u8], tile: &[u8], cdf: &[u8; 24]) {
    kernel::sample(rows, cdf);
    proof! {
        lemma_noise_rows(n, cdf@, raw, first, rows@);
    }
    codec::add_words(rows, tile);
}

/// Packs eight rows into `pk` at `filled`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(before): Ghost<Seq<u8>>, Ghost(after): Ghost<Seq<u8>>, Ghost(first): Ghost<int>
    requires
        0 <= first,
        first + 8 <= params(set).n,
        old(pk)@.len() == pk_len(params(set)),
        filled == 16 + if params(set).log_q == 15 { 15 * first } else { 16 * first },
        16 * first + 128 <= before.len(),
        rows@.len() == 128,
        after == before.take(16 * first) + rows@ + before.skip(16 * first + 128),
        packed_below(params(set), before, old(pk)@, first),
    ensures
        final(pk)@.len() == old(pk)@.len(),
        final(pk)@.take(filled as int) == old(pk)@.take(filled as int),
        packed_below(params(set), after, final(pk)@, first + 8),
))]
#[inline(always)]
fn pack_rows(set: ParamSet, pk: &mut [u8], filled: usize, rows: &[u8]) {
    proof! {
        lemma_params(set);
        lemma_sizes(set);
    }
    let (_, out) = pk.split_at_mut(filled);
    let (out, _) = out.split_at_mut(set.c2_len());
    proof_with! { Ghost(8), Ghost(8) }
    codec::pack(set, out, rows);
    proof! {
        let at = 16 * first;
        assert(pk@ =~= old(pk)@.take(filled as int) + out@ + old(pk)@.skip(filled + out@.len()));
        assert(pk@.take(filled as int) =~= old(pk)@.take(filled as int));
        assert(after.take(at) =~= before.take(at));
        assert(after.subrange(at, at + 128) =~= rows@);
        lemma_packed_next(params(set), before, after, old(pk)@, pk@, first, filled as int, out@);
    }
}

/// Samples the noise of the eight rows from `first` on, adds `tile` and packs the sum at `filled`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(rk): Ghost<Seq<u8>>, Ghost(st): Ghost<Seq<u8>>, Ghost(raw): Ghost<Seq<u8>>, Ghost(written): Ghost<int>
    requires
        first + 8 <= params(set).n,
        first % 8 == 0,
        old(pk)@.len() == pk_len(params(set)),
        filled == 16 + if params(set).log_q == 15 { 15 * first } else { 16 * first },
        is_table(set, cdf@),
        tile@.len() == 128,
        16 * params(set).n <= old(rest)@.len() <= 0x1_0000,
        raw.len() == old(rest)@.len(),
        16 * first + 128 <= written <= raw.len(),
        agree(old(rest)@, raw, 16 * first, written),
        is_as(params(set).n, aes_matrix(rk), first as int, 8, st, tile@),
        rows_below(params(set).n, aes_matrix(rk), st, samples_of(cdf@, raw.take(16 * params(set).n as int)), old(rest)@, first as int),
        packed_below(params(set), old(rest)@, old(pk)@, first as int),
    ensures
        final(rest)@.len() == old(rest)@.len(),
        final(pk)@.len() == old(pk)@.len(),
        final(pk)@.take(filled as int) == old(pk)@.take(filled as int),
        agree(final(rest)@, raw, 16 * first + 128, written),
        rows_below(params(set).n, aes_matrix(rk), st, samples_of(cdf@, raw.take(16 * params(set).n as int)), final(rest)@, first + 8),
        packed_below(params(set), final(rest)@, final(pk)@, first + 8),
))]
#[inline(always)]
fn finish_rows(
    set: ParamSet,
    pk: &mut [u8],
    filled: usize,
    rest: &mut [u8],
    first: usize,
    tile: &[u8],
    cdf: &[u8; 24],
) {
    let (_, rows) = rest.split_at_mut(16 * first);
    let (rows, _) = rows.split_at_mut(SMALL_LEN);
    proof_decl! {
        let ghost (n, at) = (params(set).n, 16 * first);
    }
    proof! {
        lemma_agree_part(old(rest)@, raw, at, written, at + 128);
        assert(rows@ =~= old(rest)@.subrange(at, at + 128));
    }
    proof_with! { Ghost(n), Ghost(raw), Ghost(first as int) }
    add_noise(rows, tile, cdf);
    proof_decl! {
        let ghost after = old(rest)@.take(at) + rows@ + old(rest)@.skip(at + 128);
    }
    proof_with! { Ghost(old(rest)@), Ghost(after), Ghost(first as int) }
    pack_rows(set, pk, filled, rows);
    proof! {
        let e = samples_of(cdf@, raw.take(16 * n as int));
        assert(rest@ =~= after);
        lemma_agree_skip(old(rest)@, after, raw, at, written, rows@);
        lemma_rows_next(n, aes_matrix(rk), st, e, old(rest)@, after, first as int, tile@, rows@);
    }
}

/// `out := S A` in tiles, `stream :=` the output of `b`, and `a` absorbs `input`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out)@.len() == 16 * params(set).n,
        s@.len() == 16 * params(set).n,
        all_small(s@),
        old(table)@.len() == 32 * params(set).n + 256,
        old(stream)@.len() as int % rate(set) as int == 0,
        old(stream)@.len() <= 0x1_0000,
        input@.len() as int % rate(set) as int == 0,
        input@.len() <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(table)@.len() == old(table)@.len(),
        is_sa(true, params(set).n, aes_matrix(rk@), s@, final(out)@),
        holds_operand(layout@, final(table)@, s@, params(set).n),
        final(stream)@.len() == old(stream)@.len(),
        final(stream)@ == squeezed(old(b)@, rate(set), old(stream)@.len()),
        final(a)@ == absorb_blocks(old(a)@, input@, rate(set)),
))]
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
pub(crate) fn mul_sa(
    engine: Engine,
    layout: Runs<Layout>,
    set: ParamSet,
    out: &mut [u8],
    s: &[u8],
    rk: &[u8; 176],
    table: &mut [u8],
    b: &mut [u64; 25],
    stream: &mut [u8],
    a: &mut [u64; 25],
    input: &[u8],
) {
    let (n, rate) = (set.n(), set.rate());
    kernel::prepare(layout, table, s, rk, n, false);
    let mut pair = Lanes::<50>::zeroed();
    join(&mut pair.a, b, a);
    let (mut written, mut read) = (0, 0);
    let mut first = 0;
    proof_decl! {
        let ghost r = rate as nat;
        let ghost want = squeezed(old(b)@, r, old(stream)@.len());
    }
    proof! {
        lemma_given_start(old(b)@, r);
        lemma_taken_start(old(a)@, r, input@);
        lemma_tiles_ends(n as nat, aes_matrix(rk@), s@, out@);
        lemma_squeezed_len(old(b)@, r, old(stream)@.len());
        lemma_agree_empty(stream@, want, 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid_n(n as nat),
            rate == 136 || rate == 168,
            r == rate,
            first % 8 == 0,
            first <= n,
            out@.len() == 16 * n,
            s@.len() == 16 * n,
            all_small(s@),
            table@.len() == 32 * n + 256,
            holds_operand(layout@, table@, s@, n as nat),
            holds_terms(layout@, table@, rk@, false, n as nat),
            tiles_below(n as nat, aes_matrix(rk@), s@, out@, first as int),
            stream@.len() == old(stream)@.len(),
            stream@.len() <= 0x1_0000,
            stream@.len() as int % r as int == 0,
            want == squeezed(old(b)@, r, stream@.len()),
            want.len() == stream@.len(),
            written <= stream@.len(),
            has_given(old(b)@, r, written as int, group(pair.a@, 0)),
            agree(stream@, want, 0, written as int),
            input@.len() <= 0x1_0000,
            input@.len() as int % r as int == 0,
            has_taken(old(a)@, r, input@, read as int, group(pair.a@, 1)),
        decreases n - first,
    ))]
    while first < n {
        let (squeezing, absorbing) = (written < stream.len(), read < input.len());
        proof_decl! {
            let ghost (x, y) = (group(pair.a@, 0), group(pair.a@, 1));
            let ghost before = stream@;
        }
        if absorbing {
            proof! {
                lemma_taken(old(a)@, r, input@, read as int, y);
                lemma_room(read as int, input@.len() as int, r as int);
                lemma_taken_next(old(a)@, r, input@, read as int, y);
            }
            take_block(&mut pair.a, input, read, rate);
            read += rate;
        }
        proof_with! { Ghost(s@) }
        sa_step(
            layout,
            out,
            table,
            rk,
            n,
            first,
            &mut pair.a,
            squeezing,
            absorbing,
        );
        if squeezing {
            proof! {
                lemma_given_next(old(b)@, r, written as int, x, stream@.len());
            }
            give_block(&pair.a, stream, written, rate);
            proof! {
                lemma_agree_next(before, stream@, want, 0, written as int, state_bytes(keccak_p(x), r));
            }
            written += rate;
        }
        first += 8;
    }
    let (x, y) = pair.a.split_at(25);
    b.copy_from_slice(x);
    a.copy_from_slice(y);
    proof_decl! {
        let ghost (begun, paused, fed) = (stream@, b@, a@);
    }
    proof! {
        assert(paused =~= group(pair.a@, 0));
        assert(fed =~= group(pair.a@, 1));
        lemma_given(old(b)@, r, written as int, paused);
        lemma_taken(old(a)@, r, input@, read as int, fed);
        lemma_room(written as int, begun.len() as int, r as int);
        lemma_room(read as int, input@.len() as int, r as int);
        lemma_tiles_ends(n as nat, aes_matrix(rk@), s@, out@);
    }
    let (_, left) = stream.split_at_mut(written);
    hash::squeeze(engine, b, rate, left);
    let (_, unread) = input.split_at(read);
    hash::absorb(engine, a, rate, unread);
    proof! {
        assert(stream@ =~= begun.take(written as int) + left@);
        lemma_given_rest(old(b)@, r, written as int, paused, begun, left@);
        lemma_absorb_blocks_append(old(a)@, input@.take(read as int), unread@, r);
        assert(input@.take(read as int) + unread@ =~= input@);
    }
}

/// `super::product::public_matrix`, eight rows at a time: the noise of the rows is squeezed ahead
/// of them, and the packed rows are absorbed behind them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(pk)@.len() == pk_len(params(set)),
        st@.len() == 16 * params(set).n,
        all_small(st@),
        is_table(set, cdf@),
        old(table)@.len() == 32 * params(set).n + 256,
        old(tile)@.len() == 128,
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
            aes_matrix(rk@),
            st@,
            samples_of(cdf@, (old(rest)@.take(done as int) + squeezed(b@, rate(set), (old(rest)@.len() - done) as nat)).take(16 * params(set).n as int)),
            final(rest)@.take(16 * params(set).n as int),
        ),
        final(pk)@.skip(16) == pack(params(set), mat(params(set), final(rest)@.take(16 * params(set).n as int), params(set).n, 8), params(set).n, 8),
        r <= final(pk)@.len(),
        r as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(pk)@.take(r as int), rate(set)),
))]
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "a product and two sponges")]
pub(crate) fn public_matrix(
    layout: Runs<Layout>,
    set: ParamSet,
    pk: &mut [u8],
    st: &[u8],
    rk: &[u8; 176],
    cdf: &[u8; 24],
    table: &mut [u8],
    tile: &mut [u8],
    b: &[u64; 25],
    rest: &mut [u8],
    done: usize,
    a: &mut [u64; 25],
) -> usize {
    let (n, rate, packed) = (set.n(), set.rate(), set.c2_len());
    kernel::prepare(layout, table, st, rk, n, true);
    let mut pair = Lanes::<50>::zeroed();
    join(&mut pair.a, b, a);
    let (mut written, mut read, mut filled) = (done, 0, SEED_A_LEN);
    let mut first = 0;
    proof_decl! {
        let ghost r = rate as nat;
        let ghost p = params(set);
        let ghost total = (old(rest)@.len() - done) as nat;
        let ghost raw = old(rest)@.take(done as int) + squeezed(b@, r, total);
        let ghost e = samples_of(cdf@, raw.take(16 * n as int));
    }
    proof! {
        lemma_params(set);
        lemma_sizes(set);
        lemma_given_start(b@, r);
        lemma_taken_start(zero_lanes(), r, pk@);
        lemma_squeezed_len(b@, r, total);
        lemma_rows_ends(n as nat, aes_matrix(rk@), st@, e, rest@);
        lemma_packed_ends(p, rest@, pk@);
        lemma_agree_front(rest@, squeezed(b@, r, total), done as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p == params(set),
            n == p.n,
            valid_n(n as nat),
            rate == 136 || rate == 168,
            r == rate,
            packed == 8 * p.log_q,
            p.log_q == 15 || p.log_q == 16,
            first % 8 == 0,
            first <= n,
            st@.len() == 16 * n,
            all_small(st@),
            is_table(set, cdf@),
            table@.len() == 32 * n + 256,
            holds_operand(layout@, table@, st@, n as nat),
            holds_terms(layout@, table@, rk@, true, n as nat),
            tile@.len() == 128,
            rest@.len() == old(rest)@.len(),
            16 * n <= rest@.len() <= 0x1_0000,
            total == rest@.len() - done,
            total as int % r as int == 0,
            squeezed(b@, r, total).len() == total,
            raw == old(rest)@.take(done as int) + squeezed(b@, r, total),
            e == samples_of(cdf@, raw.take(16 * n as int)),
            done <= written <= rest@.len(),
            16 * first <= written,
            has_given(b@, r, written - done, group(pair.a@, 0)),
            agree(rest@, raw, 16 * first, written as int),
            rows_below(n as nat, aes_matrix(rk@), st@, e, rest@, first as int),
            pk@.len() == pk_len(p),
            pk@.len() == 16 + if p.log_q == 15 { 15 * n } else { 16 * n },
            pk@.take(16) == old(pk)@.take(16),
            filled == 16 + if p.log_q == 15 { 15 * first } else { 16 * first },
            read <= filled,
            has_taken(zero_lanes(), r, pk@, read as int, group(pair.a@, 1)),
            packed_below(p, rest@, pk@, first as int),
        decreases n - first,
    ))]
    while first < n {
        let (squeezing, absorbing) = (written < rest.len(), read + rate <= filled);
        proof_decl! {
            let ghost (x, y) = (group(pair.a@, 0), group(pair.a@, 1));
            let ghost (before, key) = (rest@, pk@);
        }
        if absorbing {
            proof! {
                lemma_taken_next(zero_lanes(), r, pk@, read as int, y);
            }
            take_block(&mut pair.a, pk, read, rate);
            read += rate;
        }
        proof_with! { Ghost(st@) }
        as_step(
            layout,
            tile,
            table,
            rk,
            n,
            first,
            &mut pair.a,
            squeezing,
            absorbing,
        );
        if squeezing {
            proof! {
                lemma_given_next(b@, r, written - done, x, total);
            }
            give_block(&pair.a, rest, written, rate);
            proof! {
                let block = state_bytes(keccak_p(x), r);
                assert(block =~= raw.subrange(written as int, written + r));
                lemma_agree_next(before, rest@, raw, 16 * first, written as int, block);
                assert(rest@.take(16 * first) =~= before.take(16 * first));
                lemma_rows_same(n as nat, aes_matrix(rk@), st@, e, before, rest@, first as int);
                lemma_packed_same(p, before, rest@, pk@, first as int);
            }
            written += rate;
        }
        // A block is longer than the 128 bytes that eight rows take, so the noise stays ahead.
        proof_with! { Ghost(rk@), Ghost(st@), Ghost(raw), Ghost(written as int) }
        finish_rows(set, pk, filled, rest, first, tile, cdf);
        proof! {
            lemma_taken_same(zero_lanes(), r, key, pk@, read as int, filled as int, group(pair.a@, 1));
            assert(pk@.take(16) =~= pk@.take(filled as int).take(16));
            assert(key.take(16) =~= key.take(filled as int).take(16));
        }
        filled += packed;
        first += 8;
    }
    let (_, y) = pair.a.split_at(25);
    a.copy_from_slice(y);
    proof! {
        assert(a@ =~= group(pair.a@, 1));
        lemma_taken(zero_lanes(), r, pk@, read as int, a@);
        lemma_rows_ends(n as nat, aes_matrix(rk@), st@, e, rest@);
        lemma_packed_ends(p, rest@, pk@);
    }
    read
}
