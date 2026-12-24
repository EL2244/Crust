//! What follows the product with `A` in key generation and encapsulation: the noise is added and
//! the sum is packed. Where `kernel::sponge2` runs, the caller may leave noise to squeeze, which is
//! done while the packed part is absorbed.

use super::codec;
use super::hash;
use super::hash::Engine;
use super::kernel;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::sponge::*;
#[cfg(verus_keep_ghost)]
use super::math::tail::*;
#[cfg(verus_keep_ghost)]
use super::math::tiles::*;
#[cfg(verus_keep_ghost)]
use super::math::words::*;
use super::params::Level;
use super::params::ParamSet;
#[cfg(verus_keep_ghost)]
use super::spec::kem::packed_len;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
#[cfg(verus_keep_ghost)]
use super::spec::params;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_multiples_basic;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Blocks that are squeezed alone when nothing is ready to absorb.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const AHEAD: usize = 8;

/// Bytes that `groups` groups of eight entries pack to.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        groups <= 1344,
    ensures
        r == packed_width(params(set), groups as int),
))]
const fn width(set: ParamSet, groups: usize) -> usize {
    match set.level {
        Level::N640 => 15 * groups,
        Level::N976 | Level::N1344 => 16 * groups,
    }
}

/// Samples the noise of groups `from .. to` in `rest` and adds the product.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(set): Ghost<ParamSet>, Ghost(raw): Ghost<Seq<u8>>, Ghost(written): Ghost<int>
    requires
        from < to <= params(set).n,
        from % 8 == 0,
        to % 8 == 0,
        is_table(set, cdf@),
        product@.len() == 16 * params(set).n,
        16 * params(set).n <= raw.len(),
        raw.len() == old(rest)@.len(),
        16 * to <= written <= raw.len(),
        agree(old(rest)@, raw, 16 * from, written),
        sums_below(samples_of(cdf@, raw.take(16 * params(set).n as int)), product@, old(rest)@, 8 * from),
    ensures
        final(rest)@.len() == old(rest)@.len(),
        final(rest)@.take(16 * from) == old(rest)@.take(16 * from),
        agree(final(rest)@, raw, 16 * to, written),
        sums_below(samples_of(cdf@, raw.take(16 * params(set).n as int)), product@, final(rest)@, 8 * to),
))]
#[inline]
fn add_noise(rest: &mut [u8], product: &[u8], cdf: &[u8; 24], from: usize, to: usize) {
    let (_, part) = rest.split_at_mut(16 * from);
    let (part, _) = part.split_at_mut(16 * (to - from));
    let (_, term) = product.split_at(16 * from);
    let (term, _) = term.split_at(16 * (to - from));
    proof_decl! {
        let ghost (lo, hi) = (16 * from as int, 16 * to as int);
        let ghost front = raw.take(16 * params(set).n as int);
    }
    proof! {
        lemma_agree_part(old(rest)@, raw, lo, written, hi);
        assert(part@ =~= old(rest)@.subrange(lo, hi));
        assert(raw.subrange(lo, hi) =~= front.subrange(lo, hi));
        assert(term@ =~= product@.subrange(lo, hi));
    }
    kernel::sample(part, cdf);
    proof_decl! {
        let ghost sampled = part@;
    }
    codec::add_words(part, term);
    proof! {
        assert(sums_below(sampled, term@, part@, 8 * (to - from))) by {
            reveal(sums_below);
        }
        assert(rest@ =~= old(rest)@.take(lo) + part@ + old(rest)@.skip(hi));
        assert(rest@.take(lo) =~= old(rest)@.take(lo));
        assert(rest@.subrange(lo, hi) =~= part@);
        lemma_agree_skip(old(rest)@, rest@, raw, lo, written, part@);
        lemma_sums_same(samples_of(cdf@, front), product@, old(rest)@, rest@, from as int);
        lemma_sums_more(cdf@, front, product@, rest@, from as int, to as int, sampled);
    }
}

/// Packs groups `from .. to` of `words`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        from < to <= params(set).n,
        from % 8 == 0,
        to % 8 == 0,
        offset <= 16,
        old(message)@.len() == offset + packed_width(params(set), params(set).n as int),
        16 * params(set).n <= words@.len(),
        packed_upto(params(set), words@, old(message)@, offset as int, from as int),
    ensures
        final(message)@.len() == old(message)@.len(),
        final(message)@.take(offset + packed_width(params(set), from as int)) == old(message)@.take(offset + packed_width(params(set), from as int)),
        packed_upto(params(set), words@, final(message)@, offset as int, to as int),
))]
#[inline]
fn pack_part(
    set: ParamSet,
    message: &mut [u8],
    offset: usize,
    words: &[u8],
    from: usize,
    to: usize,
) {
    let (_, part) = words.split_at(16 * from);
    let (part, _) = part.split_at(16 * (to - from));
    let (_, out) = message.split_at_mut(offset + width(set, from));
    let (out, _) = out.split_at_mut(width(set, to - from));
    proof_decl! {
        let ghost m = (to - from) as nat;
        let ghost p = params(set);
    }
    proof! {
        lemma_part_len(p, 8, m);
    }
    proof_with! { Ghost(8), Ghost(m) }
    codec::pack(set, out, part);
    proof! {
        let (lo, hi) = (offset + packed_width(p, from as int), offset + packed_width(p, to as int));
        assert(part@ =~= words@.subrange(16 * from as int, 16 * to as int));
        assert(message@ =~= old(message)@.take(lo) + out@ + old(message)@.skip(hi));
        assert(message@.take(lo) =~= old(message)@.take(lo));
        lemma_packed_more(p, words@, old(message)@, message@, offset as int, from as int, to as int, out@);
    }
}

/// How many of the `left` bytes to squeeze next, and whether to absorb as many `packed` ones.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        rate == 136 || rate == 168,
        0 < left <= 0x1_0000,
        left as int % rate as int == 0,
        packed <= 0x1_0000,
    ensures
        0 < r.0 <= left,
        r.0 as int % rate as int == 0,
        r.1 ==> r.0 <= packed,
))]
#[inline]
const fn plan(rate: usize, left: usize, packed: usize) -> (usize, bool) {
    proof! {
        lemma_mod_range(packed as int, rate as int);
        lemma_mod_multiples_basic(AHEAD as int, rate as int);
    }
    let ready = hash::blocks_in(packed, rate) * rate;
    let wanted = if ready == 0 { AHEAD * rate } else { ready };
    (if left < wanted { left } else { wanted }, ready != 0)
}

/// Squeezes some blocks into `rest` at `written`, and absorbs as many of `message` at `read` if it
/// has a whole block below `filled`. Returns the new positions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(start): Ghost<Seq<u64>>, Ghost(done): Ghost<int>
    requires
        0 <= done <= written < old(rest)@.len() <= 0x1_0000,
        (old(rest)@.len() - done) % rate(set) as int == 0,
        read <= filled <= message@.len() <= 0x1_0000,
        has_given(start, rate(set), written - done, old(b)@),
        has_taken(zero_lanes(), rate(set), message@, read as int, old(a)@),
    ensures
        written < r.0 <= old(rest)@.len(),
        r.1 <= filled,
        final(rest)@ == old(rest)@.take(written as int)
            + squeezed(start, rate(set), (old(rest)@.len() - done) as nat).subrange(written - done, r.0 - done)
            + old(rest)@.skip(r.0 as int),
        has_given(start, rate(set), r.0 - done, final(b)@),
        has_taken(zero_lanes(), rate(set), message@, r.1 as int, final(a)@),
))]
#[inline]
#[expect(clippy::too_many_arguments, reason = "two sponges")]
fn step(
    engine: Engine,
    set: ParamSet,
    b: &mut [u64; 25],
    rest: &mut [u8],
    written: usize,
    a: &mut [u64; 25],
    message: &[u8],
    read: usize,
    filled: usize,
) -> (usize, usize) {
    let rate = set.rate();
    proof_decl! {
        let ghost total = old(rest)@.len() - done;
    }
    proof! {
        assert((total - (written - done)) % rate as int == 0) by {
            lemma_given(start, rate as nat, written - done, b@);
            lemma_whole_difference(total, written - done, rate as int);
        }
    }
    let (len, absorbing) = plan(rate, rest.len() - written, filled - read);
    proof! {
        lemma_given_more(start, rate as nat, (written - done) as nat, b@, len as nat, total as nat);
    }
    let (_, out) = rest.split_at_mut(written);
    let (out, _) = out.split_at_mut(len);
    let absorbed = if absorbing {
        let (_, input) = message.split_at(read);
        let (input, _) = input.split_at(len);
        proof! {
            assert(input@ =~= message@.subrange(read as int, read + len));
            lemma_taken_more(zero_lanes(), rate as nat, message@, read as int, a@, len as nat);
        }
        hash::absorb_and_squeeze(engine, rate, a, input, b, out);
        len
    } else {
        hash::squeeze(engine, b, rate, out);
        0
    };
    proof! {
        assert(rest@ =~= old(rest)@.take(written as int) + out@ + old(rest)@.skip(written + len));
    }
    (written + len, read + absorbed)
}

/// The noise is the first `done` bytes of `rest` and then the output of `b`. Writes it to `rest`,
/// turns its first matrix into the samples plus `product`, and packs that into `message` from
/// `offset` on. Returns how many bytes of `message` the state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        offset <= 16,
        old(message)@.len() == offset + packed_len(params(set)),
        product@.len() == 16 * params(set).n,
        is_table(set, cdf@),
        16 * params(set).n <= old(rest)@.len() <= 0x1_0000,
        done <= old(rest)@.len(),
        (old(rest)@.len() - done) % rate(set) as int == 0,
        old(a)@ == zero_lanes(),
    ensures
        final(message)@.len() == old(message)@.len(),
        final(rest)@.len() == old(rest)@.len(),
        final(message)@.take(offset as int) == old(message)@.take(offset as int),
        ({
            let raw = old(rest)@.take(done as int) + squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
            let wide = 16 * params(set).n as int;
            &&& sums_below(samples_of(cdf@, raw.take(wide)), product@, final(rest)@.take(wide), 8 * params(set).n as int)
            &&& packed_upto(params(set), final(rest)@.take(wide), final(message)@, offset as int, params(set).n as int)
            &&& final(rest)@.skip(wide) == raw.skip(wide)
        }),
        r <= final(message)@.len(),
        r as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(message)@.take(r as int), rate(set)),
))]
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "a sum and two sponges")]
pub(crate) fn finish(
    engine: Engine,
    set: ParamSet,
    message: &mut [u8],
    offset: usize,
    product: &[u8],
    cdf: &[u8; 24],
    b: &mut [u64; 25],
    rest: &mut [u8],
    done: usize,
    a: &mut [u64; 25],
) -> usize {
    let n = set.n();
    let (mut written, mut groups, mut read) = (done, 0, 0);
    proof_decl! {
        let ghost p = params(set);
        let ghost output = squeezed(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
        let ghost raw = old(rest)@.take(done as int) + output;
        let ghost e = samples_of(cdf@, raw.take(16 * n as int));
    }
    proof! {
        lemma_params(set);
        lemma_squeezed_len(old(b)@, rate(set), (old(rest)@.len() - done) as nat);
        lemma_given_start(b@, rate(set));
        lemma_taken_start(zero_lanes(), rate(set), message@);
        lemma_agree_front(rest@, output, done as int);
        lemma_tail_start(p, e, product@, rest@, message@, offset as int);
        match set.level {
            Level::N640 => { assert(p.log_q == 15 && n == 640 && packed_len(p) == 9600); },
            Level::N976 => { assert(p.log_q == 16 && n == 976 && packed_len(p) == 15616); },
            Level::N1344 => { assert(p.log_q == 16 && n == 1344 && packed_len(p) == 21504); },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == p.n,
            p == params(set),
            offset <= 16,
            message@.len() == offset + packed_width(p, n as int),
            message@.take(offset as int) == old(message)@.take(offset as int),
            product@.len() == 16 * n,
            is_table(set, cdf@),
            16 * n <= rest@.len() <= 0x1_0000,
            rest@.len() == old(rest)@.len(),
            (rest@.len() - done) % rate(set) as int == 0,
            output == squeezed(old(b)@, rate(set), (rest@.len() - done) as nat),
            output.len() == rest@.len() - done,
            raw == old(rest)@.take(done as int) + output,
            e == samples_of(cdf@, raw.take(16 * n as int)),
            done <= written <= rest@.len(),
            groups <= n,
            groups % 8 == 0,
            16 * groups <= written,
            read <= offset + packed_width(p, groups as int),
            has_given(old(b)@, rate(set), written - done, b@),
            has_taken(zero_lanes(), rate(set), message@, read as int, a@),
            agree(rest@, raw, 16 * groups, written as int),
            sums_below(e, product@, rest@, 8 * groups),
            packed_upto(p, rest@, message@, offset as int, groups as int),
        decreases rest@.len() - written, n - groups,
    ))]
    while written < rest.len() || groups < n {
        let whole = written / 128 * 8;
        let to = if whole < n { whole } else { n };
        proof_decl! {
            let ghost (words, bytes) = (rest@, message@);
        }
        if groups < to {
            proof_with! { Ghost(set), Ghost(raw), Ghost(written as int) }
            add_noise(rest, product, cdf, groups, to);
            proof! {
                lemma_packed_words(p, words, rest@, bytes, offset as int, groups as int);
            }
            pack_part(set, message, offset, rest, groups, to);
            proof! {
                let upto = offset + packed_width(p, groups as int);
                lemma_taken_same(zero_lanes(), rate(set), bytes, message@, read as int, upto, a@);
                assert(message@.take(offset as int) =~= message@.take(upto).take(offset as int));
                assert(bytes.take(offset as int) =~= bytes.take(upto).take(offset as int));
            }
            groups = to;
        } else {
            let filled = offset + width(set, groups);
            proof_with! { Ghost(old(b)@), Ghost(done as int) }
            let next = step(engine, set, b, rest, written, a, message, read, filled);
            proof! {
                let block = output.subrange(written - done, next.0 - done);
                assert(block =~= raw.subrange(written as int, next.0 as int));
                lemma_agree_next(words, rest@, raw, 16 * groups, written as int, block);
                assert(rest@.take(16 * groups) =~= words.take(16 * groups));
                lemma_sums_same(e, product@, words, rest@, groups as int);
                lemma_packed_words(p, words, rest@, bytes, offset as int, groups as int);
            }
            written = next.0;
            read = next.1;
        }
    }
    proof! {
        let wide = 16 * n as int;
        assert(rest@.take(wide).take(wide) =~= rest@.take(wide));
        lemma_sums_same(e, product@, rest@, rest@.take(wide), n as int);
        lemma_packed_words(p, rest@, rest@.take(wide), message@, offset as int, n as int);
        lemma_agree_part(rest@, raw, wide, written as int, written as int);
        lemma_taken(zero_lanes(), rate(set), message@, read as int, a@);
    }
    read
}
