//! `SHAKE` in steps of whole blocks, so that a long input or output can be interleaved with other
//! work.

use super::buf::Lanes;
use super::buf::State;
use super::kernel;
use super::kernel::Form;
use super::kernel::Runs;
use super::kernel::Sponge2;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::sponge::*;
use super::params::ParamSet;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::squeezed;
#[cfg(verus_keep_ghost)]
use super::spec::params;
#[cfg(verus_keep_ghost)]
use super::spec::shake;
use crate::bytes::copy_at;
use crate::sha3::Perm;
use crate::sha3::RATE_128;
use crate::sha3::RATE_256;
use crate::sha3::SHAKE_PAD;
#[cfg(verus_keep_ghost)]
use crate::sha3::group;
use crate::sha3::keccak_detect;
use crate::sha3::load_le64;
use crate::sha3::permute;
use crate::sha3::permute_pair;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
use crate::sha3::store_lanes;
use crate::support::SecretBuf;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The routines that an operation calls.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) struct Engine {
    /// The configuration: the variant of each FrodoKEM routine.
    pub(crate) form: Form,
    /// The crate's Keccak permutations.
    pub(crate) perm: Perm,
}

impl Engine {
    /// `form`, with the permutations for this processor.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.form == form))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    #[must_use]
    pub(crate) fn new(form: Form) -> Self {
        Self {
            form,
            perm: keccak_detect(),
        }
    }

    /// `Some` where [`absorb`] and [`squeeze`] go through [`kernel::sponge2`].
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    const fn sponge2(self) -> Option<Runs<Sponge2>> {
        match self.form {
            Form::X86 { sponge2, .. } => sponge2,
            Form::Arm { .. } => None,
        }
    }
}

/// Adds one block of `RATE` bytes to the state. The constant length and the check of `s.len()` let
/// the compiler drop the loop's bounds checks.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        RATE == 136 || RATE == 168,
        block@.len() == RATE,
        old(s)@.len() == 25,
    ensures
        final(s)@ == xor_block(old(s)@, block@),
))]
#[inline(always)]
fn add_block<const RATE: usize>(s: &mut [u64], block: &[u8]) {
    if s.len() != 25 {
        return;
    }
    let (b, _) = block.split_at(RATE);
    let mut l = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            RATE == 136 || RATE == 168,
            l <= RATE / 8,
            s@.len() == 25,
            b@ == block@,
            block@.len() == RATE,
            forall|k: int| 0 <= k < l ==> #[trigger] s@[k] == old(s)@[k] ^ le64_at(block@, 8 * k),
            forall|k: int| l <= k < 25 ==> #[trigger] s@[k] == old(s)@[k],
        decreases RATE / 8 - l,
    ))]
    while l < RATE / 8 {
        s[l] ^= load_le64(b, 8 * l);
        l += 1;
    }
    proof! {
        assert(s@ =~= xor_block(old(s)@, block@));
    }
}

/// `len / rate`, by a constant so that no division is executed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        rate == 136 || rate == 168,
    ensures
        r == len as int / rate as int,
        r * rate == len - len as int % rate as int,
        len <= 0x1_0000 ==> r <= 1024,
))]
#[inline]
pub(crate) const fn blocks_in(len: usize, rate: usize) -> usize {
    if rate == RATE_256 {
        len / RATE_256
    } else {
        len / RATE_128
    }
}

/// Adds one block to the state.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        block@.len() == 136 || block@.len() == 168,
        old(s)@.len() == 25,
    ensures
        final(s)@ == xor_block(old(s)@, block@),
))]
#[inline]
pub(crate) fn add_whole_block(s: &mut [u64], block: &[u8]) {
    if block.len() == RATE_256 {
        add_block::<RATE_256>(s, block);
    } else {
        add_block::<RATE_128>(s, block);
    }
}

/// Writes one block from the state.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(block)@.len() == 136 || old(block)@.len() == 168,
        s@.len() == 25,
    ensures
        final(block)@ == state_bytes(s@, old(block)@.len()),
))]
#[inline]
#[expect(
    clippy::if_same_then_else,
    reason = "each call has a length that the compiler knows"
)]
pub(crate) fn store_whole_block(s: &[u64], block: &mut [u8]) {
    if block.len() == RATE_256 {
        store_lanes(s, block);
    } else if block.len() == RATE_128 {
        store_lanes(s, block);
    }
}

/// [`kernel::sponge2`] on two separate states. A side whose rate is zero is passed empty.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        blocks <= 1024,
        rate_in == 0 || rate_in == 136 || rate_in == 168,
        rate_out == 0 || rate_out == 136 || rate_out == 168,
        input@.len() == blocks * rate_in,
        old(out)@.len() == blocks * rate_out,
        old(a)@.len() == if rate_in == 0 { 0nat } else { 25 },
        old(b)@.len() == if rate_out == 0 { 0nat } else { 25 },
    ensures
        final(out)@.len() == old(out)@.len(),
        rate_in != 0 ==> final(a)@ == absorb_blocks(old(a)@, input@, rate_in as nat),
        rate_out != 0 ==> final(out)@ == squeezed(old(b)@, rate_out as nat, old(out)@.len()),
        rate_out != 0 ==> final(b)@ == iter_p(old(b)@, blocks as nat),
))]
#[expect(clippy::too_many_arguments, reason = "two sponges")]
#[inline(always)]
fn both(
    runs: Runs<Sponge2>,
    a: &mut [u64],
    input: &[u8],
    rate_in: usize,
    b: &mut [u64],
    out: &mut [u8],
    rate_out: usize,
    blocks: usize,
) {
    if blocks == 0 {
        proof! {
            assert(input@.len() == 0 && out@.len() == 0) by (nonlinear_arith)
                requires
                    input@.len() == blocks * rate_in,
                    out@.len() == blocks * rate_out,
                    blocks == 0,
            ;
            lemma_squeezed_len(b@, rate_out as nat, 0);
            assert(out@ =~= squeezed(b@, rate_out as nat, 0));
        }
        return;
    }
    let mut pair = Lanes::<50>::zeroed();
    let (x, y) = pair.a.split_at_mut(25);
    if rate_in != 0 {
        x.copy_from_slice(a);
    }
    if rate_out != 0 {
        y.copy_from_slice(b);
    }
    proof! {
        assert(rate_in != 0 ==> group(pair.a@, 0) =~= a@);
        assert(rate_out != 0 ==> group(pair.a@, 1) =~= b@);
    }
    kernel::sponge2(runs, &mut pair.a, input, out, blocks, rate_in, rate_out);
    let (x, y) = pair.a.split_at(25);
    proof! {
        assert(group(pair.a@, 0) =~= x@);
        assert(group(pair.a@, 1) =~= y@);
    }
    if rate_in != 0 {
        a.copy_from_slice(x);
    }
    if rate_out != 0 {
        b.copy_from_slice(y);
    }
    proof! {
        assert(rate_in != 0 ==> a@ =~= x@);
        assert(rate_out != 0 ==> b@ =~= y@);
    }
}

/// [`absorb`] at a constant rate.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        RATE == 136 || RATE == 168,
    ensures
        final(s)@ == absorb_blocks(old(s)@, data@, RATE as nat),
))]
#[inline(always)]
fn absorb_at<const RATE: usize>(perm: Perm, s: &mut [u64; 25], data: &[u8]) {
    let mut rest = data;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            RATE == 136 || RATE == 168,
            absorb_blocks(s@, rest@, RATE as nat) == absorb_blocks(old(s)@, data@, RATE as nat),
        decreases rest@.len(),
    ))]
    while rest.len() >= RATE {
        let (block, after) = rest.split_at(RATE);
        proof! {
            assert(block@ =~= rest@.take(RATE as int));
            assert(after@ =~= rest@.skip(RATE as int));
        }
        add_block::<RATE>(s, block);
        permute(perm, s);
        rest = after;
    }
}

/// Absorbs whole blocks.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        data@.len() as int % rate as int == 0,
        data@.len() <= 0x1_0000,
    ensures
        final(s)@ == absorb_blocks(old(s)@, data@, rate as nat),
))]
pub(crate) fn absorb(engine: Engine, s: &mut [u64; 25], rate: usize, data: &[u8]) {
    let perm = engine.perm;
    if let Some(runs) = engine.sponge2() {
        let (mut no_state, mut no_output) = ([0u64; 0], [0u8; 0]);
        let blocks = blocks_in(data.len(), rate);
        both(
            runs,
            s,
            data,
            rate,
            &mut no_state,
            &mut no_output,
            0,
            blocks,
        );
    } else if rate == RATE_256 {
        absorb_at::<RATE_256>(perm, s, data);
    } else {
        absorb_at::<RATE_128>(perm, s, data);
    }
}

/// [`squeeze`] at a constant rate.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        RATE == 136 || RATE == 168,
        old(out)@.len() as int % RATE as int == 0,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == squeezed(old(s)@, RATE as nat, old(out)@.len()),
        final(s)@ == iter_p(old(s)@, (old(out)@.len() as int / RATE as int) as nat),
))]
#[inline(never)]
fn squeeze_at<const RATE: usize>(perm: Perm, s: &mut [u64; 25], out: &mut [u8]) {
    let mut at = 0;
    proof_decl! {
        let ghost mut k = 0int;
        let ghost want = squeezed(old(s)@, RATE as nat, old(out)@.len());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            RATE == 136 || RATE == 168,
            out@.len() == old(out)@.len(),
            out@.len() as int % RATE as int == 0,
            want == squeezed(old(s)@, RATE as nat, old(out)@.len()),
            0 <= k,
            at == k * RATE,
            at <= out@.len(),
            s@ == iter_p(old(s)@, k as nat),
            forall|t: int| 0 <= t < at ==> #[trigger] out@[t] == want[t],
        decreases out@.len() - at,
    ))]
    while out.len() - at >= RATE {
        proof_decl! {
            let ghost before = out@;
        }
        proof! {
            lemma_block_index(k, 0, RATE as int, out@.len() as int);
        }
        permute(perm, s);
        let (_, rest) = out.split_at_mut(at);
        let (block, _) = rest.split_at_mut(RATE);
        store_lanes(s, block);
        proof! {
            assert forall|t: int| 0 <= t < at + RATE implies #[trigger] out@[t] == want[t] by {
                if t < at {
                    assert(out@[t] == before[t]);
                } else {
                    lemma_squeezed_byte(old(s)@, RATE as nat, out@.len(), k, t - at);
                    assert(out@[t] == block@[t - at]);
                }
            }
            k = k + 1;
        }
        at += RATE;
    }
    proof! {
        lemma_block_index(k, 0, RATE as int, out@.len() as int);
        lemma_squeezed_len(old(s)@, RATE as nat, out@.len());
        assert(out@ =~= want);
    }
}

/// Fills `out` with whole blocks of output, with a permutation before each.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        old(out)@.len() as int % rate as int == 0,
        old(out)@.len() <= 0x1_0000,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == squeezed(old(s)@, rate as nat, old(out)@.len()),
        final(s)@ == iter_p(old(s)@, (old(out)@.len() as int / rate as int) as nat),
))]
pub(crate) fn squeeze(engine: Engine, s: &mut [u64; 25], rate: usize, out: &mut [u8]) {
    let perm = engine.perm;
    if let Some(runs) = engine.sponge2() {
        let blocks = blocks_in(out.len(), rate);
        let (mut no_state, no_input) = ([0u64; 0], [0u8; 0]);
        both(runs, &mut no_state, &no_input, 0, s, out, rate, blocks);
    } else if rate == RATE_256 {
        squeeze_at::<RATE_256>(perm, s, out);
    } else {
        squeeze_at::<RATE_128>(perm, s, out);
    }
}

/// [`absorb`] with `a` and [`squeeze`] with `b`, of as many blocks, side by side on x86-64.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        input@.len() as int % rate as int == 0,
        input@.len() <= 0x1_0000,
        old(out)@.len() == input@.len(),
    ensures
        final(a)@ == absorb_blocks(old(a)@, input@, rate as nat),
        final(out)@.len() == old(out)@.len(),
        final(out)@ == squeezed(old(b)@, rate as nat, old(out)@.len()),
        final(b)@ == iter_p(old(b)@, (old(out)@.len() as int / rate as int) as nat),
))]
pub(crate) fn absorb_and_squeeze(
    engine: Engine,
    rate: usize,
    a: &mut [u64; 25],
    input: &[u8],
    b: &mut [u64; 25],
    out: &mut [u8],
) {
    if input.is_empty() {
        proof! {
            lemma_squeezed_len(b@, rate as nat, 0);
            assert(out@ =~= squeezed(b@, rate as nat, 0));
        }
        return;
    }
    match engine.form {
        Form::X86 {
            sponge2: Some(runs),
            ..
        } => both(
            runs,
            a,
            input,
            rate,
            b,
            out,
            rate,
            blocks_in(input.len(), rate),
        ),
        Form::X86 { sponge2: None, .. } => batched(engine.perm, rate, a, input, b, out),
        Form::Arm { .. } => {
            absorb(engine, a, rate, input);
            squeeze(engine, b, rate, out);
        }
    }
}

/// [`absorb_and_squeeze`] through the permutation of two states.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        input@.len() as int % rate as int == 0,
        old(out)@.len() == input@.len(),
    ensures
        final(a)@ == absorb_blocks(old(a)@, input@, rate as nat),
        final(out)@.len() == old(out)@.len(),
        final(out)@ == squeezed(old(b)@, rate as nat, old(out)@.len()),
        final(b)@ == iter_p(old(b)@, (old(out)@.len() as int / rate as int) as nat),
))]
#[inline(never)]
fn batched(
    perm: Perm,
    rate: usize,
    a: &mut [u64; 25],
    input: &[u8],
    b: &mut [u64; 25],
    out: &mut [u8],
) {
    if rate == RATE_256 {
        batched_at(perm, RATE_256, a, input, b, out);
    } else {
        batched_at(perm, RATE_128, a, input, b, out);
    }
}

/// [`batched`], in one copy for each rate.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        input@.len() as int % rate as int == 0,
        old(out)@.len() == input@.len(),
    ensures
        final(a)@ == absorb_blocks(old(a)@, input@, rate as nat),
        final(out)@.len() == old(out)@.len(),
        final(out)@ == squeezed(old(b)@, rate as nat, old(out)@.len()),
        final(b)@ == iter_p(old(b)@, (old(out)@.len() as int / rate as int) as nat),
))]
#[inline(always)]
fn batched_at(
    perm: Perm,
    rate: usize,
    a: &mut [u64; 25],
    input: &[u8],
    b: &mut [u64; 25],
    out: &mut [u8],
) {
    if out.len() != input.len() {
        crate::error::refuse("frodo::hash", "a length is out of range");
    }
    let mut batch = Lanes::<50>::zeroed();
    let (x, y) = batch.a.split_at_mut(25);
    x.copy_from_slice(a);
    y.copy_from_slice(b);
    let mut at = 0;
    proof_decl! {
        let ghost mut k = 0int;
        let ghost want = squeezed(old(b)@, rate as nat, old(out)@.len());
    }
    proof! {
        assert(group(batch.a@, 0) =~= old(a)@);
        assert(group(batch.a@, 1) =~= old(b)@);
        assert(input@.skip(0) =~= input@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rate == 136 || rate == 168,
            out@.len() == input@.len(),
            input@.len() as int % rate as int == 0,
            want == squeezed(old(b)@, rate as nat, input@.len()),
            0 <= k,
            at == k * rate,
            at <= input@.len(),
            group(batch.a@, 1) == iter_p(old(b)@, k as nat),
            absorb_blocks(group(batch.a@, 0), input@.skip(at as int), rate as nat) == absorb_blocks(old(a)@, input@, rate as nat),
            forall|t: int| 0 <= t < at ==> #[trigger] out@[t] == want[t],
        decreases input@.len() - at,
    ))]
    while input.len() - at >= rate {
        proof_decl! {
            let ghost before = out@;
            let ghost states = batch.a@;
        }
        proof! {
            lemma_block_index(k, 0, rate as int, input@.len() as int);
        }
        let (_, block) = input.split_at(at);
        let (block, _) = block.split_at(rate);
        let (x, _) = batch.a.split_at_mut(25);
        proof! {
            assert(x@ =~= group(states, 0));
        }
        add_whole_block(x, block);
        proof! {
            let left = input@.skip(at as int);
            assert(group(batch.a@, 0) =~= x@);
            assert(group(batch.a@, 1) =~= group(states, 1));
            assert(block@ =~= left.take(rate as int));
            assert(input@.skip(at + rate) =~= left.skip(rate as int));
        }
        permute_pair(perm, &mut batch.a);
        let (_, y) = batch.a.split_at(25);
        let (_, block) = out.split_at_mut(at);
        let (block, _) = block.split_at_mut(rate);
        store_whole_block(y, block);
        proof! {
            assert(y@ =~= group(batch.a@, 1));
            assert forall|t: int| 0 <= t < at + rate implies #[trigger] out@[t] == want[t] by {
                if t < at {
                    assert(out@[t] == before[t]);
                } else {
                    lemma_squeezed_byte(old(b)@, rate as nat, input@.len(), k, t - at);
                    assert(out@[t] == block@[t - at]);
                }
            }
            k = k + 1;
        }
        at += rate;
    }
    let (x, y) = batch.a.split_at(25);
    a.copy_from_slice(x);
    b.copy_from_slice(y);
    proof! {
        lemma_block_index(k, 0, rate as int, input@.len() as int);
        lemma_squeezed_len(old(b)@, rate as nat, input@.len());
        assert(out@ =~= want);
        assert(a@ =~= group(batch.a@, 0));
        assert(b@ =~= group(batch.a@, 1));
    }
}

/// Adds the last block of an input, `x || y || z` with its padding, to the state.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        rate == 136 || rate == 168,
        x@.len() + y@.len() + z@.len() < rate,
    ensures
        final(s)@ == xor_block(old(s)@, pad(x@ + y@ + z@, rate as nat, SHAKE_PAD)),
))]
fn add_last_block(s: &mut [u64; 25], rate: usize, x: &[u8], y: &[u8], z: &[u8]) {
    let mut buffer = SecretBuf::<RATE_128>::zeroed();
    let (block, _) = buffer.b.split_at_mut(rate);
    let len = x.len() + y.len() + z.len();
    copy_at(block, 0, x);
    copy_at(block, x.len(), y);
    copy_at(block, x.len() + y.len(), z);
    proof_decl! {
        let ghost tail = x@ + y@ + z@;
        let ghost filled = block@;
    }
    proof! {
        assert(forall|i: int| 0 <= i < len ==> #[trigger] filled[i] == tail[i]);
        assert(forall|i: int| len <= i < rate ==> #[trigger] filled[i] == 0u8);
    }
    block[len] = SHAKE_PAD;
    block[rate - 1] |= 0x80;
    proof! {
        lemma_pad_len(tail, rate as nat);
        assert((0x1fu8 | 0u8) == 0x1fu8 && (0u8 | 0u8) == 0u8) by (bit_vector);
        assert(block@ =~= pad(tail, rate as nat, SHAKE_PAD));
    }
    add_whole_block(s, block);
}

/// Ends a hash whose whole blocks `front` the state has absorbed:
/// `out := SHAKE(front || x || y || z)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    with Ghost(front): Ghost<Seq<u8>>
    requires
        front.len() as int % rate(set) as int == 0,
        old(s)@ == absorb_blocks(zero_lanes(), front, rate(set)),
        x@.len() + y@.len() + z@.len() < rate(set),
        old(out)@.len() % 8 == 0,
        old(out)@.len() <= 136,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == shake(params(set), front + x@ + y@ + z@, 8 * old(out)@.len()),
))]
pub(crate) fn finish(
    perm: Perm,
    set: ParamSet,
    s: &mut [u64; 25],
    x: &[u8],
    y: &[u8],
    z: &[u8],
    out: &mut [u8],
) {
    add_last_block(s, set.rate(), x, y, z);
    permute(perm, s);
    store_lanes(s, out);
    proof! {
        let tail = x@ + y@ + z@;
        lemma_last_block(front, tail, rate(set));
        assert(front + x@ + y@ + z@ =~= front + tail);
        lemma_shake(set, front + tail, 8 * out@.len());
    }
}

/// `out := SHAKE(x || y || z)` for an input shorter than a block.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        x@.len() + y@.len() + z@.len() < rate(set),
        old(out)@.len() % 8 == 0,
        old(out)@.len() <= 136,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == shake(params(set), x@ + y@ + z@, 8 * old(out)@.len()),
))]
pub(crate) fn short(perm: Perm, set: ParamSet, x: &[u8], y: &[u8], z: &[u8], out: &mut [u8]) {
    let mut s = State::zeroed();
    proof_with! { Ghost(Seq::empty()) }
    finish(perm, set, &mut s.a, x, y, z, out);
    proof! {
        assert(Seq::<u8>::empty() + x@ =~= x@);
    }
}

/// `data` cut after its last whole block.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0@ + r.1@ == data@,
        r.0@.len() as int % rate(set) as int == 0,
        r.1@.len() == data@.len() as int % rate(set) as int,
))]
#[must_use]
#[inline]
pub(crate) fn whole_blocks(set: ParamSet, data: &[u8]) -> (&[u8], &[u8]) {
    proof! {
        lemma_mod_range(data@.len() as int, rate(set) as int);
    }
    let r = data.split_at(blocks_in(data.len(), set.rate()) * set.rate());
    proof! {
        assert(r.0@ + r.1@ =~= data@);
    }
    r
}

/// `out := SHAKE(data || tail)`, where the state has absorbed the first `done` bytes of `data`, and
/// `tail` with what follows the whole blocks of `data` is less than a block.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        done <= data@.len() <= 0x1_0000,
        done as int % rate(set) as int == 0,
        old(s)@ == absorb_blocks(zero_lanes(), data@.take(done as int), rate(set)),
        data@.len() as int % rate(set) as int + tail@.len() < rate(set),
        old(out)@.len() % 8 == 0,
        old(out)@.len() <= 136,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == shake(params(set), data@ + tail@, 8 * old(out)@.len()),
))]
pub(crate) fn resume(
    engine: Engine,
    set: ParamSet,
    s: &mut [u64; 25],
    done: usize,
    data: &[u8],
    tail: &[u8],
    out: &mut [u8],
) {
    let (front, back) = whole_blocks(set, data);
    proof! {
        lemma_whole_before(done as int, data@.len() as int, rate(set) as int);
        lemma_whole_difference(front@.len() as int, done as int, rate(set) as int);
    }
    let (_, left) = front.split_at(done);
    absorb(engine, s, set.rate(), left);
    proof! {
        let head = data@.take(done as int);
        assert(front@ =~= data@.take(front@.len() as int));
        assert(head + left@ =~= front@);
        lemma_absorb_blocks_append(zero_lanes(), head, left@, rate(set));
    }
    let none: &[u8] = &[];
    proof_with! { Ghost(front@) }
    finish(engine.perm, set, s, back, tail, none, out);
    proof! {
        assert(front@ + back@ + tail@ + none@ =~= data@ + tail@);
    }
}

/// Sets the state so that what is squeezed from it is `SHAKE(domain || seed)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(s)@ == zero_lanes(),
        seed@.len() <= 64,
    ensures
        forall|len: nat| #[trigger] squeezed(final(s)@, rate(set), len) == shake(params(set), seq![domain] + seed@, 8 * len),
))]
pub(crate) fn start_stream(set: ParamSet, s: &mut [u64; 25], domain: u8, seed: &[u8]) {
    let first: &[u8] = &[domain];
    let none: &[u8] = &[];
    add_last_block(s, set.rate(), first, seed, none);
    proof! {
        let message = seq![domain] + seed@;
        assert(first@ + seed@ + none@ =~= message);
        assert(Seq::<u8>::empty() + message =~= message);
        lemma_last_block(Seq::empty(), message, rate(set));
        assert forall|len: nat| #[trigger] squeezed(s@, rate(set), len) == shake(params(set), message, 8 * len) by {
            lemma_squeezed(s@, rate(set), len);
            lemma_shake(set, message, 8 * len);
        }
    }
}
