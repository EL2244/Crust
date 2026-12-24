//! `SHAKE` in steps of whole blocks.

use super::super::params::ParamSet;
use super::super::spec::kernels::lanes;
use super::super::spec::kernels::squeezed;
use super::super::spec::*;
use super::params::*;
use crate::sha3::SHAKE_PAD;
use crate::sha3::spec::*;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// `SHAKE` is the sponge at the set's rate, and gives the bytes asked for.
pub(crate) proof fn lemma_shake(set: ParamSet, x: Seq<u8>, y: nat)
    ensures
        shake(params(set), x, y) == sponge(x, rate(set), SHAKE_PAD, y / 8),
        shake(params(set), x, y).len() == y / 8,
{
    reveal(shake);
    lemma_squeeze_is_stream(finalized(x, rate(set), SHAKE_PAD), rate(set), y / 8);
}

/// A shorter output is the start of a longer one.
pub(crate) proof fn lemma_prefix(x: Seq<u8>, r: nat, short: nat, long: nat)
    requires
        r > 0,
        short <= long,
    ensures
        sponge(x, r, SHAKE_PAD, long).take(short as int) == sponge(x, r, SHAKE_PAD, short),
{
    let s = finalized(x, r, SHAKE_PAD);
    lemma_squeeze_is_stream(s, r, short);
    lemma_squeeze_is_stream(s, r, long);
    assert(stream(s, r, long).take(short as int) =~= stream(s, r, short));
}

/// An input shorter than a block pads to one block.
pub(crate) proof fn lemma_pad_len(tail: Seq<u8>, r: nat)
    requires
        tail.len() < r,
    ensures
        tail.len() % r == tail.len(),
        pad(tail, r, SHAKE_PAD).len() == r,
{
    lemma_small_mod(tail.len(), r);
}

/// After whole blocks `front`, the padded `tail` and one permutation end the absorbing phase.
pub(crate) proof fn lemma_last_block(front: Seq<u8>, tail: Seq<u8>, r: nat)
    requires
        tail.len() < r,
        front.len() as int % r as int == 0,
    ensures
        finalized(front + tail, r, SHAKE_PAD)
            == keccak_p(xor_block(absorb_blocks(zero_lanes(), front, r), pad(tail, r, SHAKE_PAD))),
{
    lemma_pad_len(tail, r);
    let blocks = front.len() as int / r as int;
    lemma_fundamental_div_mod(front.len() as int, r as int);
    assert(front.len() == blocks * r) by (nonlinear_arith)
        requires
            front.len() == r * blocks,
    ;
    lemma_fundamental_div_mod_converse((front.len() + tail.len()) as int, r as int, blocks, tail.len() as int);
    assert(pad(front + tail, r, SHAKE_PAD) =~= front + pad(tail, r, SHAKE_PAD));
    lemma_absorb_blocks_append(zero_lanes(), front, pad(tail, r, SHAKE_PAD), r);
    lemma_absorb_one_block(absorb_blocks(zero_lanes(), front, r), pad(tail, r, SHAKE_PAD), r);
}

/// Squeezing with a permutation first is squeezing from the permuted state.
pub(crate) proof fn lemma_squeezed(s: Seq<u64>, r: nat, len: nat)
    requires
        r > 0,
    ensures
        squeezed(s, r, len) == squeeze(keccak_p(s), r, len),
{
    reveal(squeezed);
    lemma_squeeze_is_stream(keccak_p(s), r, len);
    assert forall|t: int| 0 <= t < len implies #[trigger] squeezed(s, r, len)[t] == stream(keccak_p(s), r, len)[t] by {
        lemma_div_pos_is_pos(t, r as int);
        lemma_iter_p_step(s, (t / r as int) as nat);
    }
    assert(squeezed(s, r, len) =~= stream(keccak_p(s), r, len));
}

/// Where byte `j` of block `k` stands, and that a whole number of blocks leaves room for block `k`.
pub(crate) proof fn lemma_block_index(k: int, j: int, r: int, len: int)
    requires
        0 <= k,
        0 <= j < r,
        0 <= len,
        len % r == 0,
    ensures
        (k * r + j) / r == k,
        (k * r + j) % r == j,
        (k + 1) * r == k * r + r,
        k * r < len ==> k * r + r <= len,
        k * r == len ==> len / r == k,
{
    lemma_fundamental_div_mod_converse(k * r + j, r, k, j);
    lemma_fundamental_div_mod_converse(k * r, r, k, 0);
    lemma_fundamental_div_mod(len, r);
    let m = len / r;
    lemma_mul_is_distributive_add_other_way(r, k, 1);
    lemma_mul_is_commutative(r, m);
    if m <= k {
        lemma_mul_inequality(m, k, r);
    } else {
        lemma_mul_inequality(k + 1, m, r);
    }
}

/// The difference of two multiples of `r` is a multiple of `r`.
pub(crate) proof fn lemma_whole_difference(x: int, y: int, r: int)
    requires
        r == 136 || r == 168,
        x % r == 0,
        y % r == 0,
    ensures
        (x - y) % r == 0,
{
    lemma_sub_mod_noop(x, y, r);
    lemma_small_mod(0, r as nat);
}

/// A whole number of blocks within `len` is within the whole blocks of `len`.
pub(crate) proof fn lemma_whole_before(x: int, len: int, r: int)
    requires
        r == 136 || r == 168,
        0 <= x <= len,
        x % r == 0,
    ensures
        x <= len - len % r,
{
    let whole = len - len % r;
    lemma_mod_range(len, r);
    lemma_whole_difference(x, whole, r);
    if whole < x {
        lemma_small_mod((x - whole) as nat, r as nat);
    }
}

/// `all` blocks cut before the last `blocks` of them give two whole numbers of blocks.
pub(crate) proof fn lemma_split_blocks(len: int, all: int, blocks: int, r: int)
    requires
        r == 136 || r == 168,
        all * r == len,
        0 <= blocks <= all,
    ensures
        0 <= (all - blocks) * r <= len,
        len - (all - blocks) * r == blocks * r,
        ((all - blocks) * r) % r == 0,
        (blocks * r) % r == 0,
{
    assert(0 <= (all - blocks) * r <= len && len - (all - blocks) * r == blocks * r) by (nonlinear_arith)
        requires
            0 < r,
            all * r == len,
            0 <= blocks <= all,
    ;
    lemma_block_index(all - blocks, 0, r, 0);
    lemma_block_index(blocks, 0, r, 0);
}

/// [`lanes`] reads a state back from its bytes.
pub(crate) proof fn lemma_lanes_of_bytes(s: Seq<u64>, b: Seq<u8>)
    requires
        s.len() == 25,
        200 <= b.len(),
        b.take(200) == state_bytes(s, 200),
    ensures
        lanes(b) == s,
{
    assert forall|l: int| 0 <= l < 25 implies #[trigger] lanes(b)[l] == s[l] by {
        let v = s[l];
        assert forall|k: int| 0 <= k < 8 implies #[trigger] b[8 * l + k] == ((v >> ((8 * k) as u64)) & 0xff) as u8 by {
            assert(b[8 * l + k] == b.take(200)[8 * l + k]);
            lemma_lane_bytes(s, 8 * l, k);
        }
        let (b0, b1, b2, b3) = (b[8 * l + 0], b[8 * l + 1], b[8 * l + 2], b[8 * l + 3]);
        let (b4, b5, b6, b7) = (b[8 * l + 4], b[8 * l + 5], b[8 * l + 6], b[8 * l + 7]);
        assert(v == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64)) by (bit_vector)
            requires
                b0 == ((v >> 0u64) & 0xff) as u8,
                b1 == ((v >> 8u64) & 0xff) as u8,
                b2 == ((v >> 16u64) & 0xff) as u8,
                b3 == ((v >> 24u64) & 0xff) as u8,
                b4 == ((v >> 32u64) & 0xff) as u8,
                b5 == ((v >> 40u64) & 0xff) as u8,
                b6 == ((v >> 48u64) & 0xff) as u8,
                b7 == ((v >> 56u64) & 0xff) as u8,
        ;
    }
    assert(lanes(b) =~= s);
}

/// The length of an output.
pub(crate) proof fn lemma_squeezed_len(s: Seq<u64>, r: nat, len: nat)
    ensures
        squeezed(s, r, len).len() == len,
{
    reveal(squeezed);
}

/// Byte `j` of block `k` of an output.
pub(crate) proof fn lemma_squeezed_byte(s: Seq<u64>, r: nat, len: nat, k: int, j: int)
    requires
        0 <= k,
        0 <= j < r,
        k * r + j < len,
    ensures
        squeezed(s, r, len)[k * r + j] == state_byte(iter_p(s, (k + 1) as nat), j),
{
    reveal(squeezed);
    lemma_block_index(k, j, r as int, 0);
    assert(0 <= k * r) by (nonlinear_arith)
        requires
            0 <= k,
    ;
}

/// Permutations in two runs.
pub(crate) proof fn lemma_iter_p_add(s: Seq<u64>, a: nat, b: nat)
    ensures
        iter_p(iter_p(s, a), b) == iter_p(s, a + b),
    decreases b,
{
    if b > 0 {
        lemma_iter_p_add(s, a, (b - 1) as nat);
    }
}

/// Quotient and remainder after a whole number of blocks.
proof fn lemma_after_whole(x: int, t: int, r: int)
    requires
        r == 136 || r == 168,
        0 <= x,
        0 <= t,
        x % r == 0,
    ensures
        (x + t) / r == x / r + t / r,
        (x + t) % r == t % r,
        0 <= x / r,
        0 <= t / r,
{
    lemma_fundamental_div_mod(x, r);
    lemma_fundamental_div_mod(t, r);
    lemma_mod_bound(t, r);
    lemma_div_pos_is_pos(x, r);
    lemma_div_pos_is_pos(t, r);
    lemma_mul_is_distributive_add(r, x / r, t / r);
    lemma_mul_is_commutative(r, x / r + t / r);
    lemma_fundamental_div_mod_converse(x + t, r, x / r + t / r, t % r);
}

/// Output in two parts.
pub(crate) proof fn lemma_squeezed_append(s: Seq<u64>, r: nat, x: nat, y: nat)
    requires
        r == 136 || r == 168,
        x as int % r as int == 0,
        y as int % r as int == 0,
    ensures
        squeezed(s, r, x) + squeezed(iter_p(s, (x as int / r as int) as nat), r, y) == squeezed(s, r, x + y),
        iter_p(iter_p(s, (x as int / r as int) as nat), (y as int / r as int) as nat) == iter_p(s, ((x + y) as int / r as int) as nat),
{
    reveal(squeezed);
    let a = (x as int / r as int) as nat;
    let (left, right, all) = (squeezed(s, r, x), squeezed(iter_p(s, a), r, y), squeezed(s, r, x + y));
    lemma_after_whole(x as int, y as int, r as int);
    lemma_iter_p_add(s, a, (y as int / r as int) as nat);
    assert forall|t: int| 0 <= t < x + y implies #[trigger] (left + right)[t] == all[t] by {
        if t >= x {
            lemma_after_whole(x as int, t - x, r as int);
            lemma_iter_p_add(s, a, ((t - x) / r as int + 1) as nat);
        }
    }
    assert(left + right =~= all);
}

/// An array whose first `lead` bytes are output, cut at `at`: the front starts the output, and
/// bytes `at .. lead`, followed by what `paused` gives, are the rest of it.
pub(crate) proof fn lemma_resumed(start: Seq<u64>, paused: Seq<u64>, r: nat, begun: Seq<u8>, lead: nat, at: nat)
    requires
        r == 136 || r == 168,
        at <= lead <= begun.len(),
        lead as int % r as int == 0,
        begun.len() as int % r as int == 0,
        begun.take(lead as int) == squeezed(start, r, lead),
        paused == iter_p(start, (lead as int / r as int) as nat),
    ensures
        (begun.len() - lead) % r as int == 0,
        begun.take(at as int) == squeezed(start, r, begun.len()).take(at as int),
        begun.skip(at as int).take(lead - at) + squeezed(paused, r, (begun.len() - lead) as nat)
            == squeezed(start, r, begun.len()).skip(at as int),
{
    let left = (begun.len() - lead) as nat;
    lemma_whole_difference(begun.len() as int, lead as int, r as int);
    lemma_squeezed_append(start, r, lead, left);
    lemma_squeezed_len(start, r, lead);
    lemma_squeezed_len(paused, r, left);
    let (front, back, all) = (begun.take(lead as int), squeezed(paused, r, left), squeezed(start, r, begun.len()));
    assert(all == front + back);
    assert(begun.take(at as int) =~= all.take(at as int));
    assert(begun.skip(at as int).take(lead - at) + back =~= all.skip(at as int));
}

} // verus!
