//! The FIPS 202 layer over the Keccak-f\[1600\] routines of `crate::keccak`: the sponge's sizes,
//! the contracts of the permutation calls, and little-endian lane helpers. Padding, absorbing and
//! squeezing are plain Rust, proved in Verus against the transcription of FIPS 202 in `spec`.
//!
//! The permutation calls are trusted to compute KECCAK-p\[1600, 24\], on the strength of the Lean
//! theorems of the routines. The plain-Rust permutation in `portable`, built for the tests and
//! Verus, is proved to compute it.
//!
//! The routines return with state words in registers, and nothing here clears them: a caller that
//! hashes secret data holds a [`crate::secret::Operation`] around that use.

use crate::keccak::Keccak;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod portable;
#[cfg(verus_keep_ghost)]
pub(crate) mod spec;
#[cfg(any(test, verus_keep_ghost))]
mod sponge;
#[cfg(any(test, verus_keep_ghost))]
pub(crate) use sponge::shake128;

#[cfg(verus_keep_ghost)]
use spec::*;

/// 64-bit lanes in one Keccak-f\[1600\] state (FIPS 202 §3.1: b = 1600 = 25 · 64).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const LANES: usize = 25;
const _: () = assert!(LANES == crate::keccak::LANES);
/// SHAKE128's rate in bytes (FIPS 202 §6.2: c = 256, r = 1600 − 256 bits).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const RATE_128: usize = 168;
/// SHAKE256's rate in bytes (c = 512).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const RATE_256: usize = 136;
/// The first padding byte of a SHAKE XOF: the suffix `1111` then pad10*1's first 1 (§B.2).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SHAKE_PAD: u8 = 0x1f;

#[cfg(verus_keep_ghost)]
verus! {

/// The choice of routines, of which nothing is specified. Verified code reaches it only through
/// `kernel_permute` and `kernel_permute_pair`.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExKeccak(Keccak);

/// Lanes `25k .. 25k + 25` of an array of states: state `k`.
pub(crate) open spec fn group(a: Seq<u64>, k: int) -> Seq<u64> {
    a.subrange(LANES as int * k, LANES as int * k + LANES as int)
}

} // verus!

/// How a state computes its permutations: through the Keccak routines selected for this CPU.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Perm {
    /// The routines chosen for this CPU.
    Kernel(Keccak),
}

/// The routines for this CPU.
// Trusted only in that Verus does not see the dispatcher: nothing is claimed of the token.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[inline]
pub(crate) fn keccak_detect() -> Perm {
    Perm::Kernel(Keccak::detect())
}

/// KECCAK-p\[1600, 24\] on one state, through whichever routine was selected for this CPU.
// Assumed by Verus: `lean/Gen/Verus.lean` prints this contract in Lean, and the
// `_SUBROUTINE_CONTRACT` theorem of each routine says that its machine code meets it. The Rust code
// that chooses and calls the routine is trusted.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(a)@.len() == LANES,
    ensures final(a)@ == keccak_p(old(a)@),
))]
#[inline(always)]
fn kernel_permute(kc: Keccak, a: &mut [u64; LANES]) {
    kc.f1600(a);
}

/// KECCAK-p\[1600, 24\] on each of the two states in `a`.
// As `kernel_permute`. On aarch64 it is two calls, one for each state.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        group(final(a)@, 0) == keccak_p(group(old(a)@, 0)),
        group(final(a)@, 1) == keccak_p(group(old(a)@, 1)),
))]
#[inline(always)]
fn kernel_permute_pair(kc: Keccak, a: &mut [u64; 50]) {
    kc.f1600_pair(a);
}

/// KECCAK-p\[1600, 24\] on one state.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(a)@.len() == LANES,
    ensures final(a)@ == keccak_p(old(a)@),
))]
#[inline]
pub(crate) fn permute(p: Perm, a: &mut [u64; LANES]) {
    match p {
        Perm::Kernel(kc) => kernel_permute(kc, a),
    }
}

/// KECCAK-p\[1600, 24\] on each of the two states in `a`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        group(final(a)@, 0) == keccak_p(group(old(a)@, 0)),
        group(final(a)@, 1) == keccak_p(group(old(a)@, 1)),
))]
#[inline]
pub(crate) fn permute_pair(p: Perm, a: &mut [u64; 50]) {
    match p {
        Perm::Kernel(kc) => kernel_permute_pair(kc, a),
    }
}

// ---- Byte helpers --------------------------------------------------------------------------------

/// The little-endian `u64` at `src[at .. at + 8]`: `u64::from_le_bytes`, which Verus has no
/// specification for, in a shape that the compiler folds into one load.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at + 8 <= src.len()
    ensures r == le64_at(src@, at as int)
))]
#[inline]
pub(crate) fn load_le64(src: &[u8], at: usize) -> u64 {
    let w = &src[at..at + 8];
    u64::from(w[0])
        | (u64::from(w[1]) << 8)
        | (u64::from(w[2]) << 16)
        | (u64::from(w[3]) << 24)
        | (u64::from(w[4]) << 32)
        | (u64::from(w[5]) << 40)
        | (u64::from(w[6]) << 48)
        | (u64::from(w[7]) << 56)
}

/// The eight little-endian bytes of `v`: `u64::to_le_bytes`, spelt out for Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|k: int| 0 <= k < 8 ==> #[trigger] r@[k] == ((v >> ((8 * k) as u64)) & 0xff) as u8
))]
#[inline]
const fn le64_bytes(v: u64) -> [u8; 8] {
    proof! {
        // The ensures reads byte 0 as `v >> 0`.
        assert((v & 0xff) as u8 == ((v >> 0u64) & 0xff) as u8) by (bit_vector);
    }
    [
        (v & 0xff) as u8,
        ((v >> 8) & 0xff) as u8,
        ((v >> 16) & 0xff) as u8,
        ((v >> 24) & 0xff) as u8,
        ((v >> 32) & 0xff) as u8,
        ((v >> 40) & 0xff) as u8,
        ((v >> 48) & 0xff) as u8,
        ((v >> 56) & 0xff) as u8,
    ]
}

/// The eight little-endian bytes of `v` over `dst[at .. at + 8]`, the rest untouched. Verus has no
/// specification for `&mut dst[at .. at + 8]`, hence `split_at_mut`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        at + 8 <= old(dst).len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|j: int| at <= j < at + 8 ==> #[trigger] final(dst)@[j] == ((v >> ((8 * (j - at)) as u64)) & 0xff) as u8,
        forall|j: int| 0 <= j < old(dst)@.len() && !(at <= j < at + 8) ==> #[trigger] final(dst)@[j] == old(dst)@[j],
))]
#[inline]
pub(crate) const fn store_le64(dst: &mut [u8], at: usize, v: u64) {
    let bytes = le64_bytes(v);
    let (_, tail) = dst.split_at_mut(at);
    let (lane, _) = tail.split_at_mut(8);
    lane.copy_from_slice(&bytes);
    proof! {
        assert forall|j: int| at <= j < at + 8 implies #[trigger] dst@[j] == ((v >> ((8 * (j - at)) as u64)) & 0xff) as u8 by {
            assert(dst@[j] == bytes@[j - at]);
        }
    }
}

/// Fills `block` with the first `block.len()` bytes of the state `s`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(block).len() % 8 == 0,
        old(block).len() <= 8 * s.len(),
    ensures
        final(block)@ == state_bytes(s@, old(block)@.len()),
))]
#[inline]
pub(crate) fn store_lanes(s: &[u64], block: &mut [u8]) {
    let words = block.len() / 8;
    // A short `s` panics here, before anything is written.
    let lanes = &s[0..words];
    let mut w = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            w <= words,
            8 * words == block@.len(),
            block@.len() == old(block)@.len(),
            // So that `8 * w` below cannot overflow.
            block@.len() <= usize::MAX,
            words <= s.len(),
            lanes@ == s@.subrange(0, words as int),
            forall|j: int| 0 <= j < 8 * w ==> #[trigger] block@[j] == state_byte(s@, j),
        decreases words - w,
    ))]
    while w < words {
        let v = lanes[w];
        store_le64(block, 8 * w, v);
        proof! {
            assert forall|j: int| 0 <= j < 8 * w + 8 implies #[trigger] block@[j] == state_byte(s@, j) by {
                if j >= 8 * w {
                    lemma_lane_bytes(s@, 8 * w as int, j - 8 * w);
                    assert(block@[j] == ((v >> ((8 * (j - 8 * w)) as u64)) & 0xff) as u8);
                }
            }
        }
        w += 1;
    }
    proof! {
        assert(block@ =~= state_bytes(s@, block@.len()));
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// `blocks * r + pos` divides back into `blocks` and `pos`, and a lane-aligned position inside a
/// block leaves room for a whole word, because every rate is a multiple of eight.
proof fn lemma_block_position(pos: int, blocks: int, r: int)
    requires
        0 <= pos <= r,
        0 <= blocks,
        0 < r,
    ensures
        pos < r ==> (blocks * r + pos) / r == blocks && (blocks * r + pos) % r == pos,
        pos == r ==> (blocks * r + pos) / r == blocks + 1 && (blocks * r + pos) % r == 0,
        0 <= pos / 8,
        pos % 8 == 0 && pos < r && r % 8 == 0 ==> pos + 8 <= r,
{
    assert(pos < r ==> (blocks * r + pos) / r == blocks && (blocks * r + pos) % r == pos)
        by (nonlinear_arith)
        requires
            0 <= pos <= r,
            0 <= blocks,
            0 < r,
    ;
    assert(pos == r ==> (blocks * r + pos) / r == blocks + 1 && (blocks * r + pos) % r == 0)
        by (nonlinear_arith)
        requires
            0 <= pos <= r,
            0 <= blocks,
            0 < r,
    ;
    assert(pos % 8 == 0 && pos < r && r % 8 == 0 ==> pos + 8 <= r) by (nonlinear_arith)
        requires
            0 <= pos <= r,
            0 < r,
    ;
}

/// The invariant of an absorb loop: the lanes `s` have taken in `m` at rate `r`, with `pos` bytes
/// of the current block in. Inside the block the lanes are [`absorbed`] of `m`; at its end, before
/// the permutation, their permutation is. Opaque, so that a loop carries it as one fact.
#[verifier::opaque]
pub(crate) open spec fn absorbing_at(s: Seq<u64>, m: Seq<u8>, r: nat, pos: int) -> bool {
    &&& 0 <= pos <= r
    &&& pos == r ==> m.len() > 0
    &&& m.len() as int % (r as int) == if pos == r { 0 } else { pos }
    &&& absorbed(m, r) == if pos == r { keccak_p(s) } else { s }
}

/// Before the first byte of `data`: lanes that are `absorbed` of `m`, at `m`'s position in its
/// block, have taken in `m` and none of `data`.
pub(crate) proof fn lemma_absorbing_start(
    s: Seq<u64>,
    m: Seq<u8>,
    data: Seq<u8>,
    r: nat,
    pos: int,
)
    requires
        sponge_rate(r),
        s == absorbed(m, r),
        pos == m.len() as int % (r as int),
    ensures
        absorbing_at(s, m + data.take(0), r, pos),
{
    reveal(absorbing_at);
    lemma_mod_range(m.len() as int, r as int);
    assert(m + data.take(0) =~= m);
}

/// The word step of an absorb loop: inside the block at a lane boundary, with eight bytes of
/// `data` left at `i`, the block has room for them, and XORing their little-endian word into lane
/// `pos / 8` takes them in.
pub(crate) proof fn lemma_absorbing_word(
    s: Seq<u64>,
    m: Seq<u8>,
    data: Seq<u8>,
    i: int,
    r: nat,
    pos: int,
)
    requires
        sponge_rate(r),
        0 <= i,
        i + 8 <= data.len(),
        pos < r,
        pos % 8 == 0,
        absorbing_at(s, m + data.take(i), r, pos),
    ensures
        pos + 8 <= r,
        absorbing_at(
            s.update(pos / 8, s[pos / 8] ^ le64_at(data, i)),
            m + data.take(i + 8),
            r,
            pos + 8,
        ),
{
    reveal(absorbing_at);
    let mi = m + data.take(i);
    let w = data.subrange(i, i + 8);
    assert(pos + 8 <= r) by {
        lemma_block_position(pos, 0, r as int);
    }
    lemma_absorbed_word(mi, w, r);
    assert(le64_at(w, 0) == le64_at(data, i));
    assert(m + data.take(i + 8) =~= mi + w);
    lemma_position_moves(mi.len() as int, r as int, 8);
}

/// The byte step of an absorb loop: inside the block, with a byte of `data` left at `i`, XORing
/// it into byte `pos` of the lanes takes it in.
pub(crate) proof fn lemma_absorbing_byte(
    s: Seq<u64>,
    m: Seq<u8>,
    data: Seq<u8>,
    i: int,
    r: nat,
    pos: int,
)
    requires
        sponge_rate(r),
        0 <= i < data.len(),
        pos < r,
        absorbing_at(s, m + data.take(i), r, pos),
    ensures
        absorbing_at(xor_byte(s, pos, data[i]), m + data.take(i + 1), r, pos + 1),
{
    reveal(absorbing_at);
    let mi = m + data.take(i);
    lemma_absorbed_push(mi, data[i], r);
    assert(m + data.take(i + 1) =~= mi.push(data[i]));
    lemma_position_moves(mi.len() as int, r as int, 1);
}

/// A filled block permuted: the lanes are inside the next block, at its start.
pub(crate) proof fn lemma_absorbing_permuted(s: Seq<u64>, m: Seq<u8>, r: nat)
    requires
        sponge_rate(r),
        absorbing_at(s, m, r, r as int),
    ensures
        absorbing_at(keccak_p(s), m, r, 0),
{
    reveal(absorbing_at);
}

/// After the last byte of `data`: what the lanes that have taken in all of it are, inside the
/// block and at its end.
pub(crate) proof fn lemma_absorbing_end(
    s: Seq<u64>,
    m: Seq<u8>,
    data: Seq<u8>,
    r: nat,
    pos: int,
)
    requires
        absorbing_at(s, m + data.take(data.len() as int), r, pos),
    ensures
        0 <= pos <= r,
        pos < r ==> pos == (m + data).len() as int % (r as int) && s == absorbed(m + data, r),
        pos == r ==> (m + data).len() > 0 && (m + data).len() as int % (r as int) == 0
            && keccak_p(s) == absorbed(m + data, r),
{
    reveal(absorbing_at);
    assert(data.take(data.len() as int) =~= data);
}

/// A position that moves `d` bytes on without passing the end of its block: the remainder moves
/// with it, and is 0 where it reaches the end.
proof fn lemma_position_moves(n: int, r: int, d: int)
    requires
        0 <= n,
        0 < r,
        0 <= d,
        n % r + d <= r,
    ensures
        (n + d) % r == if n % r + d == r { 0 } else { n % r + d },
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, r);
    let q = n / r;
    let p = n % r;
    vstd::arithmetic::div_mod::lemma_mod_bound(n, r);
    if p + d == r {
        assert(n + d == (q + 1) * r) by (nonlinear_arith)
            requires
                n == r * q + p,
                p + d == r,
        ;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, r);
    } else {
        vstd::arithmetic::mul::lemma_mul_is_commutative(r, q);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(n + d, r, q, p + d);
    }
}

} 

