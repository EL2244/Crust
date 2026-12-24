//! AES-128 in the forward direction in plain Rust: FIPS 197's `KeyExpansion()` and `Cipher()`
//! byte by byte.
//!
//! [`expand`] is proved to write `super::spec::schedule_128` of the key, and [`encrypt_in_place`]
//! to write `super::spec::cipher` of the block under the schedule that it is given.
//!
//! Constant time: no table is indexed by a byte of the key or the state and nothing branches on
//! one. The S-box is the inversion in GF(2^8) as a fixed chain of eleven products, then the
//! affine map as four rotations. A product adds multiples of one factor under masks made from
//! the bits of the other. Each bit passes through the value barrier before it becomes a mask.
//! Every loop runs over public indices a fixed number of times.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::spec::{
    add_round_key, aes, affine, cipher, gf_inv, gf_mul, is_inverse, key_word, mix_column,
    mix_columns, product, rcon, rot_word, round_key, rounds, sbox, schedule_128, shift_rows,
    sub_bytes, sub_word, x_pow, xor_word, xtimes,
};

use crate::ct::value_barrier_u32;

/// The AES block length in bytes.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const BLOCK_LEN: usize = 16;

/// The number of rounds of AES-128, FIPS 197's `Nr`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const ROUNDS: usize = 10;

/// The length of an AES-128 key in bytes.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const KEY_LEN: usize = 16;

/// The length of an AES-128 schedule in bytes: the eleven round keys.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub(crate) const SCHEDULE_LEN: usize = BLOCK_LEN * (ROUNDS + 1);

#[cfg(verus_keep_ghost)]
verus! {

/// The mask of bit `i` of `c`, made in a word and cut to a byte, selects as [`masked_term`] does.
proof fn lemma_mask(c: u8, i: u8, p: u8)
    requires
        i < 8,
    ensures
        p & ((0u32.wrapping_sub(((c >> i) & 1u8) as u32)) as u8) == masked_term(c, i, p),
{
    assert(i < 8u8 ==> p & ((0u32.wrapping_sub(((c >> i) & 1u8) as u32)) as u8) == masked_term(
        c,
        i,
        p,
    )) by (bit_vector);
}

/// `xTimes` with the reduction under a mask and no condition.
#[verifier::inline]
spec fn masked_xtimes(b: u8) -> u8 {
    (b << 1u8) ^ (0x1bu8 & 0u8.wrapping_sub(b >> 7u8))
}

/// A term of the product under a mask and no condition, for [`masked_product`].
#[verifier::inline]
spec fn masked_term(c: u8, i: u8, p: u8) -> u8 {
    p & 0u8.wrapping_sub((c >> i) & 1u8)
}

/// The product with no condition in it. The bit-vector solver proves facts about this, and
/// [`lemma_masked_product`] carries them to `gf_mul`, so that no other query splits cases.
#[verifier::inline]
spec fn masked_product(b: u8, c: u8) -> u8 {
    let x1 = masked_xtimes(b);
    let x2 = masked_xtimes(x1);
    let x3 = masked_xtimes(x2);
    let x4 = masked_xtimes(x3);
    let x5 = masked_xtimes(x4);
    let x6 = masked_xtimes(x5);
    let x7 = masked_xtimes(x6);
    masked_term(c, 0, b) ^ (masked_term(c, 1, x1) ^ (masked_term(c, 2, x2) ^ (masked_term(c, 3, x3)
        ^ (masked_term(c, 4, x4) ^ (masked_term(c, 5, x5) ^ (masked_term(c, 6, x6) ^ masked_term(
        c,
        7,
        x7,
    )))))))
}

/// The masked product is the product.
proof fn lemma_masked_product(b: u8, c: u8)
    ensures
        gf_mul(b, c) == masked_product(b, c),
{
    reveal(gf_mul);
    assert(product(b, c) == masked_product(b, c)) by (bit_vector);
}

/// A masked term is linear in the byte whose bit makes the mask.
proof fn lemma_masked_term_linear(c: u8, d: u8, i: u8, x: u8)
    requires
        i < 8,
    ensures
        masked_term(c, i, x) ^ masked_term(d, i, x) == masked_term(c ^ d, i, x),
{
    assert(i < 8u8 ==> masked_term(c, i, x) ^ masked_term(d, i, x) == masked_term(c ^ d, i, x))
        by (bit_vector);
}

/// The product is linear in its second factor.
proof fn lemma_mul_linear(b: u8, c: u8, d: u8)
    ensures
        gf_mul(b, c) ^ gf_mul(b, d) == gf_mul(b, c ^ d),
{
    lemma_masked_product(b, c);
    lemma_masked_product(b, d);
    lemma_masked_product(b, c ^ d);
    let x1 = masked_xtimes(b);
    let x2 = masked_xtimes(x1);
    let x3 = masked_xtimes(x2);
    let x4 = masked_xtimes(x3);
    let x5 = masked_xtimes(x4);
    let x6 = masked_xtimes(x5);
    let x7 = masked_xtimes(x6);
    lemma_masked_term_linear(c, d, 0, b);
    lemma_masked_term_linear(c, d, 1, x1);
    lemma_masked_term_linear(c, d, 2, x2);
    lemma_masked_term_linear(c, d, 3, x3);
    lemma_masked_term_linear(c, d, 4, x4);
    lemma_masked_term_linear(c, d, 5, x5);
    lemma_masked_term_linear(c, d, 6, x6);
    lemma_masked_term_linear(c, d, 7, x7);
    let (c0, d0, e0) = (masked_term(c, 0, b), masked_term(d, 0, b), masked_term(c ^ d, 0, b));
    let (c1, d1, e1) = (masked_term(c, 1, x1), masked_term(d, 1, x1), masked_term(c ^ d, 1, x1));
    let (c2, d2, e2) = (masked_term(c, 2, x2), masked_term(d, 2, x2), masked_term(c ^ d, 2, x2));
    let (c3, d3, e3) = (masked_term(c, 3, x3), masked_term(d, 3, x3), masked_term(c ^ d, 3, x3));
    let (c4, d4, e4) = (masked_term(c, 4, x4), masked_term(d, 4, x4), masked_term(c ^ d, 4, x4));
    let (c5, d5, e5) = (masked_term(c, 5, x5), masked_term(d, 5, x5), masked_term(c ^ d, 5, x5));
    let (c6, d6, e6) = (masked_term(c, 6, x6), masked_term(d, 6, x6), masked_term(c ^ d, 6, x6));
    let (c7, d7, e7) = (masked_term(c, 7, x7), masked_term(d, 7, x7), masked_term(c ^ d, 7, x7));
    assert((c0 ^ (c1 ^ (c2 ^ (c3 ^ (c4 ^ (c5 ^ (c6 ^ c7))))))) ^ (d0 ^ (d1 ^ (d2 ^ (d3 ^ (d4 ^ (d5
        ^ (d6 ^ d7))))))) == e0 ^ (e1 ^ (e2 ^ (e3 ^ (e4 ^ (e5 ^ (e6 ^ e7))))))) by (bit_vector)
        requires
            e0 == c0 ^ d0,
            e1 == c1 ^ d1,
            e2 == c2 ^ d2,
            e3 == c3 ^ d3,
            e4 == c4 ^ d4,
            e5 == c5 ^ d5,
            e6 == c6 ^ d6,
            e7 == c7 ^ d7,
    ;
}

/// GF(2^8) has no zero divisors: a product is `{00}` only for a factor `{00}`.
proof fn lemma_no_zero_divisors(b: u8, e: u8)
    requires
        gf_mul(b, e) == 0u8,
    ensures
        b == 0u8 || e == 0u8,
{
    lemma_masked_product(b, e);
    // m(x) is irreducible, which the solver finds by search over the two bytes.
    assert(masked_product(b, e) == 0u8 ==> b == 0u8 || e == 0u8) by (bit_vector);
}

/// A product by `{00}` is `{00}`.
proof fn lemma_mul_zero(c: u8)
    ensures
        gf_mul(0u8, c) == 0u8,
{
    lemma_masked_product(0u8, c);
    assert(masked_product(0u8, c) == 0u8) by (bit_vector);
}

/// A byte has at most one inverse: two bytes whose products with `b` are both `{01}` differ by
/// a byte whose product with `b` is `{00}`, which is `{00}`, `b` being other than `{00}`.
proof fn lemma_inverse_unique(b: u8, c: u8, d: u8)
    requires
        is_inverse(b, c),
        is_inverse(b, d),
    ensures
        c == d,
{
    assert(gf_mul(b, c ^ d) == 0u8) by {
        lemma_mul_linear(b, c, d);
        assert(1u8 ^ 1u8 == 0u8) by (bit_vector);
    }
    assert(b != 0u8) by {
        lemma_mul_zero(c);
    }
    assert(c ^ d == 0u8) by {
        lemma_no_zero_divisors(b, c ^ d);
    }
    assert(c ^ d == 0u8 ==> c == d) by (bit_vector);
}

/// The last link of the chain of [`inv`] is `{00}` for `{00}` and otherwise an inverse of `b`.
#[verifier::opaque]
spec fn chain_inverts(b: u8) -> bool {
    let b2 = gf_mul(b, b);
    let b3 = gf_mul(b2, b);
    let b6 = gf_mul(b3, b3);
    let b12 = gf_mul(b6, b6);
    let b15 = gf_mul(b12, b3);
    let b30 = gf_mul(b15, b15);
    let b60 = gf_mul(b30, b30);
    let b120 = gf_mul(b60, b60);
    let b126 = gf_mul(b120, b6);
    let b127 = gf_mul(b126, b);
    let b254 = gf_mul(b127, b127);
    if b == 0u8 {
        b254 == 0u8
    } else {
        gf_mul(b, b254) == 1u8
    }
}

/// [`chain_inverts`] for every byte below `n`.
spec fn chains_invert(n: nat) -> bool
    decreases n,
{
    n == 0 || (chain_inverts((n - 1) as u8) && chains_invert((n - 1) as nat))
}

proof fn lemma_chains_invert(n: nat, b: u8)
    requires
        chains_invert(n),
        b < n,
    ensures
        chain_inverts(b),
    decreases n,
{
    if b < n - 1 {
        lemma_chains_invert((n - 1) as nat, b);
    }
}

/// The chain of [`inv`] ends in `{00}` for `{00}`, and otherwise in an inverse of `b`.
proof fn lemma_chain_product(
    b: u8,
    b2: u8,
    b3: u8,
    b6: u8,
    b12: u8,
    b15: u8,
    b30: u8,
    b60: u8,
    b120: u8,
    b126: u8,
    b127: u8,
    b254: u8,
)
    requires
        b2 == gf_mul(b, b),
        b3 == gf_mul(b2, b),
        b6 == gf_mul(b3, b3),
        b12 == gf_mul(b6, b6),
        b15 == gf_mul(b12, b3),
        b30 == gf_mul(b15, b15),
        b60 == gf_mul(b30, b30),
        b120 == gf_mul(b60, b60),
        b126 == gf_mul(b120, b6),
        b127 == gf_mul(b126, b),
        b254 == gf_mul(b127, b127),
    ensures
        b == 0u8 ==> b254 == 0u8,
        b != 0u8 ==> is_inverse(b, b254),
{
    assert(chains_invert(256)) by (compute_only);
    lemma_chains_invert(256, b);
    reveal(chain_inverts);
}

/// A byte that is `{00}` for `{00}` and otherwise an inverse of `b` is the inverse of `b`.
pub(crate) proof fn lemma_is_the_inverse(b: u8, c: u8)
    requires
        b == 0u8 ==> c == 0u8,
        b != 0u8 ==> is_inverse(b, c),
    ensures
        c == gf_inv(b),
{
    if b != 0u8 {
        let d = choose|d: u8| is_inverse(b, d);
        assert(is_inverse(b, d));
        lemma_inverse_unique(b, c, d);
    } else {
        assert(c == 0u8);
    }
}

/// The affine map as four rotations is the standard's, bit by bit.
proof fn lemma_affine(x: u8)
    ensures
        x ^ ((x << 1u8) | (x >> 7u8)) ^ ((x << 2u8) | (x >> 6u8)) ^ ((x << 3u8) | (x >> 5u8)) ^ ((x
            << 4u8) | (x >> 4u8)) ^ 0x63u8 == affine(x),
{
    assert(x ^ ((x << 1u8) | (x >> 7u8)) ^ ((x << 2u8) | (x >> 6u8)) ^ ((x << 3u8) | (x >> 5u8))
        ^ ((x << 4u8) | (x >> 4u8)) ^ 0x63u8 == affine(x)) by (bit_vector);
}

/// The products by `{02}` and `{03}` of `MixColumns()`: one doubling, and one doubling added to
/// the byte.
proof fn lemma_mul_2_3(s: u8)
    ensures
        gf_mul(0x02u8, s) == xtimes(s),
        gf_mul(0x03u8, s) == xtimes(s) ^ s,
{
    lemma_masked_product(0x02u8, s);
    lemma_masked_product(0x03u8, s);
    assert(masked_product(0x02u8, s) == xtimes(s)) by (bit_vector);
    assert(masked_product(0x03u8, s) == xtimes(s) ^ s) by (bit_vector);
}

/// Byte `j` of the schedule of a 16-byte key: byte `j mod 4` of the word `w[j / 4]`. Opaque, so
/// that the loops of [`expand`] carry it as a name.
#[verifier::opaque]
pub(crate) open spec fn word_byte(key: Seq<u8>, j: int) -> u8 {
    key_word(key, (j / 4) as nat)[j % 4]
}

/// The first word of round key `r`, which [`expand`] writes at `16r`, from the schedule `before`
/// it.
pub(crate) proof fn lemma_first_word(key: Seq<u8>, r: int, before: Seq<u8>, after: Seq<u8>, rc: u8)
    requires
        1 <= r <= 10,
        before.len() == 176,
        after.len() == 176,
        rc == x_pow((r - 1) as nat),
        forall|j: int| 0 <= j < 16 * r ==> #[trigger] before[j] == word_byte(key, j),
        forall|j: int| 0 <= j < 16 * r ==> #[trigger] after[j] == before[j],
        after[16 * r] == before[16 * r - 16] ^ (sbox(before[16 * r - 3]) ^ rc),
        after[16 * r + 1] == before[16 * r - 15] ^ sbox(before[16 * r - 2]),
        after[16 * r + 2] == before[16 * r - 14] ^ sbox(before[16 * r - 1]),
        after[16 * r + 3] == before[16 * r - 13] ^ sbox(before[16 * r - 4]),
    ensures
        forall|j: int| 0 <= j < 16 * r + 4 ==> #[trigger] after[j] == word_byte(key, j),
{
    let at = 16 * r;
    let i = 4 * r;
    let prev = key_word(key, (i - 1) as nat);
    let back = key_word(key, (i - 4) as nat);
    let temp = xor_word(sub_word(rot_word(prev)), rcon(r as nat));
    // 4r is a multiple of Nk = 4, so w[4r] = w[4r - 4] + SubWord(RotWord(w[4r - 1])) + Rcon[r].
    assert(i % 4 == 0);
    assert(i / 4 == r);
    assert(key_word(key, i as nat) == xor_word(back, temp));
    reveal(word_byte);
    assert(prev[0] == before[at - 4] && prev[1] == before[at - 3] && prev[2] == before[at - 2]
        && prev[3] == before[at - 1]) by {
        assert(before[at - 4] == word_byte(key, at - 4));
        assert(before[at - 3] == word_byte(key, at - 3));
        assert(before[at - 2] == word_byte(key, at - 2));
        assert(before[at - 1] == word_byte(key, at - 1));
    }
    assert(back[0] == before[at - 16] && back[1] == before[at - 15] && back[2] == before[at - 14]
        && back[3] == before[at - 13]) by {
        assert(before[at - 16] == word_byte(key, at - 16));
        assert(before[at - 15] == word_byte(key, at - 15));
        assert(before[at - 14] == word_byte(key, at - 14));
        assert(before[at - 13] == word_byte(key, at - 13));
    }
    // Rcon adds to the first byte alone
    let s1 = sbox(prev[2]);
    let s2 = sbox(prev[3]);
    let s3 = sbox(prev[0]);
    assert(s1 ^ 0u8 == s1 && s2 ^ 0u8 == s2 && s3 ^ 0u8 == s3) by (bit_vector);
    assert(temp[0] == sbox(prev[1]) ^ rc);
    assert(temp[1] == s1);
    assert(temp[2] == s2);
    assert(temp[3] == s3);
    assert forall|j: int| 0 <= j < 16 * r + 4 implies #[trigger] after[j] == word_byte(key, j) by {
        if at <= j {
            assert(j / 4 == i);
            assert(j % 4 == j - at);
            assert(after[j] == back[j - at] ^ temp[j - at]);
        } else {
            assert(after[j] == before[j]);
        }
    }
}

/// The first sixteen bytes of the schedule are the key's.
pub(crate) proof fn lemma_key_byte(key: Seq<u8>, j: int)
    requires
        key.len() == 16,
        0 <= j < 16,
    ensures
        word_byte(key, j) == key[j],
{
    reveal(word_byte);
    assert(key.subrange(4 * (j / 4), 4 * (j / 4) + 4)[j % 4] == key[j]);
}

/// A sequence of the schedule's bytes, all 176 of them, is the schedule.
pub(crate) proof fn lemma_schedule(key: Seq<u8>, schedule: Seq<u8>)
    requires
        schedule.len() == 176,
        forall|j: int| 0 <= j < 176 ==> #[trigger] schedule[j] == word_byte(key, j),
    ensures
        schedule == schedule_128(key),
{
    reveal(word_byte);
    assert(schedule =~= schedule_128(key));
}

/// A byte of a word that is not the first of its round key: the byte sixteen before it added
/// to the byte four before it.
pub(crate) proof fn lemma_next_byte(key: Seq<u8>, j: int)
    requires
        16 <= j < 176,
        (j / 4) % 4 != 0,
    ensures
        word_byte(key, j) == word_byte(key, j - 16) ^ word_byte(key, j - 4),
{
    reveal(word_byte);
    let i = j / 4;
    assert((j - 4) / 4 == i - 1 && (j - 4) % 4 == j % 4);
    assert((j - 16) / 4 == i - 4 && (j - 16) % 4 == j % 4);
    assert(key_word(key, i as nat) == xor_word(
        key_word(key, (i - 4) as nat),
        key_word(key, (i - 1) as nat),
    ));
}

} // verus!

/// `xTimes(b)`: the doubling in GF(2^8), the reduction added under a mask of the top bit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == xtimes(b),
        r == masked_xtimes(b),
))]
#[inline(always)]
#[allow(clippy::cast_possible_truncation)] // the mask is all ones or all zeros, in any width
fn xtime(b: u8) -> u8 {
    // The barrier is on the bit and not on the mask: given the byte's top bit to negate, the
    // compiler branches on the byte's sign to make the mask, and a barrier after that hides
    // only the result.
    let mask = 0u32.wrapping_sub(value_barrier_u32(u32::from(b >> 7))) as u8;
    let r = (b << 1) ^ (0x1b & mask);
    proof! {
        assert(r == xtimes(b) && r == masked_xtimes(b)) by (bit_vector)
            requires
                r == (b << 1u8) ^ (0x1bu8 & ((0u32.wrapping_sub((b >> 7u8) as u32)) as u8)),
        ;
    }
    r
}

/// `p` if bit `i` of `c` is set and zero otherwise, under a mask.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        i < 8,
    ensures
        r == masked_term(c, i, p),
))]
#[inline(always)]
#[allow(clippy::cast_possible_truncation)] // the mask is all ones or all zeros, in any width
fn select(c: u8, i: u8, p: u8) -> u8 {
    let mask = 0u32.wrapping_sub(value_barrier_u32(u32::from((c >> i) & 1))) as u8;
    proof! {
        lemma_mask(c, i, p);
    }
    p & mask
}

/// `a • b` in GF(2^8): the multiples of `a` by the powers of `x`, each added under the mask of
/// one bit of `b`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == gf_mul(a, b),
))]
#[inline(always)]
fn mul(a: u8, b: u8) -> u8 {
    let x1 = xtime(a);
    let x2 = xtime(x1);
    let x3 = xtime(x2);
    let x4 = xtime(x3);
    let x5 = xtime(x4);
    let x6 = xtime(x5);
    let x7 = xtime(x6);
    let r = select(b, 0, a)
        ^ (select(b, 1, x1)
            ^ (select(b, 2, x2)
                ^ (select(b, 3, x3)
                    ^ (select(b, 4, x4)
                        ^ (select(b, 5, x5) ^ (select(b, 6, x6) ^ select(b, 7, x7)))))));
    proof! {
        assert(r == masked_product(a, b));
        lemma_masked_product(a, b);
    }
    r
}

/// The inverse of `b` in GF(2^8), `{00}` for `{00}`: `b^254` by a fixed chain of four products
/// and seven squarings.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == gf_inv(b),
))]
#[inline(always)]
fn inv(b: u8) -> u8 {
    let b2 = mul(b, b);
    let b3 = mul(b2, b);
    let b6 = mul(b3, b3);
    let b12 = mul(b6, b6);
    let b15 = mul(b12, b3);
    let b30 = mul(b15, b15);
    let b60 = mul(b30, b30);
    let b120 = mul(b60, b60);
    let b126 = mul(b120, b6);
    let b127 = mul(b126, b);
    let b254 = mul(b127, b127);
    proof! {
        lemma_chain_product(b, b2, b3, b6, b12, b15, b30, b60, b120, b126, b127, b254);
        lemma_is_the_inverse(b, b254);
    }
    b254
}

/// `SBox(b)`: the inverse, then the affine map as the byte added to its rotations by one to
/// four bits and to `{63}`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == sbox(b),
))]
#[inline(always)]
#[allow(clippy::manual_rotate)] // the form vstd reads, which has no contract for `rotate_left`
pub(crate) fn sub_byte(b: u8) -> u8 {
    let x = inv(b);
    proof! {
        reveal(sbox);
        lemma_affine(x);
    }
    x ^ ((x << 1) | (x >> 7))
        ^ ((x << 2) | (x >> 6))
        ^ ((x << 3) | (x >> 5))
        ^ ((x << 4) | (x >> 4))
        ^ 0x63
}

/// `SubBytes()`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(state)@ == sub_bytes(old(state)@),
))]
#[inline(always)]
pub(crate) fn sub_bytes_in_place(state: &mut [u8; BLOCK_LEN]) {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> #[trigger] state@[j] == sbox(old(state)@[j]),
            forall|j: int| i <= j < 16 ==> #[trigger] state@[j] == old(state)@[j],
        decreases 16 - i,
    ))]
    while i < BLOCK_LEN {
        state[i] = sub_byte(state[i]);
        i += 1;
    }
    proof! {
        assert(state@ =~= sub_bytes(old(state)@));
    }
}

/// `ShiftRows()`: row `r` of the state rotated left by `r` columns.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(state)@ == shift_rows(old(state)@),
))]
#[inline(always)]
#[allow(clippy::manual_swap)] // the form vstd reads, which has no contract for `swap`
pub(crate) fn shift_rows_in_place(state: &mut [u8; BLOCK_LEN]) {
    let t = state[1];
    state[1] = state[5];
    state[5] = state[9];
    state[9] = state[13];
    state[13] = t;
    let t = state[2];
    state[2] = state[10];
    state[10] = t;
    let t = state[6];
    state[6] = state[14];
    state[14] = t;
    let t = state[15];
    state[15] = state[11];
    state[11] = state[7];
    state[7] = state[3];
    state[3] = t;
    proof! {
        assert(state@ =~= shift_rows(old(state)@));
    }
}

/// `MixColumns()`, column by column.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(state)@ == mix_columns(old(state)@),
))]
#[inline(always)]
pub(crate) fn mix_columns_in_place(state: &mut [u8; BLOCK_LEN]) {
    let mut c = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= 4,
            forall|j: int| 0 <= j < 4 * c ==> #[trigger] state@[j] == mix_columns(old(state)@)[j],
            forall|j: int| 4 * c <= j < 16 ==> #[trigger] state@[j] == old(state)@[j],
        decreases 4 - c,
    ))]
    while c < 4 {
        let s0 = state[4 * c];
        let s1 = state[4 * c + 1];
        let s2 = state[4 * c + 2];
        let s3 = state[4 * c + 3];
        let d0 = xtime(s0);
        let d1 = xtime(s1);
        let d2 = xtime(s2);
        let d3 = xtime(s3);
        proof! {
            lemma_mul_2_3(s0);
            lemma_mul_2_3(s1);
            lemma_mul_2_3(s2);
            lemma_mul_2_3(s3);
        }
        state[4 * c] = d0 ^ (d1 ^ s1) ^ s2 ^ s3;
        state[4 * c + 1] = s0 ^ d1 ^ (d2 ^ s2) ^ s3;
        state[4 * c + 2] = s0 ^ s1 ^ d2 ^ (d3 ^ s3);
        state[4 * c + 3] = (d0 ^ s0) ^ s1 ^ s2 ^ d3;
        proof! {
            assert(state@[4 * c as int] == mix_column(0, s0, s1, s2, s3));
            assert(state@[4 * c + 1] == mix_column(1, s0, s1, s2, s3));
            assert(state@[4 * c + 2] == mix_column(2, s0, s1, s2, s3));
            assert(state@[4 * c + 3] == mix_column(3, s0, s1, s2, s3));
        }
        c += 1;
    }
    proof! {
        assert(state@ =~= mix_columns(old(state)@));
    }
}

/// `AddRoundKey()` with the key of `round`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        round <= 10,
    ensures
        final(state)@ == add_round_key(old(state)@, round_key(schedule@, round as nat)),
))]
#[inline(always)]
pub(crate) fn add_round_key_in_place(
    state: &mut [u8; BLOCK_LEN],
    schedule: &[u8; SCHEDULE_LEN],
    round: usize,
) {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            round <= 10,
            forall|j: int|
                0 <= j < i ==> #[trigger] state@[j] == old(state)@[j] ^ schedule@[16 * round + j],
            forall|j: int| i <= j < 16 ==> #[trigger] state@[j] == old(state)@[j],
        decreases 16 - i,
    ))]
    while i < BLOCK_LEN {
        state[i] ^= schedule[BLOCK_LEN * round + i];
        i += 1;
    }
    proof! {
        assert(state@ =~= add_round_key(old(state)@, round_key(schedule@, round as nat)));
    }
}

/// `Cipher()` at `Nr = 10`, in place: the block becomes its encryption under the schedule.
///
/// The block is the working state, so that no local here holds what the key determines.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(block)@ == cipher(old(block)@, 10, schedule@),
))]
#[inline(never)]
pub(crate) fn encrypt_in_place(schedule: &[u8; SCHEDULE_LEN], block: &mut [u8; BLOCK_LEN]) {
    add_round_key_in_place(block, schedule, 0);
    let mut round = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= round <= 10,
            block@ == rounds(old(block)@, schedule@, (round - 1) as nat),
        decreases 10 - round,
    ))]
    while round < ROUNDS {
        sub_bytes_in_place(block);
        shift_rows_in_place(block);
        mix_columns_in_place(block);
        add_round_key_in_place(block, schedule, round);
        round += 1;
    }
    sub_bytes_in_place(block);
    shift_rows_in_place(block);
    add_round_key_in_place(block, schedule, ROUNDS);
}

/// `KeyExpansion()` at `Nk = 4`, `Nr = 10`: the schedule of `key`, written over `schedule`. The
/// one byte of `Rcon` that is not zero is doubled from round to round.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(schedule)@ == schedule_128(key@),
))]
#[inline(never)]
pub(crate) fn expand(key: &[u8; KEY_LEN], schedule: &mut [u8; SCHEDULE_LEN]) {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 16,
            forall|j: int| 0 <= j < i ==> #[trigger] schedule@[j] == key@[j],
        decreases 16 - i,
    ))]
    while i < KEY_LEN {
        schedule[i] = key[i];
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < 16 implies #[trigger] schedule@[j] == word_byte(key@, j) by {
            lemma_key_byte(key@, j);
        }
    }
    let mut rc = 1u8;
    let mut r = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= r <= 11,
            rc == x_pow((r - 1) as nat),
            forall|j: int| 0 <= j < 16 * r ==> #[trigger] schedule@[j] == word_byte(key@, j),
        decreases 11 - r,
    ))]
    while r <= ROUNDS {
        let at = BLOCK_LEN * r;
        proof_decl! {
            let ghost before = schedule@;
        }
        // w[4r]: the word before it rotated, substituted and added to Rcon[r], then to w[4r - 4].
        let t0 = sub_byte(schedule[at - 3]) ^ rc;
        let t1 = sub_byte(schedule[at - 2]);
        let t2 = sub_byte(schedule[at - 1]);
        let t3 = sub_byte(schedule[at - 4]);
        schedule[at] = schedule[at - 16] ^ t0;
        schedule[at + 1] = schedule[at - 15] ^ t1;
        schedule[at + 2] = schedule[at - 14] ^ t2;
        schedule[at + 3] = schedule[at - 13] ^ t3;
        proof! {
            lemma_first_word(key@, r as int, before, schedule@, rc);
        }
        // w[4r + 1], w[4r + 2], w[4r + 3]: each the word before it added to the word four before.
        let mut k = 4usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                4 <= k <= 16,
                1 <= r <= 10,
                at == 16 * r,
                forall|j: int| 0 <= j < at + k ==> #[trigger] schedule@[j] == word_byte(key@, j),
            decreases 16 - k,
        ))]
        while k < BLOCK_LEN {
            proof_decl! {
                let ghost mid = schedule@;
            }
            schedule[at + k] = schedule[at + k - 16] ^ schedule[at + k - 4];
            proof! {
                assert((at + k) / 4 == 4 * r + k / 4 && 1 <= k / 4 <= 3);
                lemma_next_byte(key@, (at + k) as int);
                assert(forall|t: int| 0 <= t < at + k ==> #[trigger] schedule@[t] == mid[t]);
            }
            k += 1;
        }
        rc = xtime(rc);
        r += 1;
    }
    proof! {
        lemma_schedule(key@, schedule@);
    }
}

