//! FIPS 197 (the 2023 update), transcribed: the GF(2^8) arithmetic of section 4,
//! `KeyExpansion()` of section 5.2 and `Cipher()` of section 5.1, in the standard's names and
//! indices. The contracts of `portable` and the matrix generator of `crate::frodo::spec` are
//! stated over it.
//!
//! A byte's bit `i` is the coefficient of `x^i`; the state byte `s[r, c]` is at index `r + 4c`.
//! The inverse of section 4.4 is stated by its definition, not as the power `b^254`.

use vstd::prelude::*;

verus! {

/// `xTimes(b)`, section 4.2: the product of `b` and `{02}`, a shift and, when the bit shifted out
/// is set, the reduction by `m(x) = x^8 + x^4 + x^3 + x + 1`, which adds `{1b}`.
#[verifier::inline]
pub open spec fn xtimes(b: u8) -> u8 {
    (b << 1u8) ^ (if b & 0x80u8 == 0u8 {
        0u8
    } else {
        0x1bu8
    })
}

/// The term of bit `i` of `c` in a product by `c`: `p` if the bit is set, `{00}` otherwise.
#[verifier::inline]
pub open spec fn term(c: u8, i: u8, p: u8) -> u8 {
    if (c >> i) & 1u8 == 1u8 {
        p
    } else {
        0u8
    }
}

/// The sum of eight terms, one per bit of `c`, over the eight multiples `x0` to `x7`.
#[verifier::inline]
pub open spec fn sum8(x0: u8, x1: u8, x2: u8, x3: u8, x4: u8, x5: u8, x6: u8, x7: u8, c: u8) -> u8 {
    term(c, 0, x0) ^ (term(c, 1, x1) ^ (term(c, 2, x2) ^ (term(c, 3, x3) ^ (term(c, 4, x4) ^ (term(
        c,
        5,
        x5,
    ) ^ (term(c, 6, x6) ^ term(c, 7, x7)))))))
}

/// The product of section 4.2 written out: the sum over the set bits `i` of `c` of `b • x^i`,
/// each `b • x^i` being `xTimes` of the one before it, as the standard's worked example
/// computes `{57} • {13}`.
#[verifier::inline]
pub open spec fn product(b: u8, c: u8) -> u8 {
    let x1 = xtimes(b);
    let x2 = xtimes(x1);
    let x3 = xtimes(x2);
    let x4 = xtimes(x3);
    let x5 = xtimes(x4);
    let x6 = xtimes(x5);
    let x7 = xtimes(x6);
    sum8(b, x1, x2, x3, x4, x5, x6, x7, c)
}

/// `b • c`, section 4.2: [`product`], opaque until a proof computes with the bits.
#[verifier::opaque]
pub open spec fn gf_mul(b: u8, c: u8) -> u8 {
    product(b, c)
}

/// Whether `c` is a multiplicative inverse of `b`, section 4.4: their product is `{01}`.
pub open spec fn is_inverse(b: u8, c: u8) -> bool {
    gf_mul(b, c) == 1u8
}

/// The multiplicative inverse of section 4.4, extended to `{00}` as section 5.1.1 extends it:
/// for `b` other than `{00}` the byte whose product with `b` is `{01}`, and `{00}` for `{00}`.
pub open spec fn gf_inv(b: u8) -> u8 {
    if b == 0u8 {
        0u8
    } else {
        choose|c: u8| is_inverse(b, c)
    }
}

/// Bit `i` of `b`, the standard's `b_i`.
#[verifier::inline]
pub open spec fn bit(b: u8, i: u8) -> u8 {
    (b >> i) & 1u8
}

/// Bit `i` of the affine transformation of `b`, section 5.1.1:
/// `b_i ⊕ b_{(i+4) mod 8} ⊕ b_{(i+5) mod 8} ⊕ b_{(i+6) mod 8} ⊕ b_{(i+7) mod 8} ⊕ c_i`
/// with `c = {63}`, the indices given here already reduced.
#[verifier::inline]
pub open spec fn affine_bit(b: u8, i: u8, i4: u8, i5: u8, i6: u8, i7: u8) -> u8 {
    bit(b, i) ^ bit(b, i4) ^ bit(b, i5) ^ bit(b, i6) ^ bit(b, i7) ^ bit(0x63u8, i)
}

/// The affine transformation over GF(2) of section 5.1.1, bit by bit.
#[verifier::inline]
pub open spec fn affine(b: u8) -> u8 {
    affine_bit(b, 0, 4, 5, 6, 7) | (affine_bit(b, 1, 5, 6, 7, 0) << 1u8) | (affine_bit(
        b,
        2,
        6,
        7,
        0,
        1,
    ) << 2u8) | (affine_bit(b, 3, 7, 0, 1, 2) << 3u8) | (affine_bit(b, 4, 0, 1, 2, 3) << 4u8) | (
    affine_bit(b, 5, 1, 2, 3, 4) << 5u8) | (affine_bit(b, 6, 2, 3, 4, 5) << 6u8) | (affine_bit(
        b,
        7,
        3,
        4,
        5,
        6,
    ) << 7u8)
}

/// `SBox(b)`, section 5.1.1: the inverse, then the affine transformation.
#[verifier::opaque]
pub open spec fn sbox(b: u8) -> u8 {
    affine(gf_inv(b))
}

/// `SubBytes()`, section 5.1.1: the S-box on each byte of the state.
pub open spec fn sub_bytes(s: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| sbox(s[i]))
}

/// `ShiftRows()`, section 5.1.2: `s'[r, c] = s[r, (c + r) mod 4]`.
pub open spec fn shift_rows(s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            {
                let r = i % 4;
                let c = i / 4;
                s[r + 4 * ((c + r) % 4)]
            },
    )
}

/// One byte of `MixColumns()`, section 5.1.3: row `r` of the section's four equations over the
/// column `s0`, `s1`, `s2`, `s3`.
pub open spec fn mix_column(r: int, s0: u8, s1: u8, s2: u8, s3: u8) -> u8 {
    if r == 0 {
        gf_mul(0x02u8, s0) ^ gf_mul(0x03u8, s1) ^ s2 ^ s3
    } else if r == 1 {
        s0 ^ gf_mul(0x02u8, s1) ^ gf_mul(0x03u8, s2) ^ s3
    } else if r == 2 {
        s0 ^ s1 ^ gf_mul(0x02u8, s2) ^ gf_mul(0x03u8, s3)
    } else {
        gf_mul(0x03u8, s0) ^ s1 ^ s2 ^ gf_mul(0x02u8, s3)
    }
}

/// `MixColumns()`, section 5.1.3: each column multiplied by the section's fixed matrix.
pub open spec fn mix_columns(s: Seq<u8>) -> Seq<u8> {
    Seq::new(
        16,
        |i: int|
            {
                let c = i / 4;
                mix_column(i % 4, s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3])
            },
    )
}

/// The sixteen bytes of the round key of `round`: the words `w[4 * round]` to
/// `w[4 * round + 3]`.
pub open spec fn round_key(w: Seq<u8>, round: nat) -> Seq<u8> {
    w.subrange(16 * round as int, 16 * round as int + 16)
}

/// `AddRoundKey()`, section 5.1.4: the round key's four words XORed into the four columns.
pub open spec fn add_round_key(s: Seq<u8>, k: Seq<u8>) -> Seq<u8> {
    Seq::new(16, |i: int| s[i] ^ k[i])
}

/// `RotWord()`, section 5.2: `[a0, a1, a2, a3]` to `[a1, a2, a3, a0]`.
pub open spec fn rot_word(w: Seq<u8>) -> Seq<u8> {
    Seq::new(4, |j: int| w[(j + 1) % 4])
}

/// `SubWord()`, section 5.2: the S-box on each byte of the word.
pub open spec fn sub_word(w: Seq<u8>) -> Seq<u8> {
    Seq::new(4, |j: int| sbox(w[j]))
}

/// The XOR of two words.
pub open spec fn xor_word(a: Seq<u8>, b: Seq<u8>) -> Seq<u8> {
    Seq::new(4, |j: int| a[j] ^ b[j])
}

/// `x^n` in GF(2^8): `{01}` multiplied `n` times by `{02}`.
pub open spec fn x_pow(n: nat) -> u8
    decreases n,
{
    if n == 0 {
        1u8
    } else {
        xtimes(x_pow((n - 1) as nat))
    }
}

/// `Rcon[j]`, section 5.2: the word `[x^(j-1), {00}, {00}, {00}]`, for `j` from 1.
pub open spec fn rcon(j: nat) -> Seq<u8> {
    Seq::new(
        4,
        |t: int|
            if t == 0 {
                x_pow((j - 1) as nat)
            } else {
                0u8
            },
    )
}

/// The word `w[i]` of `KeyExpansion()`, section 5.2, at `Nk = 4`. The first four words are the
/// key's own. Each later word is the XOR of the word four before it and of the word before it,
/// which at every fourth word first goes through `SubWord(RotWord())` and has `Rcon[i / 4]` added.
pub open spec fn key_word(key: Seq<u8>, i: nat) -> Seq<u8>
    decreases i,
{
    if i < 4 {
        key.subrange(4 * i as int, 4 * i as int + 4)
    } else {
        let prev = key_word(key, (i - 1) as nat);
        let temp = if i % 4 == 0 {
            xor_word(sub_word(rot_word(prev)), rcon(i / 4))
        } else {
            prev
        };
        xor_word(key_word(key, (i - 4) as nat), temp)
    }
}

/// `KeyExpansion()`, section 5.2, of a 16-byte key: the 44 words of the schedule at `Nr = 10`
/// (Table 3), as bytes.
pub open spec fn schedule_128(key: Seq<u8>) -> Seq<u8> {
    Seq::new(176, |i: int| key_word(key, (i / 4) as nat)[i % 4])
}

/// The state after round `round` of `Cipher()`, section 5.1, for the rounds before the last:
/// the input with the first round key added, then per round `SubBytes()`, `ShiftRows()`,
/// `MixColumns()` and the round's key.
pub open spec fn rounds(input: Seq<u8>, w: Seq<u8>, round: nat) -> Seq<u8>
    decreases round,
{
    if round == 0 {
        add_round_key(input, round_key(w, 0))
    } else {
        add_round_key(
            mix_columns(shift_rows(sub_bytes(rounds(input, w, (round - 1) as nat)))),
            round_key(w, round),
        )
    }
}

/// `Cipher()`, section 5.1, for `nr` from 1: `nr - 1` full rounds, then the last, which has no
/// `MixColumns()`.
pub open spec fn cipher(input: Seq<u8>, nr: nat, w: Seq<u8>) -> Seq<u8> {
    add_round_key(
        shift_rows(sub_bytes(rounds(input, w, (nr - 1) as nat))),
        round_key(w, nr),
    )
}

/// AES-128 of one block under a 16-byte key.
pub open spec fn aes(key: Seq<u8>, input: Seq<u8>) -> Seq<u8> {
    cipher(input, 10, schedule_128(key))
}

} // verus!
