//! Sums, the bits of an integer, and 16-bit strings.

use super::super::spec::bits::*;
use super::super::spec::kernels::word;
use super::super::spec::sum;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// Sums of terms that agree are equal.
pub(crate) proof fn lemma_sum_ext(n: nat, f: spec_fn(int) -> int, g: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k),
    ensures
        sum(n, f) == sum(n, g),
    decreases n,
{
    if n > 0 {
        lemma_sum_ext((n - 1) as nat, f, g);
    }
}

/// The first `n` bits of `x`, with their weights, add up to `x mod 2^n`.
pub(crate) proof fn lemma_sum_of_bits(x: int, n: nat, f: spec_fn(int) -> int)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == bit(x, k) * pow2(k as nat),
    ensures
        sum(n, f) == x % pow2(n) as int,
    decreases n,
{
    if n == 0 {
        lemma2_to64();
    } else {
        let m = (n - 1) as nat;
        lemma_sum_of_bits(x, m, f);
        lemma_pow2_pos(m);
        lemma_pow2_unfold(n);
        let d = pow2(m) as int;
        assert(f(m as int) == bit(x, m as int) * d);
        let (a, r) = (x / d, x % d);
        lemma_fundamental_div_mod(x, d);
        lemma_mod_bound(x, d);
        let (h, b) = (a / 2, a % 2);
        assert(x == h * (2 * d) + (b * d + r) && 0 <= b * d + r < 2 * d) by (nonlinear_arith)
            requires
                x == d * a + r,
                a == 2 * h + b,
                0 <= b < 2,
                0 <= r < d,
        ;
        lemma_fundamental_div_mod_converse(x, 2 * d, h, b * d + r);
    }
}

/// Adding a multiple of `2^m` changes no bit below `m`.
pub(crate) proof fn lemma_bit_add_multiple(x: int, y: int, m: nat, k: int)
    requires
        0 <= k < m,
    ensures
        bit(x + pow2(m) * y, k) == bit(x, k),
{
    let rest = (m - k - 1) as nat;
    lemma_pow2_adds(k as nat, rest + 1);
    lemma_pow2_unfold(rest + 1);
    lemma_pow2_pos(k as nat);
    let (d, e) = (pow2(k as nat), pow2(rest) as int);
    let j = 2 * (e * y);
    assert(pow2(m) * y == j * d) by (nonlinear_arith)
        requires
            pow2(m) == d * (2 * e),
            j == 2 * (e * y),
    ;
    lemma_hoist_over_denominator(x, j, d);
}

/// Bit `m + k` of `x` is bit `k` of `x / 2^m`.
pub(crate) proof fn lemma_bit_of_quotient(x: int, m: nat, k: int)
    requires
        0 <= x,
        0 <= k,
    ensures
        bit(x, m + k) == bit(x / pow2(m) as int, k),
{
    lemma_pow2_adds(m, k as nat);
    lemma_pow2_pos(m);
    lemma_pow2_pos(k as nat);
    lemma_div_denominator(x, pow2(m) as int, pow2(k as nat) as int);
}

/// The bits of a word are the bits of its two bytes.
pub(crate) proof fn lemma_bit_of_word(o: Seq<u8>, i: int, k: int)
    requires
        0 <= k < 8,
    ensures
        bit(word(o, i), k) == bit(o[2 * i] as int, k),
        bit(word(o, i), 8 + k) == bit(o[2 * i + 1] as int, k),
{
    lemma2_to64();
    let (low, high) = (o[2 * i] as int, o[2 * i + 1] as int);
    lemma_bit_add_multiple(low, high, 8, k);
    assert(pow2(8) * high == 256 * high);
    lemma_bit_of_quotient(word(o, i), 8, k);
    assert((low + 256 * high) / 256 == high);
}

/// The 16-bit strings of a byte array are the strings of its words.
pub(crate) proof fn lemma_strings_of_words(o: Seq<u8>, i: int)
    requires
        0 <= i,
        2 * i + 2 <= o.len(),
    ensures
        strings16(bits(o)).len() == o.len() / 2,
        strings16(bits(o))[i] == string16(word(o, i)),
{
    reveal(strings16);
    reveal(bits);
    let r = strings16(bits(o))[i];
    assert forall|k: int| 0 <= k < 16 implies #[trigger] r[k] == string16(word(o, i))[k] by {
        let t = 16 * i + k;
        assert(r[k] == bit(o[t / 8] as int, t % 8));
        if k < 8 {
            lemma_bit_of_word(o, i, k);
            assert(t / 8 == 2 * i && t % 8 == k);
        } else {
            lemma_bit_of_word(o, i, k - 8);
            assert(t / 8 == 2 * i + 1 && t % 8 == k - 8);
        }
    }
    assert(r =~= string16(word(o, i)));
}

/// The number of 16-bit strings in a byte array.
pub(crate) proof fn lemma_strings_len(o: Seq<u8>)
    ensures
        strings16(bits(o)).len() == o.len() / 2,
{
    reveal(strings16);
    reveal(bits);
}

/// A string of the low bits of `x` is the unsigned integer `x mod 2^|b|`.
pub(crate) proof fn lemma_unsigned(b: Bits, x: int)
    requires
        forall|k: int| 0 <= k < b.len() ==> #[trigger] b[k] == bit(x, k),
    ensures
        unsigned(b) == x % pow2(b.len()) as int,
{
    lemma_sum_of_bits(x, b.len(), |k: int| b[k] * pow2(k as nat));
}

/// The string of a word, read as an unsigned and as a signed integer.
pub(crate) proof fn lemma_string16_value(w: int)
    requires
        0 <= w < 0x1_0000,
    ensures
        unsigned(string16(w)) == w,
        signed(string16(w)) == if w < 0x8000 { w } else { w - 0x1_0000 },
{
    lemma2_to64();
    let b = string16(w);
    lemma_unsigned(b, w);
    assert(pow2(b.len()) == 0x1_0000);
    lemma_small_mod(w as nat, 0x1_0000);
    lemma_unsigned(b.drop_last(), w);
    let top = (w / 0x8000) % 2;
    assert(b.last() == top);
    assert(signed(b) == -top * 0x8000 + w % 0x8000);
}

/// A byte of a bit string whose eight bits are the low bits of `v`.
pub(crate) proof fn lemma_byte_of_bits(b: Bits, j: int, v: int)
    requires
        0 <= j < b.len() / 8,
        0 <= v < 256,
        forall|k: int| 0 <= k < 8 ==> b[8 * j + k] == #[trigger] bit(v, k),
    ensures
        bytes(b).len() == b.len() / 8,
        bytes(b)[j] == v,
{
    reveal(bytes);
    lemma2_to64();
    let f = |k: int| b[8 * j + k] * pow2(k as nat);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] f(k) == bit(v, k) * pow2(k as nat) by {
        assert(b[8 * j + k] == bit(v, k));
    }
    lemma_sum_of_bits(v, 8, f);
    assert(bytes(b)[j] == sum(8, f) as u8);
}

/// The two bytes of a 16-bit string.
pub(crate) proof fn lemma_bytes_of_string16(x: int)
    requires
        0 <= x < 0x1_0000,
    ensures
        bytes(string16(x)) == seq![(x % 256) as u8, (x / 256) as u8],
{
    let o = seq![(x % 256) as u8, (x / 256) as u8];
    let b = string16(x);
    assert(word(o, 0) == x);
    assert forall|k: int| 0 <= k < 8 implies b[8 * 0 + k] == #[trigger] bit(o[0] as int, k) by {
        lemma_bit_of_word(o, 0, k);
    }
    assert forall|k: int| 0 <= k < 8 implies b[8 * 1 + k] == #[trigger] bit(o[1] as int, k) by {
        lemma_bit_of_word(o, 0, k);
    }
    lemma_byte_of_bits(b, 0, o[0] as int);
    lemma_byte_of_bits(b, 1, o[1] as int);
    assert(bytes(b) =~= o);
}

} // verus!
