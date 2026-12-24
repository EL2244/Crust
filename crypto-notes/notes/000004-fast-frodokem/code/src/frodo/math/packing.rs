//! The packed form of section 6.4, entry by entry.

use super::super::params::ParamSet;
use super::super::spec::bits::*;
use super::super::spec::codec::*;
use super::super::spec::kernels::word;
use super::super::spec::*;
use super::bits::*;
use super::inverse::over_zq;
use super::words::all_reduced;
use super::words::mat;
use crate::std_specs::be64_at;
use crate::std_specs::be64_byte;
use crate::sha3::spec::le64_at;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::bits::lemma_u64_shr_is_div;
use vstd::prelude::*;

verus! {

/// Bit `t` of `o` in the order of section 6.2.
pub(crate) open spec fn packed_bit(o: Seq<u8>, t: int) -> int {
    bit(o[t / 8] as int, 7 - t % 8)
}

/// Entry `e` of `o`, read as fields of `d` bits.
#[verifier::opaque]
pub(crate) open spec fn field(d: nat, o: Seq<u8>, e: int) -> int {
    sum(d, |k: int| packed_bit(o, e * d + k) * pow2((d - 1 - k) as nat))
}

/// `g(0) g(1) ... g(n - 1)` read as a binary number.
spec fn binary(g: spec_fn(int) -> int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        2 * binary(g, (n - 1) as nat) + g(n - 1)
    }
}

proof fn lemma_sum_is_binary(g: spec_fn(int) -> int, f: spec_fn(int) -> int, n: nat, m: nat)
    requires
        m <= n,
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k) * pow2((n - 1 - k) as nat),
    ensures
        sum(m, f) == binary(g, m) * pow2((n - m) as nat),
    decreases m,
{
    if m > 0 {
        let l = (m - 1) as nat;
        lemma_sum_is_binary(g, f, n, l);
        let w = pow2((n - m) as nat) as int;
        lemma_pow2_unfold((n - l) as nat);
        assert(f(l as int) == g(l as int) * w);
        let (a, b) = (binary(g, l), g(l as int));
        assert(a * (2 * w) + b * w == (2 * a + b) * w) by (nonlinear_arith);
    }
}

proof fn lemma_bit_of_double(a: int, b: int, j: int)
    requires
        0 <= a,
        0 <= b < 2,
        0 <= j,
    ensures
        bit(2 * a + b, j) == if j == 0 { b } else { bit(a, j - 1) },
{
    if j == 0 {
        lemma2_to64();
        assert((2 * a + b) / 1 == 2 * a + b);
    } else {
        lemma_pow2_unfold(j as nat);
        lemma_pow2_pos((j - 1) as nat);
        lemma_div_denominator(2 * a + b, 2, pow2((j - 1) as nat) as int);
        assert((2 * a + b) / 2 == a);
    }
}

proof fn lemma_binary_bits(g: spec_fn(int) -> int, n: nat)
    requires
        forall|k: int| 0 <= k < n ==> 0 <= #[trigger] g(k) < 2,
    ensures
        0 <= binary(g, n) < pow2(n),
        forall|j: int| 0 <= j < n ==> #[trigger] bit(binary(g, n), j) == g(n - 1 - j),
    decreases n,
{
    if n == 0 {
        lemma2_to64();
    } else {
        let l = (n - 1) as nat;
        lemma_binary_bits(g, l);
        lemma_pow2_unfold(n);
        assert forall|j: int| 0 <= j < n implies #[trigger] bit(binary(g, n), j) == g(n - 1 - j) by {
            lemma_bit_of_double(binary(g, l), g(l as int), j);
            if j > 0 {
                assert(bit(binary(g, l), j - 1) == g(l - 1 - (j - 1)));
            }
        }
    }
}

/// The sum of bits `g(k)` with weights `2^(n - 1 - k)` is below `2^n` and has those bits.
proof fn lemma_falling_sum(g: spec_fn(int) -> int, f: spec_fn(int) -> int, n: nat)
    requires
        forall|k: int| 0 <= k < n ==> 0 <= #[trigger] g(k) < 2,
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == g(k) * pow2((n - 1 - k) as nat),
    ensures
        0 <= sum(n, f) < pow2(n),
        forall|k: int| 0 <= k < n ==> bit(sum(n, f), n - 1 - k) == #[trigger] g(k),
{
    lemma_sum_is_binary(g, f, n, n);
    lemma_binary_bits(g, n);
    lemma2_to64();
    let (x, w) = (binary(g, n), pow2((n - n) as nat) as int);
    assert(x * w == x) by (nonlinear_arith)
        requires
            w == 1,
    ;
    assert(sum(n, f) == x);
    assert forall|k: int| 0 <= k < n implies bit(sum(n, f), n - 1 - k) == #[trigger] g(k) by {
        assert(bit(binary(g, n), n - 1 - k) == g(n - 1 - (n - 1 - k)));
    }
}

/// Numbers below `2^n` with the same bits are equal.
proof fn lemma_same_bits(x: int, y: int, n: nat)
    requires
        0 <= x < pow2(n),
        0 <= y < pow2(n),
        forall|j: int| 0 <= j < n ==> #[trigger] bit(x, j) == bit(y, j),
    ensures
        x == y,
{
    let f = |k: int| bit(x, k) * pow2(k as nat);
    lemma_sum_of_bits(x, n, f);
    lemma_sum_of_bits(y, n, f);
    lemma_small_mod(x as nat, pow2(n));
    lemma_small_mod(y as nat, pow2(n));
}

/// A field is below `2^d` and has the bits that it was read from.
proof fn lemma_field_bits(d: nat, o: Seq<u8>, e: int)
    ensures
        0 <= field(d, o, e) < pow2(d),
        forall|k: int| 0 <= k < d ==> bit(field(d, o, e), d - 1 - k) == #[trigger] packed_bit(o, e * d + k),
{
    reveal(field);
    let g = |k: int| packed_bit(o, e * d + k);
    let f = |k: int| packed_bit(o, e * d + k) * pow2((d - 1 - k) as nat);
    lemma_falling_sum(g, f, d);
    assert forall|k: int| 0 <= k < d implies bit(field(d, o, e), d - 1 - k) == #[trigger] packed_bit(o, e * d + k) by {
        assert(g(k) == packed_bit(o, e * d + k));
    }
}

/// A number below `2^d` with the bits of a field is the field.
proof fn lemma_field_is(d: nat, o: Seq<u8>, e: int, v: int)
    requires
        0 <= v < pow2(d),
        forall|k: int| 0 <= k < d ==> bit(v, d - 1 - k) == #[trigger] packed_bit(o, e * d + k),
    ensures
        field(d, o, e) == v,
{
    lemma_field_bits(d, o, e);
    assert forall|j: int| 0 <= j < d implies #[trigger] bit(v, j) == bit(field(d, o, e), j) by {
        let k = d - 1 - j;
        assert(bit(v, d - 1 - k) == packed_bit(o, e * d + k));
    }
    lemma_same_bits(v, field(d, o, e), d);
}

/// Index `a d + k` with `k < d` lies below `count d` and divides back.
proof fn lemma_index(a: int, k: int, d: int, count: int)
    requires
        0 <= a < count,
        0 <= k < d,
    ensures
        0 <= a * d + k < count * d,
        (a * d + k) / d == a,
        (a * d + k) % d == k,
{
    assert(0 <= a * d + k < count * d) by (nonlinear_arith)
        requires
            0 <= a < count,
            0 <= k < d,
    ;
    lemma_fundamental_div_mod_converse(a * d + k, d, a, k);
}

/// An index below `count d` is `a d + k` with `a < count` and `k < d`.
proof fn lemma_split(t: int, d: int, count: int)
    requires
        0 <= t < count * d,
        0 <= count,
        0 <= d,
    ensures
        0 < d,
        0 <= t / d < count,
        0 <= t % d < d,
        t == (t / d) * d + t % d,
{
    assert(0 < d) by (nonlinear_arith)
        requires
            0 <= t < count * d,
            0 <= d,
    ;
    lemma_fundamental_div_mod(t, d);
    lemma_mod_bound(t, d);
    let (a, k) = (t / d, t % d);
    assert(0 <= a < count && t == a * d + k) by (nonlinear_arith)
        requires
            t == d * a + k,
            0 <= k < d,
            0 <= t < count * d,
    ;
}

/// The entries of `Unpack` are the fields.
pub(crate) proof fn lemma_unpack_fields(p: Params, o: Seq<u8>, n1: nat, n2: nat)
    requires
        8 * o.len() == p.log_q * (n1 * n2),
    ensures
        unpack(p, o, n1, n2) == matrix(n1, n2, |i: int, j: int| field(p.log_q, o, i * n2 + j)),
{
    reveal(unpack);
    reveal(field);
    let d = p.log_q;
    let x = unpack(p, o, n1, n2);
    let y = matrix(n1, n2, |i: int, j: int| field(d, o, i * n2 + j));
    let b = pack_bits(o);
    assert forall|i: int| 0 <= i < n1 implies #[trigger] x[i] == y[i] by {
        assert forall|j: int| 0 <= j < n2 implies #[trigger] x[i][j] == y[i][j] by {
            let e = i * n2 + j;
            lemma_index(i, j, n2 as int, n1 as int);
            let f = |k: int| b[(i * n2 + j) * d + k] * pow2((d - 1 - k) as nat);
            let g = |k: int| packed_bit(o, e * d + k) * pow2((d - 1 - k) as nat);
            assert forall|k: int| 0 <= k < d implies #[trigger] f(k) == g(k) by {
                lemma_index(e, k, d as int, (n1 * n2) as int);
                assert((n1 * n2) * d == d * (n1 * n2)) by (nonlinear_arith);
            }
            lemma_sum_ext(d, f, g);
        }
        assert(x[i] =~= y[i]);
    }
    assert(x =~= y);
}

/// The bits of `Pack`.
proof fn lemma_pack_bits(p: Params, c: Matrix, n1: nat, n2: nat)
    requires
        (p.log_q * n1 * n2) % 8 == 0,
    ensures
        pack(p, c, n1, n2).len() == p.log_q * n1 * n2 / 8,
        forall|t: int| 0 <= t < p.log_q * n1 * n2 ==> #[trigger] packed_bit(pack(p, c, n1, n2), t) == bit(
            c[t / p.log_q as int / n2 as int][t / p.log_q as int % n2 as int],
            p.log_q - 1 - t % p.log_q as int,
        ),
{
    reveal(pack);
    let d = p.log_q;
    let b = Seq::new(
        p.log_q * n1 * n2,
        |t: int|
            {
                let (entry, k) = (t / p.log_q as int, t % p.log_q as int);
                let (i, j) = (entry / n2 as int, entry % n2 as int);
                bit(c[i][j], p.log_q - 1 - k)
            },
    );
    let o = pack(p, c, n1, n2);
    assert(o == pack_bytes(b));
    assert forall|t: int| 0 <= t < b.len() implies #[trigger] packed_bit(o, t) == b[t] by {
        lemma_byte_bits(b, t);
    }
}

/// Bit `t` of the bytes of `b` is `b[t]`.
proof fn lemma_byte_bits(b: Bits, t: int)
    requires
        b.len() % 8 == 0,
        0 <= t < b.len(),
        forall|s: int| 0 <= s < b.len() ==> 0 <= #[trigger] b[s] < 2,
    ensures
        packed_bit(pack_bytes(b), t) == b[t],
{
    let (j, r) = (t / 8, t % 8);
    let g = |k: int| b[8 * j + k];
    let f = |k: int| b[8 * j + k] * pow2((7 - k) as nat);
    lemma_falling_sum(g, f, 8);
    lemma2_to64();
    assert(pack_bytes(b)[j] == sum(8, f) as u8);
    assert(bit(sum(8, f), 8 - 1 - r) == g(r));
}

/// Bytes with the same bits are equal.
proof fn lemma_same_bytes(x: Seq<u8>, y: Seq<u8>)
    requires
        x.len() == y.len(),
        forall|t: int| 0 <= t < 8 * x.len() ==> #[trigger] packed_bit(x, t) == packed_bit(y, t),
    ensures
        x == y,
{
    assert forall|j: int| 0 <= j < x.len() implies #[trigger] x[j] == y[j] by {
        assert forall|k: int| 0 <= k < 8 implies #[trigger] bit(x[j] as int, k) == bit(y[j] as int, k) by {
            let t = 8 * j + 7 - k;
            assert(packed_bit(x, t) == packed_bit(y, t));
            assert(t / 8 == j && 7 - t % 8 == k);
        }
        lemma2_to64();
        lemma_same_bits(x[j] as int, y[j] as int, 8);
    }
    assert(x =~= y);
}

/// `Pack(Unpack(o)) = o`.
pub(crate) proof fn lemma_pack_of_unpack(p: Params, o: Seq<u8>, n1: nat, n2: nat)
    requires
        8 * o.len() == p.log_q * n1 * n2,
    ensures
        over_zq(p, unpack(p, o, n1, n2), n1, n2),
        pack(p, unpack(p, o, n1, n2), n1, n2) == o,
{
    let d = p.log_q;
    assert(d * n1 * n2 == d * (n1 * n2) && d * n1 * n2 == (n1 * n2) * d) by (nonlinear_arith);
    lemma_unpack_fields(p, o, n1, n2);
    let c = unpack(p, o, n1, n2);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 implies 0 <= #[trigger] c[i][j] < q(p) by {
        lemma_field_bits(d, o, i * n2 + j);
    }
    lemma_pack_bits(p, c, n1, n2);
    let again = pack(p, c, n1, n2);
    assert forall|t: int| 0 <= t < 8 * again.len() implies #[trigger] packed_bit(again, t) == packed_bit(o, t) by {
        lemma_split(t, d as int, (n1 * n2) as int);
        let (e, k) = (t / d as int, t % d as int);
        lemma_split(e, n2 as int, n1 as int);
        assert(c[e / n2 as int][e % n2 as int] == field(d, o, e));
        lemma_field_bits(d, o, e);
        assert(bit(field(d, o, e), d - 1 - k) == packed_bit(o, e * d + k));
    }
    lemma_same_bytes(again, o);
}

/// `Unpack(Pack(C)) = C`, for `C` over `Z_q` whose number of entries is a multiple of 8.
pub(crate) proof fn lemma_unpack_of_pack(p: Params, c: Matrix, n1: nat, n2: nat)
    requires
        over_zq(p, c, n1, n2),
        (n1 * n2) % 8 == 0,
    ensures
        pack(p, c, n1, n2).len() == p.log_q * n1 * n2 / 8,
        unpack(p, pack(p, c, n1, n2), n1, n2) == c,
{
    let d = p.log_q;
    let h = (n1 * n2) / 8;
    assert(d * n1 * n2 == d * (n1 * n2) && d * n1 * n2 == (n1 * n2) * d && d * n1 * n2 == 8 * (d * h)) by (nonlinear_arith)
        requires
            n1 * n2 == 8 * h,
    ;
    lemma_pack_bits(p, c, n1, n2);
    let o = pack(p, c, n1, n2);
    lemma_unpack_fields(p, o, n1, n2);
    let x = unpack(p, o, n1, n2);
    assert forall|i: int| 0 <= i < n1 implies #[trigger] x[i] == c[i] by {
        assert forall|j: int| 0 <= j < n2 implies #[trigger] x[i][j] == c[i][j] by {
            let e = i * n2 + j;
            lemma_index(i, j, n2 as int, n1 as int);
            assert forall|k: int| 0 <= k < d implies bit(c[i][j], d - 1 - k) == #[trigger] packed_bit(o, e * d + k) by {
                lemma_index(e, k, d as int, (n1 * n2) as int);
            }
            lemma_field_is(d, o, e, c[i][j]);
        }
        assert(x[i] =~= c[i]);
    }
    assert(x =~= c);
}

/// The first `count` words, reduced modulo `q`, are the fields of `o`.
pub(crate) open spec fn holds_fields(p: Params, words: Seq<u8>, o: Seq<u8>, count: int) -> bool {
    forall|e: int| 0 <= e < count ==> #[trigger] word(words, e) % q(p) == field(p.log_q, o, e)
}

/// Words that are the fields of `o` are `Unpack(o)`, and `o` is their `Pack`.
pub(crate) proof fn lemma_holds_fields(p: Params, words: Seq<u8>, o: Seq<u8>, n1: nat, n2: nat)
    requires
        8 * o.len() == p.log_q * (n1 * n2),
        holds_fields(p, words, o, (n1 * n2) as int),
    ensures
        mat(p, words, n1, n2) == unpack(p, o, n1, n2),
        o == pack(p, mat(p, words, n1, n2), n1, n2),
{
    reveal(mat);
    lemma_unpack_fields(p, o, n1, n2);
    let (x, y) = (mat(p, words, n1, n2), unpack(p, o, n1, n2));
    assert forall|i: int| 0 <= i < n1 implies #[trigger] x[i] == y[i] by {
        assert forall|j: int| 0 <= j < n2 implies #[trigger] x[i][j] == y[i][j] by {
            lemma_index(i, j, n2 as int, n1 as int);
        }
        assert(x[i] =~= y[i]);
    }
    assert(x =~= y);
    let d = p.log_q;
    assert(d * n1 * n2 == d * (n1 * n2)) by (nonlinear_arith);
    lemma_pack_of_unpack(p, o, n1, n2);
}

/// Words at the transposed places that are the fields of `o` are `Unpack(o, n, 8)^T`, and are
/// below `q` if `n` is `p.n`.
pub(crate) proof fn lemma_holds_transposed(p: Params, bt: Seq<u8>, o: Seq<u8>, n: nat)
    requires
        n > 0,
        8 * o.len() == p.log_q * (n * 8),
        forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n ==> #[trigger] word(bt, k * n + i) == field(p.log_q, o, 8 * i + k),
    ensures
        mat(p, bt, 8, n) == transpose(unpack(p, o, n, 8)),
        n == p.n ==> all_reduced(p, bt),
{
    assert(n == p.n ==> all_reduced(p, bt)) by {
        reveal(all_reduced);
        assert forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n implies #[trigger] word(bt, k * n + i) < q(p) by {
            lemma_field_bound(p.log_q, o, 8 * i + k);
        }
    }
    reveal(mat);
    reveal(transpose);
    lemma_unpack_fields(p, o, n, 8);
    let (x, y) = (mat(p, bt, 8, n), transpose(unpack(p, o, n, 8)));
    assert forall|k: int| 0 <= k < 8 implies #[trigger] x[k] == y[k] by {
        assert forall|i: int| 0 <= i < n implies #[trigger] x[k][i] == y[k][i] by {
            lemma_field_bits(p.log_q, o, 8 * i + k);
            lemma_small_mod(field(p.log_q, o, 8 * i + k) as nat, pow2(p.log_q));
            assert(word(bt, k * n + i) == field(p.log_q, o, 8 * i + k));
            assert(i * 8nat + k == 8 * i + k);
        }
        assert(x[k] =~= y[k]);
    }
    assert(x =~= y);
}

/// A bit of a machine word.
proof fn lemma_bit_u64(x: u64, k: u64)
    requires
        k < 64,
    ensures
        bit(x as int, k as int) == (x >> k) & 1,
{
    lemma_u64_shr_is_div(x, k);
    let y = x >> k;
    assert(y & 1 == y % 2) by (bit_vector);
}

/// A field of 16 bits is two bytes, the high one first.
pub(crate) proof fn lemma_field16(o: Seq<u8>, e: int)
    ensures
        field(16, o, e) == 256 * o[2 * e] + o[2 * e + 1],
{
    let (a, b) = (o[2 * e] as u64, o[2 * e + 1] as u64);
    let v = (256 * a + b) as u64;
    lemma2_to64();
    assert forall|k: int| 0 <= k < 16 implies bit(v as int, 16 - 1 - k) == #[trigger] packed_bit(o, e * 16nat + k) by {
        let s = (15 - k) as u64;
        lemma_bit_u64(v, s);
        let t = e * 16nat + k;
        if k < 8 {
            assert(t / 8 == 2 * e && t % 8 == k);
            lemma_bit_u64(a, (s - 8) as u64);
            assert((v >> s) & 1 == (a >> ((s - 8) as u64)) & 1) by (bit_vector)
                requires
                    a < 256,
                    b < 256,
                    v == 256 * a + b,
                    8 <= s < 16,
            ;
        } else {
            assert(t / 8 == 2 * e + 1 && t % 8 == k - 8);
            lemma_bit_u64(b, s);
            assert((v >> s) & 1 == (b >> s) & 1) by (bit_vector)
                requires
                    a < 256,
                    b < 256,
                    v == 256 * a + b,
                    s < 8,
            ;
        }
    }
    lemma_field_is(16, o, e, v as int);
}

/// Bit `s` from the top of the big-endian word at byte `a`.
proof fn lemma_be64_bit(o: Seq<u8>, a: int, s: u64)
    requires
        s < 64,
    ensures
        packed_bit(o, 8 * a + s) == (be64_at(o, a) >> ((63 - s) as u64)) & 1,
{
    let (b0, b1, b2, b3) = (o[a] as u64, o[a + 1] as u64, o[a + 2] as u64, o[a + 3] as u64);
    let (b4, b5, b6, b7) = (o[a + 4] as u64, o[a + 5] as u64, o[a + 6] as u64, o[a + 7] as u64);
    let w = be64_at(o, a);
    let (c, r) = (s / 8, s % 8);
    let (t, u) = ((63 - s) as u64, (7 - r) as u64);
    let x = o[a + c] as u64;
    assert((8 * a + s) / 8 == a + c && (8 * a + s) % 8 == r);
    lemma_bit_u64(x, u);
    assert((w >> t) & 1 == (x >> u) & 1) by (bit_vector)
        requires
            b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256,
            w == (b0 << 56u64) | (b1 << 48u64) | (b2 << 40u64) | (b3 << 32u64) | (b4 << 24u64) | (b5 << 16u64) | (b6 << 8u64) | b7,
            c < 8,
            u < 8,
            t == 8 * (7 - c) + u,
            c == 0 ==> x == b0,
            c == 1 ==> x == b1,
            c == 2 ==> x == b2,
            c == 3 ==> x == b3,
            c == 4 ==> x == b4,
            c == 5 ==> x == b5,
            c == 6 ==> x == b6,
            c == 7 ==> x == b7,
    ;
}

/// A field of 15 bits that lies in the big-endian word at byte `a`, `shift` bits above its end.
proof fn lemma_field15(o: Seq<u8>, e: int, a: int, shift: u64)
    requires
        shift <= 49,
        15 * e == 8 * a + 49 - shift,
    ensures
        field(15, o, e) == (be64_at(o, a) >> shift) & 0x7fff,
{
    let w = be64_at(o, a);
    let v = (w >> shift) & 0x7fff;
    lemma2_to64();
    assert(v < 0x8000) by (bit_vector)
        requires
            v == (w >> shift) & 0x7fff,
    ;
    assert forall|k: int| 0 <= k < 15 implies bit(v as int, 15 - 1 - k) == #[trigger] packed_bit(o, e * 15nat + k) by {
        let j = (14 - k) as u64;
        let s = (49 - shift + k) as u64;
        let t = (63 - s) as u64;
        lemma_bit_u64(v, j);
        lemma_be64_bit(o, a, s);
        assert(e * 15nat + k == 8 * a + s);
        assert((v >> j) & 1 == (w >> t) & 1) by (bit_vector)
            requires
                v == (w >> shift) & 0x7fff,
                j < 15,
                shift <= 49,
                t == shift + j,
        ;
    }
    lemma_field_is(15, o, e, v as int);
}

/// Quarter `l` of a machine word, from the low end.
pub(crate) open spec fn quarter(x: u64, l: int) -> u64 {
    (x >> ((16 * l) as u64)) & 0xffff
}

/// Field `l` of the four 15-bit fields in the low 60 bits of `r`, from the top.
pub(crate) open spec fn part15(r: u64, l: int) -> u64 {
    (r >> ((45 - 15 * l) as u64)) & 0x7fff
}

/// The eight fields in the 15 bytes of group `g`, from two overlapping big-endian words.
pub(crate) proof fn lemma_group15(o: Seq<u8>, g: int, high: u64, low: u64)
    requires
        high == be64_at(o, 15 * g) >> 4u64,
        low == be64_at(o, 15 * g + 7) & 0x0fff_ffff_ffff_ffff,
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] part15(high, l) == field(15, o, 8 * g + l),
        forall|l: int| 0 <= l < 4 ==> #[trigger] part15(low, l) == field(15, o, 8 * g + 4 + l),
{
    let (x, y) = (be64_at(o, 15 * g), be64_at(o, 15 * g + 7));
    assert forall|l: int| 0 <= l < 4 implies #[trigger] part15(high, l) == field(15, o, 8 * g + l) by {
        let (s, t) = ((45 - 15 * l) as u64, (49 - 15 * l) as u64);
        lemma_field15(o, 8 * g + l, 15 * g, t);
        assert((high >> s) & 0x7fff == (x >> t) & 0x7fff) by (bit_vector)
            requires
                high == x >> 4u64,
                s <= 45,
                t == s + 4,
        ;
    }
    assert forall|l: int| 0 <= l < 4 implies #[trigger] part15(low, l) == field(15, o, 8 * g + 4 + l) by {
        let s = (45 - 15 * l) as u64;
        lemma_field15(o, 8 * g + 4 + l, 15 * g + 7, s);
        assert((low >> s) & 0x7fff == (y >> s) & 0x7fff) by (bit_vector)
            requires
                low == y & 0x0fff_ffff_ffff_ffff,
                s <= 45,
        ;
    }
}

/// The fields of the first `g` groups depend on the bytes of those groups alone.
pub(crate) proof fn lemma_earlier_groups15(before: Seq<u8>, after: Seq<u8>, g: int)
    requires
        forall|j: int| 0 <= j < 15 * g ==> #[trigger] after[j] == before[j],
    ensures
        forall|e: int| 0 <= e < 8 * g ==> #[trigger] field(15, after, e) == field(15, before, e),
{
    assert forall|e: int| 0 <= e < 8 * g implies #[trigger] field(15, after, e) == field(15, before, e) by {
        let (h, l) = (e / 8, e % 8);
        let (x, y) = (be64_at(before, 15 * h) >> 4u64, be64_at(before, 15 * h + 7) & 0x0fff_ffff_ffff_ffff);
        assert(be64_at(after, 15 * h) == be64_at(before, 15 * h));
        assert(be64_at(after, 15 * h + 7) == be64_at(before, 15 * h + 7));
        lemma_group15(before, h, x, y);
        lemma_group15(after, h, x, y);
        if l < 4 {
            assert(part15(x, l) == field(15, before, 8 * h + l));
        } else {
            assert(part15(y, l - 4) == field(15, before, 8 * h + 4 + (l - 4)));
        }
    }
}

/// Words that are those of `o` with their bytes exchanged are the 16-bit fields of `o`.
pub(crate) proof fn lemma_swapped(p: Params, words: Seq<u8>, o: Seq<u8>, count: int)
    requires
        p.log_q == 16,
        forall|i: int| 0 <= i < count ==> #[trigger] word(words, i) == 256 * o[2 * i] + o[2 * i + 1],
    ensures
        holds_fields(p, words, o, count),
{
    lemma2_to64();
    assert forall|e: int| 0 <= e < count implies #[trigger] word(words, e) % q(p) == field(p.log_q, o, e) by {
        lemma_field16(o, e);
        assert(q(p) == 0x1_0000 && 0 <= word(words, e) < 0x1_0000);
    }
}

/// The quarters of a little-endian machine word are the words of its bytes.
pub(crate) proof fn lemma_quarters(m: Seq<u8>, i: int)
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(le64_at(m, 2 * i), l) == word(m, i + l),
{
    let a = 2 * i;
    let (b0, b1, b2, b3) = (m[a] as u64, m[a + 1] as u64, m[a + 2] as u64, m[a + 3] as u64);
    let (b4, b5, b6, b7) = (m[a + 4] as u64, m[a + 5] as u64, m[a + 6] as u64, m[a + 7] as u64);
    let w = le64_at(m, a);
    assert((w >> 0u64) & 0xffff == b0 + 256 * b1 && (w >> 16u64) & 0xffff == b2 + 256 * b3 && (w >> 32u64) & 0xffff == b4 + 256 * b5
        && (w >> 48u64) & 0xffff == b6 + 256 * b7) by (bit_vector)
        requires
            b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256,
            w == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
    ;
    assert forall|l: int| 0 <= l < 4 implies #[trigger] quarter(w, l) == word(m, i + l) by {
        assert(l == 0 || l == 1 || l == 2 || l == 3);
    }
}

/// Four fields of 16 bits from entry `e` on, from a little-endian load with each word's bytes
/// exchanged.
pub(crate) proof fn lemma_group16(o: Seq<u8>, e: int, x: u64, r: u64)
    requires
        x == le64_at(o, 2 * e),
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r, l) == 256 * (quarter(x, l) % 256) + quarter(x, l) / 256,
    ensures
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(r, l) == field(16, o, e + l),
{
    lemma_quarters(o, e);
    assert forall|l: int| 0 <= l < 4 implies #[trigger] quarter(r, l) == field(16, o, e + l) by {
        lemma_field16(o, e + l);
        let (a, b) = (o[2 * (e + l)] as int, o[2 * (e + l) + 1] as int);
        assert(quarter(x, l) == word(o, e + l));
        lemma_fundamental_div_mod_converse(a + 256 * b, 256, b, a);
    }
}

/// After a little-endian store at word `i`, four words are the quarters and the rest are as before.
pub(crate) proof fn lemma_stored(before: Seq<u8>, after: Seq<u8>, i: int, v: u64)
    requires
        0 <= i,
        2 * i + 8 <= before.len(),
        after.len() == before.len(),
        forall|j: int| 2 * i <= j < 2 * i + 8 ==> #[trigger] after[j] == ((v >> ((8 * (j - 2 * i)) as u64)) & 0xff) as u8,
        forall|j: int| 0 <= j < before.len() && !(2 * i <= j < 2 * i + 8) ==> #[trigger] after[j] == before[j],
    ensures
        forall|e: int| i <= e < i + 4 ==> #[trigger] word(after, e) == quarter(v, e - i),
        forall|e: int| 0 <= e && 2 * e + 2 <= before.len() && !(i <= e < i + 4) ==> #[trigger] word(after, e) == word(before, e),
{
    assert forall|e: int| i <= e < i + 4 implies #[trigger] word(after, e) == quarter(v, e - i) by {
        let s = (16 * (e - i)) as u64;
        let t = (s + 8) as u64;
        let (x, y) = ((v >> s) & 0xff, (v >> t) & 0xff);
        assert(x < 256 && y < 256 && (v >> s) & 0xffff == x + 256 * y) by (bit_vector)
            requires
                s <= 48,
                t == s + 8,
                x == (v >> s) & 0xff,
                y == (v >> t) & 0xff,
        ;
        assert(after[2 * e] == x as u8 && after[2 * e + 1] == y as u8);
    }
}

/// The number of bits in `count` packed entries.
pub(crate) proof fn lemma_width(set: ParamSet, count: nat)
    ensures
        params(set).log_q * count == if set.level is N640 { 15 * count } else { 16 * count },
{
    let d = params(set).log_q;
    assert((d == 15 ==> d * count == 15 * count) && (d == 16 ==> d * count == 16 * count)) by (nonlinear_arith);
}

/// A field is below `2^d`.
pub(crate) proof fn lemma_field_bound(d: nat, o: Seq<u8>, e: int)
    ensures
        0 <= field(d, o, e) < pow2(d),
{
    lemma_field_bits(d, o, e);
}

/// The quarters of `r` are quarter `l` of `a`, `b`, `c` and `d`.
pub(crate) open spec fn is_column(r: u64, a: u64, b: u64, c: u64, d: u64, l: int) -> bool {
    &&& quarter(r, 0) == quarter(a, l)
    &&& quarter(r, 1) == quarter(b, l)
    &&& quarter(r, 2) == quarter(c, l)
    &&& quarter(r, 3) == quarter(d, l)
}

/// Two rounds of exchanges transpose four rows of four words.
pub(crate) proof fn lemma_transpose4(a: u64, b: u64, c: u64, d: u64, t0: u64, t1: u64, t2: u64, t3: u64)
    requires
        t0 == (a & 0x0000_ffff_0000_ffff) | ((b & 0x0000_ffff_0000_ffff) << 16u64),
        t1 == ((a >> 16u64) & 0x0000_ffff_0000_ffff) | (b & !0x0000_ffff_0000_ffffu64),
        t2 == (c & 0x0000_ffff_0000_ffff) | ((d & 0x0000_ffff_0000_ffff) << 16u64),
        t3 == ((c >> 16u64) & 0x0000_ffff_0000_ffff) | (d & !0x0000_ffff_0000_ffffu64),
    ensures
        is_column((t0 & 0xffff_ffff) | (t2 << 32u64), a, b, c, d, 0),
        is_column((t1 & 0xffff_ffff) | (t3 << 32u64), a, b, c, d, 1),
        is_column((t0 >> 32u64) | (t2 & 0xffff_ffff_0000_0000), a, b, c, d, 2),
        is_column((t1 >> 32u64) | (t3 & 0xffff_ffff_0000_0000), a, b, c, d, 3),
{
    let r0 = (t0 & 0xffff_ffff) | (t2 << 32u64);
    assert((r0 >> 0u64) & 0xffff == (a >> 0u64) & 0xffff && (r0 >> 16u64) & 0xffff == (b >> 0u64) & 0xffff
        && (r0 >> 32u64) & 0xffff == (c >> 0u64) & 0xffff && (r0 >> 48u64) & 0xffff == (d >> 0u64) & 0xffff) by (bit_vector)
        requires
            t0 == (a & 0x0000_ffff_0000_ffff) | ((b & 0x0000_ffff_0000_ffff) << 16u64),
            t2 == (c & 0x0000_ffff_0000_ffff) | ((d & 0x0000_ffff_0000_ffff) << 16u64),
            r0 == (t0 & 0xffff_ffff) | (t2 << 32u64),
    ;
    let r1 = (t1 & 0xffff_ffff) | (t3 << 32u64);
    assert((r1 >> 0u64) & 0xffff == (a >> 16u64) & 0xffff && (r1 >> 16u64) & 0xffff == (b >> 16u64) & 0xffff
        && (r1 >> 32u64) & 0xffff == (c >> 16u64) & 0xffff && (r1 >> 48u64) & 0xffff == (d >> 16u64) & 0xffff) by (bit_vector)
        requires
            t1 == ((a >> 16u64) & 0x0000_ffff_0000_ffff) | (b & !0x0000_ffff_0000_ffffu64),
            t3 == ((c >> 16u64) & 0x0000_ffff_0000_ffff) | (d & !0x0000_ffff_0000_ffffu64),
            r1 == (t1 & 0xffff_ffff) | (t3 << 32u64),
    ;
    let r2 = (t0 >> 32u64) | (t2 & 0xffff_ffff_0000_0000);
    assert((r2 >> 0u64) & 0xffff == (a >> 32u64) & 0xffff && (r2 >> 16u64) & 0xffff == (b >> 32u64) & 0xffff
        && (r2 >> 32u64) & 0xffff == (c >> 32u64) & 0xffff && (r2 >> 48u64) & 0xffff == (d >> 32u64) & 0xffff) by (bit_vector)
        requires
            t0 == (a & 0x0000_ffff_0000_ffff) | ((b & 0x0000_ffff_0000_ffff) << 16u64),
            t2 == (c & 0x0000_ffff_0000_ffff) | ((d & 0x0000_ffff_0000_ffff) << 16u64),
            r2 == (t0 >> 32u64) | (t2 & 0xffff_ffff_0000_0000),
    ;
    let r3 = (t1 >> 32u64) | (t3 & 0xffff_ffff_0000_0000);
    assert((r3 >> 0u64) & 0xffff == (a >> 48u64) & 0xffff && (r3 >> 16u64) & 0xffff == (b >> 48u64) & 0xffff
        && (r3 >> 32u64) & 0xffff == (c >> 48u64) & 0xffff && (r3 >> 48u64) & 0xffff == (d >> 48u64) & 0xffff) by (bit_vector)
        requires
            t1 == ((a >> 16u64) & 0x0000_ffff_0000_ffff) | (b & !0x0000_ffff_0000_ffffu64),
            t3 == ((c >> 16u64) & 0x0000_ffff_0000_ffff) | (d & !0x0000_ffff_0000_ffffu64),
            r3 == (t1 >> 32u64) | (t3 & 0xffff_ffff_0000_0000),
    ;
}

/// A field of a window of `o` that starts at field `base`.
proof fn lemma_field_window(d: nat, o: Seq<u8>, w: Seq<u8>, at: int, base: int, e: int)
    requires
        0 <= at,
        at + w.len() <= o.len(),
        w == o.subrange(at, at + w.len()),
        8 * at == base * d,
        0 <= e * d,
        e * d + d <= 8 * w.len(),
    ensures
        field(d, w, e) == field(d, o, base + e),
{
    lemma_field_bits(d, w, e);
    assert((base + e) * d == base * d + e * d) by (nonlinear_arith);
    assert forall|k: int| 0 <= k < d implies bit(field(d, w, e), d - 1 - k) == #[trigger] packed_bit(o, (base + e) * d + k) by {
        let t = e * d + k;
        assert(bit(field(d, w, e), d - 1 - k) == packed_bit(w, e * d + k));
        assert((8 * at + t) / 8 == at + t / 8 && (8 * at + t) % 8 == t % 8);
    }
    lemma_field_is(d, o, base + e, field(d, w, e));
}

/// With rows `4 i` to `4 i + 3` packed in `w`, the quarters of `r` are their entries in column `k`.
pub(crate) proof fn lemma_column(d: nat, o: Seq<u8>, w: Seq<u8>, i: int, r: u64, a: u64, b: u64, c: u64, e: u64, l: int, k: int)
    requires
        d == 15 || d == 16,
        0 <= i,
        0 <= k < 8,
        4 * d * i + 4 * d <= o.len(),
        w == o.subrange(4 * d * i, 4 * d * i + 4 * d),
        is_column(r, a, b, c, e, l),
        quarter(a, l) == field(d, w, k),
        quarter(b, l) == field(d, w, 8 + k),
        quarter(c, l) == field(d, w, 16 + k),
        quarter(e, l) == field(d, w, 24 + k),
    ensures
        forall|t: int| 0 <= t < 4 ==> #[trigger] quarter(r, t) == field(d, o, 8 * (4 * i + t) + k),
{
    let at = 4 * d * i;
    assert forall|t: int| 0 <= t < 4 implies #[trigger] quarter(r, t) == field(d, o, 8 * (4 * i + t) + k) by {
        let x = 8 * t + k;
        assert(0 <= at && 8 * at == (32 * i) * d && 0 <= x * d && x * d + d <= 32 * d) by (nonlinear_arith)
            requires
                at == 4 * d * i,
                0 <= i,
                0 <= x < 32,
        ;
        lemma_field_window(d, o, w, at, 32 * i, x);
        assert(t == 0 || t == 1 || t == 2 || t == 3);
    }
}

/// The first `count` words of `row` are column `k` of the matrix of 8 columns packed in `o`.
#[verifier::opaque]
pub(crate) open spec fn is_column_upto(row: Seq<u8>, d: nat, o: Seq<u8>, k: int, count: int) -> bool {
    forall|j: int| 0 <= j < count ==> #[trigger] word(row, j) == field(d, o, 8 * j + k)
}

/// A store of four entries extends the row.
pub(crate) proof fn lemma_column_stored(before: Seq<u8>, after: Seq<u8>, d: nat, o: Seq<u8>, k: int, i: int, v: u64)
    requires
        0 <= i,
        2 * i + 8 <= before.len(),
        after.len() == before.len(),
        forall|j: int| 2 * i <= j < 2 * i + 8 ==> #[trigger] after[j] == ((v >> ((8 * (j - 2 * i)) as u64)) & 0xff) as u8,
        forall|j: int| 0 <= j < before.len() && !(2 * i <= j < 2 * i + 8) ==> #[trigger] after[j] == before[j],
        is_column_upto(before, d, o, k, i),
        forall|l: int| 0 <= l < 4 ==> #[trigger] quarter(v, l) == field(d, o, 8 * (i + l) + k),
    ensures
        is_column_upto(after, d, o, k, i + 4),
{
    reveal(is_column_upto);
    lemma_stored(before, after, i, v);
    assert forall|j: int| 0 <= j < i + 4 implies #[trigger] word(after, j) == field(d, o, 8 * j + k) by {
        if j < i {
            assert(word(before, j) == field(d, o, 8 * j + k));
        } else {
            assert(quarter(v, j - i) == field(d, o, 8 * (i + (j - i)) + k));
        }
    }
}

/// The eight columns, one after another, are `Unpack(o, n, 8)^T`, below `q` if `n` is `p.n`.
pub(crate) proof fn lemma_columns(p: Params, bt: Seq<u8>, o: Seq<u8>, n: nat, rows: Seq<Seq<u8>>)
    requires
        n > 0,
        8 * o.len() == p.log_q * (n * 8),
        rows.len() == 8,
        bt == rows[0] + (rows[1] + (rows[2] + (rows[3] + (rows[4] + (rows[5] + (rows[6] + rows[7])))))),
        forall|k: int| 0 <= k < 8 ==> (#[trigger] rows[k]).len() == 2 * n && is_column_upto(rows[k], p.log_q, o, k, n as int),
    ensures
        mat(p, bt, 8, n) == transpose(unpack(p, o, n, 8)),
        n == p.n ==> all_reduced(p, bt),
{
    assert forall|k: int, i: int| 0 <= k < 8 && 0 <= i < n implies #[trigger] word(bt, k * n + i) == field(p.log_q, o, 8 * i + k) by {
        let row = rows[k];
        assert(word(row, i) == field(p.log_q, o, 8 * i + k)) by {
            reveal(is_column_upto);
        }
        assert(rows[0].len() == 2 * n && rows[1].len() == 2 * n && rows[2].len() == 2 * n && rows[3].len() == 2 * n);
        assert(rows[4].len() == 2 * n && rows[5].len() == 2 * n && rows[6].len() == 2 * n && rows[7].len() == 2 * n);
        if k == 0 {
            assert(k * n == 0 * n);
        } else if k == 1 {
            assert(k * n == 1 * n);
        } else if k == 2 {
            assert(k * n == 2 * n);
        } else if k == 3 {
            assert(k * n == 3 * n);
        } else if k == 4 {
            assert(k * n == 4 * n);
        } else if k == 5 {
            assert(k * n == 5 * n);
        } else if k == 6 {
            assert(k * n == 6 * n);
        } else {
            assert(k * n == 7 * n);
        }
    }
    lemma_holds_transposed(p, bt, o, n);
}

/// The bytes of `x` in reverse order.
pub(crate) open spec fn reversed(x: u64) -> u64 {
    (x << 56u64) | ((x & 0xff00) << 40u64) | ((x & 0xff_0000) << 24u64) | ((x & 0xff00_0000) << 8u64)
        | ((x >> 8u64) & 0xff00_0000) | ((x >> 24u64) & 0xff_0000) | ((x >> 40u64) & 0xff00) | (x >> 56u64)
}

/// The little-endian bytes of `reversed(x)` are the big-endian bytes of `x`.
pub(crate) proof fn lemma_reversed_bytes(x: u64)
    ensures
        forall|k: int| 0 <= k < 8 ==> ((reversed(x) >> ((8 * k) as u64)) & 0xff) as u8 == #[trigger] be64_byte(x, k),
{
    let r = reversed(x);
    assert((r >> 0u64) & 0xff == x >> 56u64 && (r >> 8u64) & 0xff == (x >> 48u64) & 0xff && (r >> 16u64) & 0xff == (x >> 40u64) & 0xff
        && (r >> 24u64) & 0xff == (x >> 32u64) & 0xff && (r >> 32u64) & 0xff == (x >> 24u64) & 0xff && (r >> 40u64) & 0xff == (x >> 16u64) & 0xff
        && (r >> 48u64) & 0xff == (x >> 8u64) & 0xff && (r >> 56u64) & 0xff == x & 0xff) by (bit_vector)
        requires
            r == (x << 56u64) | ((x & 0xff00) << 40u64) | ((x & 0xff_0000) << 24u64) | ((x & 0xff00_0000) << 8u64)
                | ((x >> 8u64) & 0xff00_0000) | ((x >> 24u64) & 0xff_0000) | ((x >> 40u64) & 0xff00) | (x >> 56u64),
    ;
    assert forall|k: int| 0 <= k < 8 implies ((r >> ((8 * k) as u64)) & 0xff) as u8 == #[trigger] be64_byte(x, k) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5 || k == 6 || k == 7);
    }
}

/// A little-endian load, reversed, is the big-endian load.
pub(crate) proof fn lemma_reversed_load(m: Seq<u8>, a: int)
    ensures
        reversed(le64_at(m, a)) == be64_at(m, a),
{
    let (b0, b1, b2, b3) = (m[a] as u64, m[a + 1] as u64, m[a + 2] as u64, m[a + 3] as u64);
    let (b4, b5, b6, b7) = (m[a + 4] as u64, m[a + 5] as u64, m[a + 6] as u64, m[a + 7] as u64);
    let (x, y) = (le64_at(m, a), be64_at(m, a));
    assert((x << 56u64) | ((x & 0xff00) << 40u64) | ((x & 0xff_0000) << 24u64) | ((x & 0xff00_0000) << 8u64)
        | ((x >> 8u64) & 0xff00_0000) | ((x >> 24u64) & 0xff_0000) | ((x >> 40u64) & 0xff00) | (x >> 56u64) == y) by (bit_vector)
        requires
            b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 && b5 < 256 && b6 < 256 && b7 < 256,
            x == b0 | (b1 << 8u64) | (b2 << 16u64) | (b3 << 24u64) | (b4 << 32u64) | (b5 << 40u64) | (b6 << 48u64) | (b7 << 56u64),
            y == (b0 << 56u64) | (b1 << 48u64) | (b2 << 40u64) | (b3 << 32u64) | (b4 << 24u64) | (b5 << 16u64) | (b6 << 8u64) | b7,
    ;
}

} // verus!
