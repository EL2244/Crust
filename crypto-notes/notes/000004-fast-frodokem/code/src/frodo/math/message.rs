//! The message in `Encode` and `Decode`, and the comparison of words modulo `q`.

use super::super::params::Level;
use super::super::params::ParamSet;
use super::super::spec::bits::*;
use super::super::spec::codec::*;
use super::super::spec::kernels::word;
use super::super::spec::*;
use super::bits::*;
use super::params::*;
use super::words::*;
use crate::sha3::spec::le64_at;
use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// `B x`, written without a product of variables.
pub(crate) open spec fn times_b(set: ParamSet, x: int) -> int {
    column(set.level, 2 * x, 3 * x, 4 * x)
}

/// Bit `k` of a 32-bit value.
pub(crate) open spec fn bit32(x: u32, k: int) -> int {
    ((x >> (k as u32)) & 1) as int
}

/// The two forms of a bit agree.
pub(crate) proof fn lemma_bit32(x: u32, k: int)
    requires
        0 <= k < 32,
    ensures
        bit32(x, k) == bit(x as int, k),
{
    let s = k as u32;
    vstd::bits::lemma_u32_shr_is_div(x, s);
    let y = x >> s;
    assert(y & 1 == y % 2) by (bit_vector);
}

/// Bit `8 j + k` of a byte array is bit `k` of byte `j`.
pub(crate) proof fn lemma_bits_index(o: Seq<u8>, j: int, k: int)
    requires
        0 <= j < o.len(),
        0 <= k < 8,
    ensures
        bits(o).len() == 8 * o.len(),
        bits(o)[8 * j + k] == bit(o[j] as int, k),
{
    reveal(bits);
    assert((8 * j + k) / 8 == j && (8 * j + k) % 8 == k);
}

/// A byte of a bit string is the byte that has its eight bits.
pub(crate) proof fn lemma_byte(d: Bits, j: int, x: u8)
    requires
        0 <= j,
        8 * j + 8 <= d.len(),
        forall|k: int| 0 <= k < 8 ==> d[8 * j + k] == #[trigger] bit(x as int, k),
    ensures
        bytes(d)[j] == x,
{
    reveal(bytes);
    lemma2_to64();
    let f = |k: int| d[8 * j + k] * pow2(k as nat);
    assert forall|k: int| 0 <= k < 8 implies #[trigger] f(k) == bit(x as int, k) * pow2(k as nat) by {}
    lemma_sum_of_bits(x as int, 8, f);
    assert(bytes(d)[j] == sum(8, f) as u8);
}

/// The length of the bytes of a bit string.
pub(crate) proof fn lemma_bytes_len(d: Bits)
    ensures
        bytes(d).len() == d.len() / 8,
{
    reveal(bytes);
}

/// Bit position `(8 i + j) B + k` by [`times_b`], with its quotient and remainder by `B`.
proof fn lemma_position(set: ParamSet, i: int, j: int, k: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
        0 <= k < params(set).b,
    ensures
        (i * params(set).n_hat + j) * params(set).b == times_b(set, 8 * i + j),
        (times_b(set, 8 * i + j) + k) / params(set).b as int == 8 * i + j,
        (times_b(set, 8 * i + j) + k) % params(set).b as int == k,
{
    let b = params(set).b as int;
    let e = 8 * i + j;
    assert(i * params(set).n_hat == 8 * i) by (nonlinear_arith)
        requires
            params(set).n_hat == 8,
    ;
    assert(e * b == times_b(set, e)) by (nonlinear_arith)
        requires
            (b == 2 && times_b(set, e) == 2 * e) || (b == 3 && times_b(set, e) == 3 * e) || (b == 4 && times_b(set, e) == 4 * e),
    ;
    lemma_fundamental_div_mod_converse(e * b + k, b, e, k);
}

/// An entry of `Encode(b)`, for the value `val` whose bits stand at its place in `b`.
pub(crate) proof fn lemma_encode_entry(set: ParamSet, b: Bits, i: int, j: int, val: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
        0 <= val < pow2(params(set).b),
        forall|k: int| 0 <= k < params(set).b ==> b[times_b(set, 8 * i + j) + k] == #[trigger] bit(val, k),
    ensures
        encode(params(set), b)[i][j] == column(set.level, 8192 * val, 8192 * val, 4096 * val),
{
    let p = params(set);
    reveal(encode);
    lemma_params(set);
    lemma_position(set, i, j, 0);
    let f = |k: int| b[(i * p.n_hat + j) * p.b + k] * pow2(k as nat);
    assert forall|k: int| 0 <= k < p.b implies #[trigger] f(k) == bit(val, k) * pow2(k as nat) by {}
    lemma_sum_of_bits(val, p.b, f);
    lemma_small_mod(val as nat, pow2(p.b));
    assert(encode(p, b)[i][j] == ec(p, sum(p.b, f)));
    let (qq, pb) = (q(p), pow2(p.b) as int);
    let r = column(set.level, 8192 * val, 8192 * val, 4096 * val);
    assert(val * qq == r * pb + 0) by (nonlinear_arith)
        requires
            (qq == 32768 && pb == 4 && r == 8192 * val) || (qq == 65536 && pb == 8 && r == 8192 * val)
                || (qq == 65536 && pb == 16 && r == 4096 * val),
    ;
    lemma_fundamental_div_mod_converse(val * qq, pb, r, 0);
}

/// A bit of `Decode(C)`.
pub(crate) proof fn lemma_decode_bit(set: ParamSet, c: Matrix, i: int, j: int, k: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
        0 <= k < params(set).b,
    ensures
        decode(params(set), c)[times_b(set, 8 * i + j) + k] == bit(dc(params(set), c[i][j]), k),
{
    lemma_decode_len(set, c);
    reveal(decode);
    lemma_position(set, i, j, k);
    assert((8 * i + j) / 8 == i && (8 * i + j) % 8 == j);
}

/// The length of `Decode(C)`.
pub(crate) proof fn lemma_decode_len(set: ParamSet, c: Matrix)
    ensures
        decode(params(set), c).len() == times_b(set, 64),
{
    reveal(decode);
    let p = params(set);
    assert(p.b * (p.n_hat * p.n_hat) == 64 * p.b) by (nonlinear_arith)
        requires
            p.n_hat == 8,
    ;
}

/// `dc` of `x mod q` is `x` divided by `q / 2^B` and rounded, modulo `2^B`.
pub(crate) proof fn lemma_dc(set: ParamSet, x: int)
    ensures
        dc(params(set), x % q(params(set))) == match set.level {
            Level::N640 => ((x + 4096) / 8192) % 4,
            Level::N976 => ((x + 4096) / 8192) % 8,
            Level::N1344 => ((x + 2048) / 4096) % 16,
        },
{
    let p = params(set);
    lemma_params(set);
    let m = x % q(p);
    let pb = pow2(p.b) as int;
    match set.level {
        Level::N640 => {
            assert(m * pb == 4 * m) by (nonlinear_arith)
                requires
                    pb == 4,
            ;
            lemma_round(x, 32768, 4, 8192);
        },
        Level::N976 => {
            assert(m * pb == 8 * m) by (nonlinear_arith)
                requires
                    pb == 8,
            ;
            lemma_round(x, 65536, 8, 8192);
        },
        Level::N1344 => {
            assert(m * pb == 16 * m) by (nonlinear_arith)
                requires
                    pb == 16,
            ;
            lemma_round(x, 65536, 16, 4096);
        },
    }
}

proof fn lemma_round(x: int, qq: int, pb: int, w: int)
    requires
        0 < pb,
        0 < w,
        w % 2 == 0,
        qq == pb * w,
    ensures
        ((2 * (pb * (x % qq)) + qq) / (2 * qq)) % pb == ((x + w / 2) / w) % pb,
{
    assert(qq > 0) by (nonlinear_arith)
        requires
            0 < pb,
            0 < w,
            qq == pb * w,
    ;
    let (t, m, h) = (x / qq, x % qq, w / 2);
    lemma_fundamental_div_mod(x, qq);
    let (a, r) = ((m + h) / w, (m + h) % w);
    lemma_fundamental_div_mod(m + h, w);
    lemma_mod_bound(m + h, w);
    assert(2 * (pb * m) + qq == a * (2 * qq) + 2 * (pb * r) && 0 <= 2 * (pb * r) < 2 * qq) by (nonlinear_arith)
        requires
            m + h == w * a + r,
            w == 2 * h,
            qq == pb * w,
            0 <= r < w,
            0 < pb,
    ;
    lemma_fundamental_div_mod_converse(2 * (pb * m) + qq, 2 * qq, a, 2 * (pb * r));
    assert(x + h == (pb * t + a) * w + r) by (nonlinear_arith)
        requires
            m + h == w * a + r,
            x == qq * t + m,
            qq == pb * w,
    ;
    lemma_fundamental_div_mod_converse(x + h, w, pb * t + a, r);
    lemma_mod_multiples_vanish(t, a, pb);
}

/// An entry of the matrix of an 8 by 8 array.
pub(crate) proof fn lemma_entry8(set: ParamSet, m: Seq<u8>, i: int, j: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
    ensures
        mat(params(set), m, 8, 8)[i][j] == word(m, 8 * i + j) % q(params(set)),
        smat(m, 8, 8)[i][j] == signed_word(word(m, 8 * i + j)),
{
    reveal(mat);
    reveal(smat);
}

/// What [`lemma_add_message`] asks of entry `[i,j]`.
pub(crate) open spec fn message_added(set: ParamSet, c: Seq<u8>, vt: Seq<u8>, e2: Seq<u8>, u: Seq<u8>, i: int, j: int) -> bool {
    word(c, 8 * i + j) == (word(vt, 8 * j + i) + word(e2, 8 * i + j) + encode(params(set), bits(u))[i][j]) % 0x1_0000
}

proof fn lemma_add_entry(qq: int, v: int, e: int, x: int)
    requires
        qq == 32768 || qq == 65536,
    ensures
        ((v + e + x) % 0x1_0000) % qq == ((v % qq + signed_word(e)) % qq + x) % qq,
{
    let k = if qq == 32768 { 2int } else { 1int };
    let s = signed_word(e);
    let t = if e < 0x8000 { 0int } else { k };
    assert(qq * k == 0x1_0000 && qq * t == e - s) by (nonlinear_arith)
        requires
            (qq == 32768 && k == 2) || (qq == 65536 && k == 1),
            (t == 0 && s == e) || (t == k && s == e - 0x1_0000),
    ;
    lemma_mod_mod(v + e + x, qq, k);
    lemma_add_mod_noop_right(s, v, qq);
    lemma_add_mod_noop_right(x, s + v, qq);
    lemma_mod_multiples_vanish(t, x + (s + v), qq);
}

/// `C = S' B + E" + Encode(u)` from its entries, for `(S' B)^T` in `vt`.
pub(crate) proof fn lemma_add_message(set: ParamSet, c: Seq<u8>, vt: Seq<u8>, e2: Seq<u8>, u: Seq<u8>)
    requires
        forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> #[trigger] message_added(set, c, vt, e2, u, i, j),
    ensures
        mat(params(set), c, 8, 8) == mat_add(
            params(set),
            mat_add(params(set), transpose(mat(params(set), vt, 8, 8)), smat(e2, 8, 8)),
            encode(params(set), bits(u)),
        ),
{
    let p = params(set);
    lemma_params(set);
    let left = mat(p, c, 8, 8);
    let v = mat(p, vt, 8, 8);
    let t = transpose(v);
    let inner = mat_add(p, t, smat(e2, 8, 8));
    let right = mat_add(p, inner, encode(p, bits(u)));
    assert(v.len() == 8 && v[0].len() == 8 && left.len() == 8) by {
        reveal(mat);
    }
    assert(t.len() == 8 && t[0].len() == 8) by {
        reveal(transpose);
    }
    assert(inner.len() == 8 && inner[0].len() == 8 && right.len() == 8) by {
        reveal(mat_add);
    }
    assert forall|i: int| 0 <= i < 8 implies #[trigger] left[i] == right[i] by {
        assert(left[i].len() == 8) by {
            reveal(mat);
        }
        assert(right[i].len() == 8) by {
            reveal(mat_add);
        }
        assert forall|j: int| 0 <= j < 8 implies #[trigger] left[i][j] == right[i][j] by {
            assert(message_added(set, c, vt, e2, u, i, j));
            lemma_entry8(set, c, i, j);
            lemma_entry8(set, vt, j, i);
            lemma_entry8(set, e2, i, j);
            assert(t[i][j] == v[j][i]) by {
                reveal(transpose);
            }
            assert(inner[i][j] == (t[i][j] + smat(e2, 8, 8)[i][j]) % q(p)
                && right[i][j] == (inner[i][j] + encode(p, bits(u))[i][j]) % q(p)) by {
                reveal(mat_add);
            }
            lemma_add_entry(q(p), word(vt, 8 * j + i), word(e2, 8 * i + j), encode(p, bits(u))[i][j]);
        }
        assert(left[i] =~= right[i]);
    }
    assert(left =~= right);
}

/// An entry of `C - M`.
pub(crate) proof fn lemma_difference_entry(set: ParamSet, c: Seq<u8>, m: Seq<u8>, i: int, j: int)
    requires
        0 <= i < 8,
        0 <= j < 8,
    ensures
        mat_sub(params(set), mat(params(set), c, 8, 8), mat(params(set), m, 8, 8))[i][j]
            == (0x1_0000 + word(c, 8 * i + j) - word(m, 8 * i + j)) % q(params(set)),
{
    let p = params(set);
    lemma_params(set);
    lemma_entry8(set, c, i, j);
    lemma_entry8(set, m, i, j);
    let x = mat(p, c, 8, 8);
    assert(x.len() == 8 && x[0].len() == 8) by {
        reveal(mat);
    }
    reveal(mat_sub);
    lemma_sub_entry(q(p), word(c, 8 * i + j), word(m, 8 * i + j));
}

proof fn lemma_sub_entry(qq: int, a: int, b: int)
    requires
        qq == 32768 || qq == 65536,
    ensures
        (a % qq - b % qq) % qq == (0x1_0000 + a - b) % qq,
{
    let k = if qq == 32768 { 2int } else { 1int };
    assert(qq * k == 0x1_0000) by (nonlinear_arith)
        requires
            (qq == 32768 && k == 2) || (qq == 65536 && k == 1),
    ;
    lemma_sub_mod_noop(a, b, qq);
    lemma_mod_multiples_vanish(k, a - b, qq);
}

/// The bits of four words that count modulo `q`.
pub(crate) open spec fn in_use(set: ParamSet) -> u64 {
    column(set.level, 0x7fff_7fff_7fff_7fffu64, u64::MAX, u64::MAX)
}

/// Word `i` is the same modulo `q` in both arrays.
#[verifier::opaque]
pub(crate) open spec fn agree(set: ParamSet, x: Seq<u8>, y: Seq<u8>, i: int) -> bool {
    word(x, i) % q(params(set)) == word(y, i) % q(params(set))
}

proof fn lemma_agree(set: ParamSet, x: Seq<u8>, y: Seq<u8>, i: int)
    ensures
        agree(set, x, y, i) == (x[2 * i] == y[2 * i] && if set.level == Level::N640 {
            x[2 * i + 1] & 0x7f == y[2 * i + 1] & 0x7f
        } else {
            x[2 * i + 1] == y[2 * i + 1]
        }),
{
    reveal(agree);
    lemma_params(set);
    let (a, b, c, d) = (x[2 * i], x[2 * i + 1], y[2 * i], y[2 * i + 1]);
    if set.level == Level::N640 {
        assert(b & 0x7f == b % 128 && d & 0x7f == d % 128) by (bit_vector);
        assert((a + 256 * b) % 32768 == a + 256 * (b % 128));
        assert((c + 256 * d) % 32768 == c + 256 * (d % 128));
    } else {
        assert((a + 256 * b) % 65536 == a + 256 * b);
        assert((c + 256 * d) % 65536 == c + 256 * d);
    }
}

/// [`agree`] at every word below `n`.
#[verifier::opaque]
pub(crate) open spec fn all_agree(set: ParamSet, x: Seq<u8>, y: Seq<u8>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] agree(set, x, y, i)
}

/// [`all_agree`] over no words, and over the whole array.
proof fn lemma_all_agree(set: ParamSet, x: Seq<u8>, y: Seq<u8>)
    ensures
        all_agree(set, x, y, 0),
        all_agree(set, x, y, (x.len() / 2) as int)
            == (forall|i: int| 0 <= i < x.len() / 2 ==> #[trigger] word(x, i) % q(params(set)) == word(y, i) % q(params(set))),
{
    reveal(all_agree);
    reveal(agree);
    if all_agree(set, x, y, (x.len() / 2) as int) {
        assert forall|i: int| 0 <= i < x.len() / 2 implies #[trigger] word(x, i) % q(params(set)) == word(y, i) % q(params(set)) by {
            assert(agree(set, x, y, i));
        }
    }
}

/// Four more words, read as one 64-bit value, in the running difference `acc`.
pub(crate) proof fn lemma_difference_step(set: ParamSet, x: Seq<u8>, y: Seq<u8>, l: int, acc: u64)
    requires
        0 <= l,
        (acc & in_use(set) == 0) == all_agree(set, x, y, 4 * l),
    ensures
        ((acc | (le64_at(x, 8 * l) ^ le64_at(y, 8 * l))) & in_use(set) == 0) == all_agree(set, x, y, 4 * (l + 1)),
{
    hide(le64_at);
    reveal(all_agree);
    let (i, d, mask) = (4 * l, le64_at(x, 8 * l) ^ le64_at(y, 8 * l), in_use(set));
    lemma_lane_difference(set, x, y, i, x, y, 8 * l);
    assert(((acc | d) & mask == 0) == (acc & mask == 0 && d & mask == 0)) by (bit_vector);
    if d & mask == 0 {
        assert forall|k: int| i <= k < i + 4 implies #[trigger] agree(set, x, y, k) by {
            assert(k == i || k == i + 1 || k == i + 2 || k == i + 3);
        }
    }
}

/// [`all_agree`] over no words holds, and over the whole array is equality of the matrices.
pub(crate) proof fn lemma_same_matrix(set: ParamSet, x: Seq<u8>, y: Seq<u8>, n1: nat, n2: nat)
    requires
        x.len() == 2 * (n1 * n2),
        y.len() == x.len(),
        x.len() % 32 == 0,
    ensures
        8 * (x.len() / 8) == x.len(),
        all_agree(set, x, y, 0),
        all_agree(set, x, y, 4 * (x.len() / 8) as int) == (mat(params(set), x, n1, n2) == mat(params(set), y, n1, n2)),
{
    lemma_all_agree(set, x, y);
    super::words::lemma_mat_eq(set, x, y, n1, n2);
    let (len, h) = (x.len() as int, x.len() as int / 32);
    lemma_fundamental_div_mod_converse(len, 8, 4 * h, 0);
    lemma_fundamental_div_mod_converse(len, 2, 16 * h, 0);
}

/// The bytes of a 64-bit value are those that it was loaded from.
pub(crate) proof fn lemma_word_bytes(m: Seq<u8>, a: int)
    ensures
        forall|j: int| a <= j < a + 8 ==> #[trigger] m[j] == ((le64_at(m, a) >> ((8 * (j - a)) as u64)) & 0xff) as u8,
{
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (m[a], m[a + 1], m[a + 2], m[a + 3], m[a + 4], m[a + 5], m[a + 6], m[a + 7]);
    let w = le64_at(m, a);
    assert(((w >> 0u64) & 0xff) as u8 == b0 && ((w >> 8u64) & 0xff) as u8 == b1 && ((w >> 16u64) & 0xff) as u8 == b2
        && ((w >> 24u64) & 0xff) as u8 == b3 && ((w >> 32u64) & 0xff) as u8 == b4 && ((w >> 40u64) & 0xff) as u8 == b5
        && ((w >> 48u64) & 0xff) as u8 == b6 && ((w >> 56u64) & 0xff) as u8 == b7) by (bit_vector)
        requires
            w == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64) | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
    ;
    assert forall|j: int| a <= j < a + 8 implies #[trigger] m[j] == ((w >> ((8 * (j - a)) as u64)) & 0xff) as u8 by {
        assert(j == a || j == a + 1 || j == a + 2 || j == a + 3 || j == a + 4 || j == a + 5 || j == a + 6 || j == a + 7);
    }
}

/// Four words agree exactly when the 64-bit values that hold them have no differing bit in use.
proof fn lemma_lane_difference(set: ParamSet, x: Seq<u8>, y: Seq<u8>, i: int, xs: Seq<u8>, ys: Seq<u8>, at: int)
    requires
        forall|k: int| 0 <= k < 8 ==> #[trigger] xs[at + k] == x[2 * i + k],
        forall|k: int| 0 <= k < 8 ==> #[trigger] ys[at + k] == y[2 * i + k],
    ensures
        ((le64_at(xs, at) ^ le64_at(ys, at)) & in_use(set) == 0)
            == (agree(set, x, y, i) && agree(set, x, y, i + 1) && agree(set, x, y, i + 2) && agree(set, x, y, i + 3)),
{
    lemma_agree(set, x, y, i);
    lemma_agree(set, x, y, i + 1);
    lemma_agree(set, x, y, i + 2);
    lemma_agree(set, x, y, i + 3);
    let (a0, a1, a2, a3, a4, a5, a6, a7) = (xs[at + 0], xs[at + 1], xs[at + 2], xs[at + 3], xs[at + 4], xs[at + 5], xs[at + 6], xs[at + 7]);
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (ys[at + 0], ys[at + 1], ys[at + 2], ys[at + 3], ys[at + 4], ys[at + 5], ys[at + 6], ys[at + 7]);
    let (u, v) = (le64_at(xs, at), le64_at(ys, at));
    assert(((u ^ v) & 0x7fff_7fff_7fff_7fffu64 == 0) == (a0 == b0 && a1 & 0x7f == b1 & 0x7f && a2 == b2 && a3 & 0x7f == b3 & 0x7f
        && a4 == b4 && a5 & 0x7f == b5 & 0x7f && a6 == b6 && a7 & 0x7f == b7 & 0x7f)
        && ((u ^ v) & 0xffff_ffff_ffff_ffffu64 == 0) == (a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3
        && a4 == b4 && a5 == b5 && a6 == b6 && a7 == b7)) by (bit_vector)
        requires
            u == (a0 as u64) | ((a1 as u64) << 8u64) | ((a2 as u64) << 16u64) | ((a3 as u64) << 24u64)
                | ((a4 as u64) << 32u64) | ((a5 as u64) << 40u64) | ((a6 as u64) << 48u64) | ((a7 as u64) << 56u64),
            v == (b0 as u64) | ((b1 as u64) << 8u64) | ((b2 as u64) << 16u64) | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64) | ((b5 as u64) << 40u64) | ((b6 as u64) << 48u64) | ((b7 as u64) << 56u64),
    ;
}

/// `val`, of `n` bits, put above the `to` bits of `row`.
pub(crate) proof fn lemma_append(row: u32, val: u32, to: u32, n: u32)
    requires
        to + n <= 32,
        0 < n,
        (row as u64) >> to == 0,
        (val as u64) >> n == 0,
    ensures
        ((row | (val << to)) as u64) >> ((to + n) as u32) == 0,
        forall|s: int| 0 <= s < to ==> #[trigger] bit32(row | (val << to), s) == bit32(row, s),
        forall|s: int| to <= s < to + n ==> #[trigger] bit32(row | (val << to), s) == bit32(val, s - to),
{
    let end = (to + n) as u32;
    let next = row | (val << to);
    assert((next as u64) >> end == 0) by (bit_vector)
        requires
            to <= 32,
            0 < n <= 32,
            end == to + n,
            end <= 32,
            next == row | (val << to),
            (row as u64) >> to == 0,
            (val as u64) >> n == 0,
    ;
    assert forall|s: int| 0 <= s < to implies #[trigger] bit32(next, s) == bit32(row, s) by {
        let t = s as u32;
        assert((next >> t) & 1 == (row >> t) & 1) by (bit_vector)
            requires
                t < to,
                to < 32,
                next == row | (val << to),
        ;
    }
    assert forall|s: int| to <= s < to + n implies #[trigger] bit32(next, s) == bit32(val, s - to) by {
        let (t, k) = (s as u32, (s - to) as u32);
        assert((next >> t) & 1 == (val >> k) & 1) by (bit_vector)
            requires
                k < 32,
                to < 32,
                t < 32,
                t == to + k,
                next == row | (val << to),
                (row as u64) >> to == 0,
        ;
    }
}

/// Field `j` of row `i` of the message, shifted up, is that entry of `Encode(u)`.
pub(crate) proof fn lemma_field(set: ParamSet, u: Seq<u8>, row: u32, i: int, j: int, from: u32, mask: u32, shift: u32, val: u32)
    requires
        0 <= i < 8,
        0 <= j < 8,
        from == times_b(set, j),
        shift == column(set.level, 13u32, 13, 12),
        mask == column(set.level, 3u32, 7, 15),
        val == (row >> from) & mask,
        forall|s: int| 0 <= s < 8 * params(set).b ==> #[trigger] bit32(row, s) == bits(u)[8 * times_b(set, i) + s],
    ensures
        val << shift == encode(params(set), bits(u))[i][j],
        val << shift < 0x1_0000,
{
    lemma_params(set);
    assert(val <= mask) by (bit_vector)
        requires
            val == (row >> from) & mask,
    ;
    let n = params(set).b as u32;
    assert forall|k: int| 0 <= k < params(set).b implies bits(u)[times_b(set, 8 * i + j) + k] == #[trigger] bit(val as int, k) by {
        lemma_bit32(val, k);
        let (t, s) = (k as u32, (from + k) as u32);
        assert((val >> t) & 1 == (row >> s) & 1) by (bit_vector)
            requires
                val == (row >> from) & mask,
                (n == 2 && mask == 3) || (n == 3 && mask == 7) || (n == 4 && mask == 15),
                t < n,
                from < 32,
                s == from + t,
                s < 32,
        ;
        assert(bit32(row, from + k) == bits(u)[8 * times_b(set, i) + (from + k)]);
    }
    lemma_encode_entry(set, bits(u), i, j, val as int);
    assert(val << 13u32 == 8192 * val && val << 12u32 == 4096 * val) by (bit_vector)
        requires
            val <= 15,
    ;
}

/// The rounded difference of two words has the bits of `Decode(C - M)` at entry `[i,j]`.
pub(crate) proof fn lemma_decoded_field(
    set: ParamSet,
    c: Seq<u8>,
    m: Seq<u8>,
    i: int,
    j: int,
    x: u32,
    half: u32,
    shift: u32,
    mask: u32,
    val: u32,
)
    requires
        0 <= i < 8,
        0 <= j < 8,
        x == 0x1_0000 + word(c, 8 * i + j) - word(m, 8 * i + j),
        shift == column(set.level, 13u32, 13, 12),
        mask == column(set.level, 3u32, 7, 15),
        half == column(set.level, 4096u32, 4096, 2048),
        val == (((x + half) as u32) >> shift) & mask,
    ensures
        (val as u64) >> (params(set).b as u32) == 0,
        forall|k: int| 0 <= k < params(set).b ==> #[trigger] bit32(val, k)
            == decode(params(set), mat_sub(params(set), mat(params(set), c, 8, 8), mat(params(set), m, 8, 8)))[times_b(set, 8 * i + j) + k],
{
    let p = params(set);
    let diff = mat_sub(p, mat(p, c, 8, 8), mat(p, m, 8, 8));
    lemma_difference_entry(set, c, m, i, j);
    lemma_dc(set, x as int);
    let y = (x + half) as u32;
    assert((y >> 13u32) & 3 == (y / 8192) % 4 && (y >> 13u32) & 7 == (y / 8192) % 8 && (y >> 12u32) & 15 == (y / 4096) % 16) by (bit_vector);
    assert(val == dc(p, diff[i][j]));
    let n = p.b as u32;
    assert((val as u64) >> n == 0) by (bit_vector)
        requires
            val == (y >> shift) & mask,
            (n == 2 && mask == 3) || (n == 3 && mask == 7) || (n == 4 && mask == 15),
    ;
    assert forall|k: int| 0 <= k < p.b implies #[trigger] bit32(val, k) == decode(p, diff)[times_b(set, 8 * i + j) + k] by {
        lemma_bit32(val, k);
        lemma_decode_bit(set, diff, i, j, k);
    }
}

/// Byte `t` of a row that holds the bits of `d` from byte `at` on.
pub(crate) proof fn lemma_row_byte(d: Bits, row: u32, at: int, t: u32, byte: u8)
    requires
        0 <= at,
        t < 4,
        8 * (at + t) + 8 <= d.len(),
        byte == ((row >> ((8 * t) as u32)) & 0xff) as u8,
        forall|s: int| 8 * t <= s < 8 * t + 8 ==> #[trigger] bit32(row, s) == d[8 * at + s],
    ensures
        bytes(d)[at + t] == byte,
{
    assert forall|k: int| 0 <= k < 8 implies d[8 * (at + t) + k] == #[trigger] bit(byte as int, k) by {
        let (wide, from, r, s) = (byte as u32, (8 * t) as u32, k as u32, (8 * t + k) as u32);
        lemma_bit32(wide, k);
        assert((wide >> r) & 1 == (row >> s) & 1) by (bit_vector)
            requires
                byte == ((row >> from) & 0xff) as u8,
                wide == byte as u32,
                r < 8,
                from <= 24,
                s == from + r,
        ;
        assert(bit32(row, 8 * t + k) == d[8 * at + (8 * t + k)]);
    }
    lemma_byte(d, at + t, byte);
}

/// The value whose `B` bits stand at `at` in `b`.
pub(crate) proof fn lemma_value_at(set: ParamSet, b: Bits, at: int) -> (val: int)
    requires
        forall|k: int| 0 <= k < params(set).b ==> 0 <= #[trigger] b[at + k] <= 1,
    ensures
        0 <= val < pow2(params(set).b),
        forall|k: int| 0 <= k < params(set).b ==> b[at + k] == #[trigger] bit(val, k),
{
    lemma2_to64();
    let n = params(set).b;
    let b0 = b[at + 0];
    let b1 = b[at + 1];
    let b2 = if n > 2 { b[at + 2] } else { 0 };
    let b3 = if n > 3 { b[at + 3] } else { 0 };
    let val = b0 + 2 * b1 + 4 * b2 + 8 * b3;
    assert((val / 1) % 2 == b0 && (val / 2) % 2 == b1 && (val / 4) % 2 == b2 && (val / 8) % 2 == b3);
    assert forall|k: int| 0 <= k < n implies b[at + k] == #[trigger] bit(val, k) by {
        assert(k == 0 || k == 1 || k == 2 || k == 3);
    }
    val
}

} // verus!
