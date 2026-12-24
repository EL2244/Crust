//! `Pack` and `Unpack` invert one another, and `Decode` undoes `Encode` under small noise.

use super::super::params::Level;
use super::super::params::ParamSet;
use super::super::spec::bits::*;
use super::super::spec::codec::*;
use super::super::spec::*;
use super::message::*;
use super::params::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

verus! {

/// `c` has `n1` rows of `n2` entries, each from 0 to `q - 1`.
pub(crate) open spec fn over_zq(p: Params, c: Matrix, n1: nat, n2: nat) -> bool {
    &&& c.len() == n1
    &&& forall|i: int| 0 <= i < n1 ==> (#[trigger] c[i]).len() == n2
    &&& forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> 0 <= #[trigger] c[i][j] < q(p)
}

/// `Unpack(Pack(C)) = C`, for `C` over `Z_q` with a multiple of 8 entries.
pub(crate) proof fn lemma_unpack_pack(set: ParamSet, c: Matrix, n1: nat, n2: nat)
    requires
        over_zq(params(set), c, n1, n2),
        (n1 * n2) % 8 == 0,
    ensures
        pack(params(set), c, n1, n2).len() == params(set).log_q * n1 * n2 / 8,
        unpack(params(set), pack(params(set), c, n1, n2), n1, n2) == c,
{
    super::packing::lemma_unpack_of_pack(params(set), c, n1, n2);
}

/// `Pack(Unpack(o)) = o`, for `o` of `D n1 n2` bits.
pub(crate) proof fn lemma_pack_unpack(set: ParamSet, o: Seq<u8>, n1: nat, n2: nat)
    requires
        8 * o.len() == params(set).log_q * n1 * n2,
    ensures
        over_zq(params(set), unpack(params(set), o, n1, n2), n1, n2),
        pack(params(set), unpack(params(set), o, n1, n2), n1, n2) == o,
{
    super::packing::lemma_pack_of_unpack(params(set), o, n1, n2);
}

/// `Decode(Encode(u) + N) = u` if every entry of `N` is at least `-q / 2^(B+1)` and less than
/// `q / 2^(B+1)`.
pub(crate) proof fn lemma_decode_encode(set: ParamSet, u: Seq<u8>, noise: spec_fn(int, int) -> int, m: Matrix)
    requires
        u.len() == params(set).len_sec / 8,
        forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> in_margin(params(set), #[trigger] noise(i, j)),
        forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> #[trigger] m[i][j]
            == (encode(params(set), bits(u))[i][j] + noise(i, j)) % q(params(set)),
    ensures
        bytes(decode(params(set), m)) == u,
{
    let p = params(set);
    let d = decode(p, m);
    lemma_params(set);
    lemma_decode_len(set, m);
    lemma_bytes_len(d);
    assert forall|t: int| 0 <= t < u.len() implies #[trigger] bytes(d)[t] == u[t] by {
        assert forall|k: int| 0 <= k < 8 implies d[8 * t + k] == #[trigger] bit(u[t] as int, k) by {
            lemma_bits_index(u, t, k);
            let s = 8 * t + k;
            let e = column(set.level, s / 2, s / 3, s / 4);
            let (i, j) = (e / 8, e % 8);
            lemma_decode_entry(set, u, noise(i, j), m, i, j, s - times_b(set, e));
        }
        lemma_byte(d, t, u[t]);
    }
    assert(bytes(d) =~= u);
}

/// `Decode(Encode(u)) = u`.
pub(crate) proof fn lemma_decode_encode_exact(set: ParamSet, u: Seq<u8>)
    requires
        u.len() == params(set).len_sec / 8,
    ensures
        bytes(decode(params(set), encode(params(set), bits(u)))) == u,
{
    let p = params(set);
    let m = encode(p, bits(u));
    let zero = |i: int, j: int| 0int;
    lemma_params(set);
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 implies #[trigger] m[i][j] == (m[i][j] + zero(i, j)) % q(p) by {
        let at = times_b(set, 8 * i + j);
        assert forall|r: int| 0 <= r < p.b implies 0 <= #[trigger] bits(u)[at + r] <= 1 by {
            lemma_bits_index(u, (at + r) / 8, (at + r) % 8);
        }
        let val = lemma_value_at(set, bits(u), at);
        lemma_encode_entry(set, bits(u), i, j, val);
        vstd::arithmetic::div_mod::lemma_small_mod(m[i][j] as nat, q(p) as nat);
    }
    lemma_decode_encode(set, u, zero, m);
}

/// One bit of [`lemma_decode_encode`].
proof fn lemma_decode_entry(set: ParamSet, u: Seq<u8>, noise: int, m: Matrix, i: int, j: int, k: int)
    requires
        u.len() == times_b(set, 8),
        0 <= i < 8,
        0 <= j < 8,
        0 <= k < params(set).b,
        in_margin(params(set), noise),
        m[i][j] == (encode(params(set), bits(u))[i][j] + noise) % q(params(set)),
    ensures
        decode(params(set), m)[times_b(set, 8 * i + j) + k] == bits(u)[times_b(set, 8 * i + j) + k],
{
    let p = params(set);
    let at = times_b(set, 8 * i + j);
    lemma_params(set);
    assert forall|r: int| 0 <= r < p.b implies 0 <= #[trigger] bits(u)[at + r] <= 1 by {
        lemma_bits_index(u, (at + r) / 8, (at + r) % 8);
    }
    let val = lemma_value_at(set, bits(u), at);
    lemma_encode_entry(set, bits(u), i, j, val);
    let x = encode(p, bits(u))[i][j] + noise;
    lemma_dc(set, x);
    vstd::arithmetic::power2::lemma2_to64();
    let w = vstd::arithmetic::power2::pow2(p.b + 1) as int;
    let half = column(set.level, 4096int, 4096, 2048);
    let qq = q(p);
    assert(-half <= noise < half) by (nonlinear_arith)
        requires
            -qq <= noise * w < qq,
            (qq == 32768 && w == 8 && half == 4096) || (qq == 65536 && w == 16 && half == 4096)
                || (qq == 65536 && w == 32 && half == 2048),
    ;
    assert(dc(p, m[i][j]) == val);
    lemma_decode_bit(set, m, i, j, k);
    assert(bits(u)[at + k] == bit(val, k));
}

/// The margin cannot be widened: `Decode(Encode(u) + N)` is not `u` if one entry of `N` is outside
/// it modulo `q`.
pub(crate) proof fn lemma_decode_outside_margin(set: ParamSet, u: Seq<u8>, noise: int, m: Matrix, i: int, j: int)
    requires
        u.len() == params(set).len_sec / 8,
        0 <= i < 8,
        0 <= j < 8,
        !in_margin(params(set), centered(params(set), noise)),
        m[i][j] == (encode(params(set), bits(u))[i][j] + noise) % q(params(set)),
    ensures
        bytes(decode(params(set), m)) != u,
{
    let p = params(set);
    let (at, d) = (times_b(set, 8 * i + j), decode(p, m));
    lemma_params(set);
    assert forall|r: int| 0 <= r < p.b implies 0 <= #[trigger] bits(u)[at + r] <= 1 by {
        lemma_bits_index(u, (at + r) / 8, (at + r) % 8);
    }
    let val = lemma_value_at(set, bits(u), at);
    lemma_encode_entry(set, bits(u), i, j, val);
    lemma_dc(set, encode(p, bits(u))[i][j] + noise);
    vstd::arithmetic::power2::lemma2_to64();
    let (w, c, qq) = (vstd::arithmetic::power2::pow2(p.b + 1) as int, centered(p, noise), q(p));
    let half = column(set.level, 4096int, 4096, 2048);
    assert(!(-half <= c < half)) by (nonlinear_arith)
        requires
            !(-qq <= c * w < qq),
            (qq == 32768 && w == 8 && half == 4096) || (qq == 65536 && w == 16 && half == 4096)
                || (qq == 65536 && w == 32 && half == 2048),
    ;
    let got = dc(p, m[i][j]);
    assert(got != val && 0 <= got < vstd::arithmetic::power2::pow2(p.b)) by {
        lemma_off_margin(set.level, val, noise);
    }
    if bytes(d) == u {
        lemma_decode_len(set, m);
        assert forall|k: int| 0 <= k < p.b implies #[trigger] bit(got, k) == bit(val, k) by {
            let (t, r) = ((at + k) / 8, (at + k) % 8);
            assert forall|s: int| 0 <= s < 8 implies 0 <= #[trigger] d[8 * t + s] <= 1 by {
                reveal(decode);
            }
            lemma_bit_of_bytes(d, t, r);
            lemma_bits_index(u, t, r);
            lemma_decode_bit(set, m, i, j, k);
        }
        let f = |k: int| bit(val, k) * vstd::arithmetic::power2::pow2(k as nat);
        super::bits::lemma_sum_of_bits(val, p.b, f);
        super::bits::lemma_sum_of_bits(got, p.b, f);
    }
}

/// The arithmetic of [`lemma_decode_outside_margin`].
proof fn lemma_off_margin(level: Level, val: int, noise: int)
    requires
        0 <= val < column(level, 4int, 8, 16),
    ensures
        level == Level::N640 && !(-4096 <= (noise + 16384) % 32768 - 16384 < 4096)
            ==> ((8192 * val + noise + 4096) / 8192) % 4 != val,
        level == Level::N976 && !(-4096 <= (noise + 32768) % 65536 - 32768 < 4096)
            ==> ((8192 * val + noise + 4096) / 8192) % 8 != val,
        level == Level::N1344 && !(-2048 <= (noise + 32768) % 65536 - 32768 < 2048)
            ==> ((4096 * val + noise + 2048) / 4096) % 16 != val,
{
    // `noise = q t + c`, and `c` rounds to `e` steps.
    let wrap = |y: int, b: int| if y < 0 { -1int } else if y < b { 0int } else { 1int };
    match level {
        Level::N640 => {
            let (t, c) = ((noise + 16384) / 32768, (noise + 16384) % 32768 - 16384);
            let (e, r) = ((c + 4096) / 8192, (c + 4096) % 8192);
            let k = wrap(val + e, 4);
            lemma_fundamental_div_mod_converse(8192 * val + noise + 4096, 8192, val + e + 4 * t, r);
            lemma_fundamental_div_mod_converse(val + e + 4 * t, 4, t + k, val + e - 4 * k);
        },
        Level::N976 => {
            let (t, c) = ((noise + 32768) / 65536, (noise + 32768) % 65536 - 32768);
            let (e, r) = ((c + 4096) / 8192, (c + 4096) % 8192);
            let k = wrap(val + e, 8);
            lemma_fundamental_div_mod_converse(8192 * val + noise + 4096, 8192, val + e + 8 * t, r);
            lemma_fundamental_div_mod_converse(val + e + 8 * t, 8, t + k, val + e - 8 * k);
        },
        Level::N1344 => {
            let (t, c) = ((noise + 32768) / 65536, (noise + 32768) % 65536 - 32768);
            let (e, r) = ((c + 2048) / 4096, (c + 2048) % 4096);
            let k = wrap(val + e, 16);
            lemma_fundamental_div_mod_converse(4096 * val + noise + 2048, 4096, val + e + 16 * t, r);
            lemma_fundamental_div_mod_converse(val + e + 16 * t, 16, t + k, val + e - 16 * k);
        },
    }
}

/// Bit `k` of byte `t` of a bit string.
proof fn lemma_bit_of_bytes(d: Bits, t: int, k: int)
    requires
        0 <= t,
        8 * t + 8 <= d.len(),
        0 <= k < 8,
        forall|s: int| 0 <= s < 8 ==> 0 <= #[trigger] d[8 * t + s] <= 1,
    ensures
        bit(bytes(d)[t] as int, k) == d[8 * t + k],
{
    vstd::arithmetic::power2::lemma2_to64();
    let (b0, b1, b2, b3) = (d[8 * t + 0], d[8 * t + 1], d[8 * t + 2], d[8 * t + 3]);
    let (b4, b5, b6, b7) = (d[8 * t + 4], d[8 * t + 5], d[8 * t + 6], d[8 * t + 7]);
    let x = b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7;
    assert((x / 1) % 2 == b0 && (x / 2) % 2 == b1 && (x / 4) % 2 == b2 && (x / 8) % 2 == b3);
    assert((x / 16) % 2 == b4 && (x / 32) % 2 == b5 && (x / 64) % 2 == b6 && (x / 128) % 2 == b7);
    assert forall|s: int| 0 <= s < 8 implies d[8 * t + s] == #[trigger] bit(x as u8 as int, s) by {
        assert(s == 0 || s == 1 || s == 2 || s == 3 || s == 4 || s == 5 || s == 6 || s == 7);
    }
    lemma_byte(d, t, x as u8);
}

/// The representative of `x` modulo `q` from `-q / 2` to `q / 2 - 1`.
pub(crate) open spec fn centered(p: Params, x: int) -> int {
    (x + q(p) / 2) % q(p) - q(p) / 2
}

/// `-q / 2^(B+1) <= x < q / 2^(B+1)`.
pub(crate) open spec fn in_margin(p: Params, x: int) -> bool {
    -q(p) <= x * vstd::arithmetic::power2::pow2(p.b + 1) < q(p)
}

} // verus!
