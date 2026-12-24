//! Section 7: key generation, encapsulation and decapsulation, with their random values as
//! arguments.

use super::bits::*;
use super::codec::*;
use super::generate::generate;
use super::sample::sample_matrix;
use super::*;

verus! {

/// Bytes of `b` and of `c1`.
pub(crate) open spec fn packed_len(p: Params) -> nat {
    p.log_q * p.n * p.n_hat / 8
}

/// Bytes of `c2`.
pub(crate) open spec fn c2_len(p: Params) -> nat {
    p.log_q * p.n_hat * p.n_hat / 8
}

/// Bytes of `pk = seedA || b`.
pub(crate) open spec fn pk_len(p: Params) -> nat {
    p.len_a / 8 + packed_len(p)
}

/// Bytes of `sk = s || seedA || b || S^T || pkh`.
pub(crate) open spec fn sk_len(p: Params) -> nat {
    p.len_sec / 8 + pk_len(p) + 2 * p.n_hat * p.n + p.len_sec / 8
}

/// Bytes of `c = c1 || c2 || salt`.
pub(crate) open spec fn ct_len(p: Params) -> nat {
    packed_len(p) + c2_len(p) + p.len_salt / 8
}

/// `x` cut after its first `len` elements.
pub(crate) open spec fn cut<T>(x: Seq<T>, len: nat) -> (Seq<T>, Seq<T>) {
    (x.take(len as int), x.skip(len as int))
}

/// `s`, `pk = seedA || b`, the bytes of `S^T` and `pkh` in `sk`.
pub(crate) open spec fn sk_parts(p: Params, sk: Seq<u8>) -> (Seq<u8>, Seq<u8>, Seq<u8>, Seq<u8>) {
    let (s, rest) = cut(sk, p.len_sec / 8);
    let (pk, rest) = cut(rest, pk_len(p));
    let (st_bytes, pkh) = cut(rest, 2 * p.n_hat * p.n);
    (s, pk, st_bytes, pkh)
}

/// The bytes of `S^T` in `sk`: row by row, each entry a signed 16-bit string.
#[verifier::opaque]
pub(crate) open spec fn st_to_bytes(p: Params, st: Matrix) -> Seq<u8> {
    bytes(
        Seq::new(
            16 * p.n_hat * p.n,
            |t: int| string16(st[t / 16 / p.n as int][t / 16 % p.n as int])[t % 16],
        ),
    )
}

/// `S^T` from its bytes in `sk`.
#[verifier::opaque]
pub(crate) open spec fn st_from_bytes(p: Params, o: Seq<u8>) -> Matrix {
    matrix(p.n_hat, p.n, |i: int, j: int| signed(strings16(bits(o))[i * p.n + j]))
}

/// Section 7.1.1, `KeyGenInternal(s, seedSE, z)`: `(pk, sk)`.
#[verifier::opaque]
pub(crate) open spec fn keygen_internal(p: Params, s: Seq<u8>, seed_se: Seq<u8>, z: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    let (n, n_hat) = (p.n, p.n_hat);
    let m = (n * n_hat) as int;
    let seed_a = shake(p, z, p.len_a);
    let a = generate(p, seed_a);
    let r = strings16(bits(shake(p, seq![0x5Fu8] + seed_se, 32 * n * n_hat)));
    let st = sample_matrix(p, r.subrange(0, m), n_hat, n);
    let e = sample_matrix(p, r.subrange(m, 2 * m), n, n_hat);
    let big_b = mat_add(p, mat_mul(p, a, transpose(st)), e);
    let b = pack(p, big_b, n, n_hat);
    let pkh = shake(p, seed_a + b, p.len_sec);
    let pk = seed_a + b;
    let sk = s + seed_a + b + st_to_bytes(p, st) + pkh;
    (pk, sk)
}

/// Section 7.2, for the values `u` and `salt`: `(c, ss)`. `S'`, `E'`, `B'` and `E"` are `s1`, `e1`,
/// `b1` and `e2`.
#[verifier::opaque]
pub(crate) open spec fn encaps(p: Params, pk: Seq<u8>, u: Seq<u8>, salt: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    let (n, n_hat) = (p.n, p.n_hat);
    let m = (n * n_hat) as int;
    let (seed_a, b) = cut(pk, p.len_a / 8);
    let pkh = shake(p, pk, p.len_sec);
    let (seed_se, k) = cut(shake(p, pkh + u + salt, p.len_se + p.len_sec), p.len_se / 8);
    let r = strings16(bits(shake(p, seq![0x96u8] + seed_se, 16 * (2 * n * n_hat + n_hat * n_hat))));
    let s1 = sample_matrix(p, r.subrange(0, m), n_hat, n);
    let e1 = sample_matrix(p, r.subrange(m, 2 * m), n_hat, n);
    let a = generate(p, seed_a);
    let b1 = mat_add(p, mat_mul(p, s1, a), e1);
    let c1 = pack(p, b1, n_hat, n);
    let e2 = sample_matrix(p, r.subrange(2 * m, 2 * m + n_hat * n_hat), n_hat, n_hat);
    let big_b = unpack(p, b, n, n_hat);
    let v = mat_add(p, mat_mul(p, s1, big_b), e2);
    let big_c = mat_add(p, v, encode(p, bits(u)));
    let c2 = pack(p, big_c, n_hat, n_hat);
    let ss = shake(p, c1 + c2 + salt + k, p.len_sec);
    (c1 + c2 + salt, ss)
}

/// Section 7.3: `ss`. `B'`, `B"`, `C'`, `u'`, `seedSE'` and `k'` are `b1`, `b2`, `big_c1`, `u1`,
/// `seed_se1` and `k1`.
#[verifier::opaque]
pub(crate) open spec fn decaps(p: Params, c: Seq<u8>, sk: Seq<u8>) -> Seq<u8> {
    let (n, n_hat) = (p.n, p.n_hat);
    let m = (n * n_hat) as int;
    let (c1, rest) = cut(c, packed_len(p));
    let (c2, salt) = cut(rest, c2_len(p));
    let (s, rest) = cut(sk, p.len_sec / 8);
    let (seed_a, rest) = cut(rest, p.len_a / 8);
    let (b, rest) = cut(rest, packed_len(p));
    let (st_bytes, pkh) = cut(rest, 2 * n_hat * n);
    let big_s = transpose(st_from_bytes(p, st_bytes));

    let b1 = unpack(p, c1, n_hat, n);
    let big_c = unpack(p, c2, n_hat, n_hat);
    let big_m = mat_sub(p, big_c, mat_mul(p, b1, big_s));
    let u1 = bytes(decode(p, big_m));
    let (seed_se1, k1) = cut(shake(p, pkh + u1 + salt, p.len_se + p.len_sec), p.len_se / 8);
    let r = strings16(bits(shake(p, seq![0x96u8] + seed_se1, 16 * (2 * n * n_hat + n_hat * n_hat))));
    let s1 = sample_matrix(p, r.subrange(0, m), n_hat, n);
    let e1 = sample_matrix(p, r.subrange(m, 2 * m), n_hat, n);
    let a = generate(p, seed_a);
    let b2 = mat_add(p, mat_mul(p, s1, a), e1);
    let e2 = sample_matrix(p, r.subrange(2 * m, 2 * m + n_hat * n_hat), n_hat, n_hat);
    let big_b = unpack(p, b, n, n_hat);
    let v = mat_add(p, mat_mul(p, s1, big_b), e2);
    let big_c1 = mat_add(p, v, encode(p, bits(u1)));
    let k_hat = if b1 == b2 && big_c == big_c1 { k1 } else { s };
    shake(p, c1 + c2 + salt + k_hat, p.len_sec)
}

/// Bytes of `s || seedSE || z`. The draft has the three seeds as a tuple; this order is that of the
/// authors' reference code.
pub(crate) open spec fn seed_len(p: Params) -> nat {
    p.len_sec / 8 + p.len_se / 8 + p.len_a / 8
}

/// `KeyGenInternal` on the seeds `s || seedSE || z`.
pub(crate) open spec fn keygen(p: Params, seed: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    let (s, rest) = cut(seed, p.len_sec / 8);
    let (seed_se, z) = cut(rest, p.len_se / 8);
    keygen_internal(p, s, seed_se, z)
}

} // verus!
