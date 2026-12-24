//! When decapsulation returns the encapsulated secret, and what else it can return.

use super::super::params::ParamSet;
use super::super::spec::bits::*;
use super::super::spec::codec::*;
use super::super::spec::generate::generate;
use super::super::spec::kem::*;
use super::super::spec::kernels::dot;
use super::super::spec::kernels::word;
use super::super::spec::sample::in_support;
use super::super::spec::sample::sample_matrix;
use super::super::spec::*;
use super::bits::lemma_sum_ext;
use super::encrypt::*;
use super::inverse::*;
use super::matrix::*;
use super::params::*;
use super::sponge::*;
use super::sums::*;
use super::words::*;
use vstd::prelude::*;

verus! {

/// `(S^T, E)` of section 7.1.1.
pub(crate) open spec fn key_matrices(p: Params, seed_se: Seq<u8>) -> (Matrix, Matrix) {
    let m = (p.n * p.n_hat) as int;
    let r = strings16(bits(shake(p, seq![0x5Fu8] + seed_se, 32 * p.n * p.n_hat)));
    (sample_matrix(p, r.subrange(0, m), p.n_hat, p.n), sample_matrix(p, r.subrange(m, 2 * m), p.n, p.n_hat))
}

/// Entry `[i,j]` of `S' E + E" - E' S` over the integers, for the key of `key_seed_se` and the
/// encryption with the noise of `seed_se`.
pub(crate) open spec fn error(p: Params, key_seed_se: Seq<u8>, seed_se: Seq<u8>, i: int, j: int) -> int {
    let (st, e) = key_matrices(p, key_seed_se);
    let (s1, e1, e2) = noise_matrices(p, seed_se);
    sum(p.n, |k: int| s1[i][k] * e[k][j]) + e2[i][j] - sum(p.n, |k: int| e1[i][k] * st[j][k])
}

/// A matrix of small signed entries comes back from its bytes in the private key.
proof fn lemma_st_round_trip(set: ParamSet, st: Matrix)
    requires
        shaped(st, 8, params(set).n),
        forall|i: int, j: int| 0 <= i < 8 && 0 <= j < params(set).n ==> -12 <= #[trigger] st[i][j] <= 12,
    ensures
        st_to_bytes(params(set), st).len() == 16 * params(set).n,
        st_from_bytes(params(set), st_to_bytes(params(set), st)) == st,
{
    let n = params(set).n;
    let at = |e: int| st[e / n as int][e % n as int] % 0x1_0000;
    let m = Seq::new(16 * n, |t: int| if t % 2 == 0 { (at(t / 2) % 256) as u8 } else { (at(t / 2) / 256) as u8 });
    lemma_smat(m, 8, n);
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < n implies #[trigger] smat(m, 8, n)[i][j] == st[i][j] by {
        let e = i * n + j;
        lemma_index(i, j, 8, n);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(e, n as int, i, j);
        let w = st[i][j] % 0x1_0000;
        assert(at(e) == w);
        assert((2 * e) / 2 == e && (2 * e + 1) / 2 == e && (2 * e) % 2 == 0 && (2 * e + 1) % 2 == 1);
        assert(m[2 * e] == w % 256 && m[2 * e + 1] == w / 256);
        assert(word(m, e) == w);
    }
    lemma_matrix_eq(smat(m, 8, n), st, 8, n);
    lemma_st_bytes(set, m);
}

/// A sum of matrices is over `Z_q`.
proof fn lemma_sum_over_zq(set: ParamSet, x: Matrix, y: Matrix, n1: nat, n2: nat)
    requires
        0 < n1,
        shaped(x, n1, n2),
    ensures
        over_zq(params(set), mat_add(params(set), x, y), n1, n2),
{
    let p = params(set);
    lemma_params(set);
    lemma_mat_add(p, x, y, n1, n2);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 implies 0 <= #[trigger] mat_add(p, x, y)[i][j] < q(p) by {
        lemma_mod_word(x[i][j] + y[i][j], q(p));
    }
}

/// An entry of `X Y + Z` modulo `q`.
proof fn lemma_mul_add_entry(set: ParamSet, x: Matrix, y: Matrix, z: Matrix, n1: nat, n: nat, n2: nat, i: int, j: int)
    requires
        0 < n,
        shaped(x, n1, n),
        shaped(y, n, n2),
        0 <= i < n1,
        0 <= j < n2,
    ensures
        mat_add(params(set), mat_mul(params(set), x, y), z)[i][j] % q(params(set))
            == (dot(n, row_of(x, i), column_of(y, j)) + z[i][j]) % q(params(set)),
{
    let p = params(set);
    lemma_params(set);
    lemma_mat_mul(p, x, y, n1, n, n2);
    lemma_mat_add(p, mat_mul(p, x, y), z, n1, n2);
    let d = dot(n, row_of(x, i), column_of(y, j));
    lemma_mod_word(d, q(p));
    lemma_mod_word(d % q(p) + z[i][j], q(p));
    lemma_add_cong(d % q(p), d, z[i][j], z[i][j], q(p));
}

/// Entry `[i,j]` of `S' B - B' S` is that of `S' E - E' S` modulo `q`.
proof fn lemma_cancel(set: ParamSet, a: Matrix, st: Matrix, e: Matrix, s1: Matrix, e1: Matrix, i: int, j: int)
    requires
        shaped(a, params(set).n, params(set).n),
        shaped(st, 8, params(set).n),
        shaped(s1, 8, params(set).n),
        0 <= i < 8,
        0 <= j < 8,
    ensures
        ({
            let p = params(set);
            let b = mat_add(p, mat_mul(p, a, transpose(st)), e);
            let b1 = mat_add(p, mat_mul(p, s1, a), e1);
            (dot(p.n, row_of(s1, i), column_of(b, j)) - dot(p.n, row_of(b1, i), row_of(st, j))) % q(p)
                == (dot(p.n, row_of(s1, i), column_of(e, j)) - dot(p.n, row_of(e1, i), row_of(st, j))) % q(p)
        }),
{
    let p = params(set);
    let n = p.n;
    let s = transpose(st);
    let b = mat_add(p, mat_mul(p, a, s), e);
    let b1 = mat_add(p, mat_mul(p, s1, a), e1);
    let entries = |k: int, l: int| a[k][l];
    let (row, t) = (row_of(s1, i), row_of(st, j));
    lemma_params(set);
    lemma_transpose(st, 8, n);
    assert forall|k: int| 0 <= k < n
        implies #[trigger] column_of(b, j)(k) % q(p) == (times_column(n, entries, t)(k) + column_of(e, j)(k)) % q(p) by {
        lemma_mul_add_entry(set, a, s, e, n, n, 8, k, j);
        let (x, y, x2) = (row_of(a, k), column_of(s, j), |l: int| entries(k, l));
        lemma_sum_ext(n, |l: int| x(l) * y(l), |l: int| x2(l) * t(l));
        assert(dot(n, x, y) == dot(n, x2, t));
    }
    assert forall|l: int| 0 <= l < n
        implies #[trigger] row_of(b1, i)(l) % q(p) == (row_times(n, row, entries)(l) + row_of(e1, i)(l)) % q(p) by {
        lemma_mul_add_entry(set, s1, a, e1, 8, n, n, i, l);
        let (y, y2) = (column_of(a, l), |k: int| entries(k, l));
        lemma_sum_ext(n, |k: int| row(k) * y(k), |k: int| row(k) * y2(k));
        assert(dot(n, row, y) == dot(n, row, y2));
    }
    lemma_products_cancel(n, q(p), row, entries, t, column_of(e, j), row_of(e1, i), column_of(b, j), row_of(b1, i));
}

/// Entry `[i,j]` of `C - B' S` is that of `message + S' E + E" - E' S` modulo `q`.
proof fn lemma_decrypted_entry(
    set: ParamSet,
    a: Matrix,
    st: Matrix,
    e: Matrix,
    s1: Matrix,
    e1: Matrix,
    e2: Matrix,
    message: Matrix,
    i: int,
    j: int,
)
    requires
        shaped(a, params(set).n, params(set).n),
        shaped(st, 8, params(set).n),
        shaped(s1, 8, params(set).n),
        0 <= i < 8,
        0 <= j < 8,
    ensures
        ({
            let p = params(set);
            let b = mat_add(p, mat_mul(p, a, transpose(st)), e);
            let b1 = mat_add(p, mat_mul(p, s1, a), e1);
            let c = mat_add(p, mat_add(p, mat_mul(p, s1, b), e2), message);
            let noise = sum(p.n, |k: int| s1[i][k] * e[k][j]) + e2[i][j] - sum(p.n, |k: int| e1[i][k] * st[j][k]);
            mat_sub(p, c, mat_mul(p, b1, transpose(st)))[i][j] == (message[i][j] + noise) % q(p)
        }),
{
    let p = params(set);
    let (n, m) = (p.n, q(p));
    let s = transpose(st);
    let b = mat_add(p, mat_mul(p, a, s), e);
    let b1 = mat_add(p, mat_mul(p, s1, a), e1);
    let v = mat_add(p, mat_mul(p, s1, b), e2);
    let c = mat_add(p, v, message);
    lemma_params(set);
    lemma_transpose(st, 8, n);
    lemma_mat_mul(p, a, s, n, n, 8);
    lemma_mat_add(p, mat_mul(p, a, s), e, n, 8);
    lemma_mat_mul(p, s1, a, 8, n, n);
    lemma_mat_add(p, mat_mul(p, s1, a), e1, 8, n);
    lemma_mat_mul(p, s1, b, 8, n, 8);
    lemma_mat_add(p, mat_mul(p, s1, b), e2, 8, 8);
    lemma_mat_add(p, v, message, 8, 8);
    lemma_mat_add(p, c, mat_mul(p, b1, s), 8, 8);

    let sb = dot(n, row_of(s1, i), column_of(b, j));
    let bs = dot(n, row_of(b1, i), row_of(st, j));
    let se = dot(n, row_of(s1, i), column_of(e, j));
    let es = dot(n, row_of(e1, i), row_of(st, j));
    lemma_cancel(set, a, st, e, s1, e1, i, j);
    lemma_mul_entry(p, b1, s, 8, n, 8, i, j, row_of(b1, i), row_of(st, j));
    lemma_mul_add_entry(set, s1, b, e2, 8, n, 8, i, j);
    let (x, w) = (e2[i][j], message[i][j]);
    // `C[i,j]` is `sb + x + w` modulo `q`, and what is taken from it is `bs`.
    lemma_add_cong(v[i][j], sb + x, w, w, m);
    lemma_mod_word(v[i][j] + w, m);
    lemma_mod_word(bs, m);
    lemma_add_cong(c[i][j], sb + x + w, bs % m, bs, m);
    lemma_add_cong(sb - bs, se - es, x + w, x + w, m);
    assert(sb + x + w - bs == sb - bs + (x + w));
    let (r1, ce, r2, rt) = (row_of(s1, i), column_of(e, j), row_of(e1, i), row_of(st, j));
    lemma_sum_ext(n, |k: int| s1[i][k] * e[k][j], |k: int| r1(k) * ce(k));
    lemma_sum_ext(n, |k: int| e1[i][k] * st[j][k], |k: int| r2(k) * rt(k));
    assert(se - es + (x + w) == w + (se + x - es));
}

/// `B` of section 7.1.1.
spec fn public_matrix(p: Params, seed_se: Seq<u8>, z: Seq<u8>) -> Matrix {
    let (st, e) = key_matrices(p, seed_se);
    mat_add(p, mat_mul(p, generate(p, shake(p, z, p.len_a)), transpose(st)), e)
}

/// The parts of a key pair.
proof fn lemma_key_parts(set: ParamSet, s: Seq<u8>, seed_se: Seq<u8>, z: Seq<u8>)
    ensures
        ({
            let p = params(set);
            let (pk, sk) = keygen_internal(p, s, seed_se, z);
            let st = key_matrices(p, seed_se).0;
            &&& pk.len() == pk_len(p)
            &&& cut(pk, p.len_a / 8).0 == shake(p, z, p.len_a)
            &&& unpack(p, cut(pk, p.len_a / 8).1, p.n, p.n_hat) == public_matrix(p, seed_se, z)
            &&& sk == s + pk + st_to_bytes(p, st) + shake(p, pk, p.len_sec)
            &&& shaped(st, 8, p.n)
            &&& st_to_bytes(p, st).len() == 2 * p.n_hat * p.n
            &&& st_from_bytes(p, st_to_bytes(p, st)) == st
        }),
{
    let p = params(set);
    let n = p.n;
    let (st, e) = key_matrices(p, seed_se);
    let seed_a = shake(p, z, p.len_a);
    let a = generate(p, seed_a);
    let big_b = public_matrix(p, seed_se, z);
    let b = pack(p, big_b, n, 8);
    lemma_dimensions(set);
    lemma_shake(set, z, p.len_a);
    let r = strings16(bits(shake(p, seq![0x5Fu8] + seed_se, 32 * p.n * p.n_hat)));
    lemma_sample_matrix(p, r.subrange(0, (n * p.n_hat) as int), 8, n);
    lemma_st_round_trip(set, st);
    lemma_generate_shape(p, seed_a);
    lemma_transpose(st, 8, n);
    lemma_mat_mul(p, a, transpose(st), n, n, 8);
    lemma_sum_over_zq(set, mat_mul(p, a, transpose(st)), e, n, 8);
    lemma_unpack_pack(set, big_b, n, 8);
    let pk = seed_a + b;
    assert(keygen_internal(p, s, seed_se, z) == (pk, s + seed_a + b + st_to_bytes(p, st) + shake(p, pk, p.len_sec))) by {
        reveal(keygen_internal);
    }
    assert(s + seed_a + b =~= s + pk);
    assert(cut(pk, p.len_a / 8).0 =~= seed_a);
    assert(cut(pk, p.len_a / 8).1 =~= b);
}

/// Decryption returns the message if every entry of the noise is [`in_margin`], and does not if an
/// entry is outside the margin modulo `q`.
proof fn lemma_decrypts(set: ParamSet, s: Seq<u8>, key_seed_se: Seq<u8>, z: Seq<u8>, u: Seq<u8>, seed_se: Seq<u8>)
    requires
        u.len() == params(set).len_sec / 8,
    ensures
        ({
            let p = params(set);
            let (b1, c) = encrypt(p, keygen_internal(p, s, key_seed_se, z).0, u, seed_se);
            let u1 = decrypt(p, key_matrices(p, key_seed_se).0, b1, c);
            &&& over_zq(p, b1, 8, p.n)
            &&& over_zq(p, c, 8, 8)
            &&& (forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8
                ==> in_margin(p, #[trigger] error(p, key_seed_se, seed_se, i, j))) ==> u1 == u
            &&& forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8
                && !in_margin(p, centered(p, #[trigger] error(p, key_seed_se, seed_se, i, j))) ==> u1 != u
        }),
{
    let p = params(set);
    let n = p.n;
    let pk = keygen_internal(p, s, key_seed_se, z).0;
    let (st, e) = key_matrices(p, key_seed_se);
    let (s1, e1, e2) = noise_matrices(p, seed_se);
    let a = generate(p, shake(p, z, p.len_a));
    let b = public_matrix(p, key_seed_se, z);
    let message = encode(p, bits(u));
    let b1 = mat_add(p, mat_mul(p, s1, a), e1);
    let v = mat_add(p, mat_mul(p, s1, b), e2);
    let c = mat_add(p, v, message);
    lemma_dimensions(set);
    lemma_key_parts(set, s, key_seed_se, z);
    assert(encrypt(p, pk, u, seed_se) == (b1, c)) by {
        reveal(encrypt);
    }
    lemma_sample_matrix(p, strings16(bits(noise(p, seed_se))).subrange(0, (n * p.n_hat) as int), 8, n);
    lemma_generate_shape(p, shake(p, z, p.len_a));
    lemma_transpose(st, 8, n);
    lemma_mat_mul(p, a, transpose(st), n, n, 8);
    lemma_mat_add(p, mat_mul(p, a, transpose(st)), e, n, 8);
    lemma_mat_mul(p, s1, a, 8, n, n);
    lemma_sum_over_zq(set, mat_mul(p, s1, a), e1, 8, n);
    lemma_mat_mul(p, s1, b, 8, n, 8);
    lemma_mat_add(p, mat_mul(p, s1, b), e2, 8, 8);
    lemma_sum_over_zq(set, v, message, 8, 8);
    let m = mat_sub(p, c, mat_mul(p, b1, transpose(st)));
    let f = |i: int, j: int| error(p, key_seed_se, seed_se, i, j);
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 implies #[trigger] m[i][j] == (message[i][j] + f(i, j)) % q(p) by {
        lemma_decrypted_entry(set, a, st, e, s1, e1, e2, message, i, j);
    }
    reveal(decrypt);
    if forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> in_margin(p, #[trigger] error(p, key_seed_se, seed_se, i, j)) {
        lemma_decode_encode(set, u, f, m);
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8
        && !in_margin(p, centered(p, #[trigger] error(p, key_seed_se, seed_se, i, j))) implies bytes(decode(p, m)) != u by {
        lemma_decode_outside_margin(set, u, f(i, j), m, i, j);
    }
}

/// If every entry of `S' E + E" - E' S` is at least `-q / 2^(B+1)` and less than `q / 2^(B+1)`,
/// decapsulation returns the encapsulated secret.
pub(crate) proof fn lemma_correct(set: ParamSet, s: Seq<u8>, key_seed_se: Seq<u8>, z: Seq<u8>, u: Seq<u8>, salt: Seq<u8>)
    requires
        s.len() == params(set).len_sec / 8,
        u.len() == params(set).len_sec / 8,
        salt.len() == params(set).len_salt / 8,
        ({
            let p = params(set);
            let pk = keygen_internal(p, s, key_seed_se, z).0;
            let seed_se = cut(derive(p, shake(p, pk, p.len_sec), u, salt), p.len_se / 8).0;
            forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> in_margin(p, #[trigger] error(p, key_seed_se, seed_se, i, j))
        }),
    ensures
        ({
            let p = params(set);
            let (pk, sk) = keygen_internal(p, s, key_seed_se, z);
            let (c, ss) = encaps(p, pk, u, salt);
            decaps(p, c, sk) == ss
        }),
{
    let p = params(set);
    let (pk, sk) = keygen_internal(p, s, key_seed_se, z);
    let st = key_matrices(p, key_seed_se).0;
    let pkh = shake(p, pk, p.len_sec);
    let (seed_se, k) = cut(derive(p, pkh, u, salt), p.len_se / 8);
    let (b1, big_c) = encrypt(p, pk, u, seed_se);
    let (c1, c2) = (pack(p, b1, 8, p.n), pack(p, big_c, 8, 8));
    let c = c1 + c2 + salt;
    lemma_dimensions(set);
    lemma_key_parts(set, s, key_seed_se, z);
    lemma_decrypts(set, s, key_seed_se, z, u, seed_se);
    lemma_encaps(p, pk, u, salt);
    lemma_unpack_pack(set, b1, 8, p.n);
    lemma_unpack_pack(set, big_c, 8, 8);
    let (d, n) = (p.log_q, p.n);
    assert(d * 8 * n == d * n * 8) by (nonlinear_arith);
    assert(c1.len() == packed_len(p) && c2.len() == c2_len(p));
    let (front, rest) = cut(c, packed_len(p));
    assert(front =~= c1);
    assert(cut(rest, c2_len(p)).0 =~= c2);
    assert(cut(rest, c2_len(p)).1 =~= salt);
    lemma_decaps(p, c, s, pk, st_to_bytes(p, st), pkh);
}

/// The noise `S' E + E" - E' S` of encapsulating `u` and `salt` to the key of the seeds
/// `s || seedSE || z` is [`in_margin`] at every entry.
pub(crate) open spec fn noise_in_margin(p: Params, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>) -> bool {
    let key_seed_se = cut(cut(seed, p.len_sec / 8).1, p.len_se / 8).0;
    let pk = keygen(p, seed).0;
    let seed_se = cut(derive(p, shake(p, pk, p.len_sec), u, salt), p.len_se / 8).0;
    forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 ==> in_margin(p, #[trigger] error(p, key_seed_se, seed_se, i, j))
}

/// [`lemma_correct`] for the key pair of the seeds `s || seedSE || z`.
pub(crate) proof fn lemma_correct_for_seed(set: ParamSet, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>)
    requires
        seed.len() == seed_len(params(set)),
        u.len() == params(set).len_sec / 8,
        salt.len() == params(set).len_salt / 8,
        noise_in_margin(params(set), seed, u, salt),
    ensures
        ({
            let p = params(set);
            let (pk, sk) = keygen(p, seed);
            let (c, ss) = encaps(p, pk, u, salt);
            decaps(p, c, sk) == ss
        }),
{
    let p = params(set);
    let (s, rest) = cut(seed, p.len_sec / 8);
    let (seed_se, z) = cut(rest, p.len_se / 8);
    let pk = keygen_internal(p, s, seed_se, z).0;
    assert(keygen(p, seed).0 == pk);
    let coins = cut(derive(p, shake(p, pk, p.len_sec), u, salt), p.len_se / 8).0;
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 implies in_margin(p, #[trigger] error(p, seed_se, coins, i, j)) by {}
    lemma_correct(set, s, seed_se, z, u, salt);
}

/// The converse of [`lemma_correct_for_seed`]: if an entry of the noise is outside the margin modulo
/// `q`, decapsulation rejects the ciphertext, unless another `u` gives the same ciphertext.
pub(crate) proof fn lemma_fails_outside_margin(set: ParamSet, seed: Seq<u8>, u: Seq<u8>, salt: Seq<u8>, i: int, j: int)
    requires
        seed.len() == seed_len(params(set)),
        u.len() == params(set).len_sec / 8,
        salt.len() == params(set).len_salt / 8,
        0 <= i < 8,
        0 <= j < 8,
        ({
            let p = params(set);
            let key_seed_se = cut(cut(seed, p.len_sec / 8).1, p.len_se / 8).0;
            let seed_se = cut(derive(p, shake(p, keygen(p, seed).0, p.len_sec), u, salt), p.len_se / 8).0;
            !in_margin(p, centered(p, error(p, key_seed_se, seed_se, i, j)))
        }),
    ensures
        ({
            let p = params(set);
            let (pk, sk) = keygen(p, seed);
            let c = encaps(p, pk, u, salt).0;
            ||| decaps(p, c, sk) == shake(p, c + seed.take((p.len_sec / 8) as int), p.len_sec)
            ||| exists|u1: Seq<u8>| u1 != u && u1.len() == u.len() && #[trigger] encaps(p, pk, u1, salt).0 == c
        }),
{
    let p = params(set);
    let (s, rest) = cut(seed, p.len_sec / 8);
    let (key_seed_se, z) = cut(rest, p.len_se / 8);
    let (pk, sk) = keygen_internal(p, s, key_seed_se, z);
    let st = key_matrices(p, key_seed_se).0;
    let pkh = shake(p, pk, p.len_sec);
    let seed_se = cut(derive(p, pkh, u, salt), p.len_se / 8).0;
    let (b1, big_c) = encrypt(p, pk, u, seed_se);
    let (c1, c2) = (pack(p, b1, 8, p.n), pack(p, big_c, 8, 8));
    let c = c1 + c2 + salt;
    lemma_dimensions(set);
    lemma_key_parts(set, s, key_seed_se, z);
    lemma_decrypts(set, s, key_seed_se, z, u, seed_se);
    lemma_encaps(p, pk, u, salt);
    lemma_unpack_pack(set, b1, 8, p.n);
    lemma_unpack_pack(set, big_c, 8, 8);
    let (d, n) = (p.log_q, p.n);
    assert(d * 8 * n == d * n * 8) by (nonlinear_arith);
    let (front, back) = cut(c, packed_len(p));
    assert(front =~= c1);
    assert(cut(back, c2_len(p)).0 =~= c2);
    assert(cut(back, c2_len(p)).1 =~= salt);
    lemma_decaps(p, c, s, pk, st_to_bytes(p, st), pkh);
    let u1 = decrypt(p, st, b1, big_c);
    if (b1, big_c) == encrypt(p, pk, u1, cut(derive(p, pkh, u1, salt), p.len_se / 8).0) {
        lemma_encaps(p, pk, u1, salt);
        assert(u1.len() == u.len()) by {
            reveal(decrypt);
            super::message::lemma_decode_len(set, mat_sub(p, big_c, mat_mul(p, b1, transpose(st))));
            reveal(bytes);
        }
        assert(encaps(p, pk, u1, salt).0 == c);
    }
}

/// The private key of a seed has the parts and the range that a load asks for, and the hash of its
/// public key.
pub(crate) proof fn lemma_key_of_seed(set: ParamSet, seed: Seq<u8>)
    requires
        seed.len() == seed_len(params(set)),
    ensures
        ({
            let p = params(set);
            let (pk, sk) = keygen(p, seed);
            let parts = sk_parts(p, sk);
            &&& sk.len() == sk_len(p)
            &&& parts.0 == seed.take((p.len_sec / 8) as int)
            &&& parts.1 == pk
            &&& in_support(p, st_from_bytes(p, parts.2))
            &&& parts.3 == shake(p, pk, p.len_sec)
        }),
{
    let p = params(set);
    let (s, rest) = cut(seed, p.len_sec / 8);
    let (seed_se, z) = cut(rest, p.len_se / 8);
    let (pk, sk) = keygen_internal(p, s, seed_se, z);
    let (st, pkh) = (st_to_bytes(p, key_matrices(p, seed_se).0), shake(p, pk, p.len_sec));
    lemma_params(set);
    lemma_key_parts(set, s, seed_se, z);
    lemma_shake(set, pk, p.len_sec);
    super::support::lemma_key_in_support(p, seed_se);
    let parts = sk_parts(p, sk);
    assert(parts.0 =~= s && parts.1 =~= pk && parts.2 =~= st && parts.3 =~= pkh);
}

/// Under a key whose `pkh` is the hash of its `pk`, decapsulation returns the secret of an
/// encapsulation that gives `c`, or the hash of `c || s`.
pub(crate) proof fn lemma_accepts_only_encapsulations(set: ParamSet, sk: Seq<u8>, c: Seq<u8>)
    requires
        sk.len() == sk_len(params(set)),
        sk_parts(params(set), sk).3 == shake(params(set), sk_parts(params(set), sk).1, params(set).len_sec),
        c.len() == ct_len(params(set)),
    ensures
        ({
            let p = params(set);
            let (s, pk, _, _) = sk_parts(p, sk);
            let salt = c.skip((packed_len(p) + c2_len(p)) as int);
            ||| exists|u: Seq<u8>| u.len() == p.len_sec / 8 && #[trigger] encaps(p, pk, u, salt) == (c, decaps(p, c, sk))
            ||| decaps(p, c, sk) == shake(p, c + s, p.len_sec)
        }),
{
    let p = params(set);
    let (s, pk, st, pkh) = sk_parts(p, sk);
    assert(sk =~= s + pk + st + pkh);
    lemma_params(set);
    lemma_sizes(set);
    lemma_decaps(p, c, s, pk, st, pkh);
    let (c1, rest) = cut(c, packed_len(p));
    let (c2, salt) = cut(rest, c2_len(p));
    assert(salt =~= c.skip((packed_len(p) + c2_len(p)) as int));
    let (b1, big_c) = (unpack(p, c1, p.n_hat, p.n), unpack(p, c2, p.n_hat, p.n_hat));
    let u = decrypt(p, st_from_bytes(p, st), b1, big_c);
    let (seed_se, k) = cut(derive(p, pkh, u, salt), p.len_se / 8);
    if (b1, big_c) == encrypt(p, pk, u, seed_se) {
        assert(p.log_q * 8 * p.n == p.log_q * p.n * 8 && p.log_q * 8 * 8 == p.log_q * (8 * 8)) by (nonlinear_arith);
        lemma_pack_unpack(set, c1, 8, p.n);
        lemma_pack_unpack(set, c2, 8, 8);
        lemma_encaps(p, pk, u, salt);
        assert(c1 + c2 + salt =~= c);
        assert(u.len() == p.len_sec / 8) by {
            reveal(decrypt);
            let m = mat_sub(p, big_c, mat_mul(p, b1, transpose(st_from_bytes(p, st))));
            super::message::lemma_decode_len(set, m);
            reveal(bytes);
        }
        assert(encaps(p, pk, u, salt) == (c, decaps(p, c, sk)));
    }
}

} // verus!
