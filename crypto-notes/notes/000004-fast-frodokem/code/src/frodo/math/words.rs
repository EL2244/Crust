//! Matrices held as words, and what the definitions of `super::super::spec::kernels` say of them.

use super::super::params::ParamSet;
use super::super::params::Prg;
use super::super::spec::bits::*;
use super::super::spec::generate::*;
use super::super::spec::kem::*;
use super::super::spec::kernels::*;
use super::super::spec::sample::*;
use super::super::spec::*;
use super::bits::*;
use super::matrix::*;
use super::params::*;
use super::sums::*;
use crate::aes::spec::aes;
use crate::aes::spec::cipher;
use crate::aes::spec::schedule_128;
use crate::sha3::spec::*;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The matrix over `Z_q` that the words of `m` stand for, row by row.
#[verifier::opaque]
pub(crate) open spec fn mat(p: Params, m: Seq<u8>, n1: nat, n2: nat) -> Matrix {
    matrix(n1, n2, |i: int, j: int| word(m, i * n2 + j) % q(p))
}

/// `len` zero bytes.
pub(crate) open spec fn zero_bytes(len: nat) -> Seq<u8> {
    Seq::new(len, |_i: int| 0u8)
}

/// Every word of a matrix of 8 rows of `n` is below `q`.
#[verifier::opaque]
pub(crate) open spec fn all_reduced(p: Params, m: Seq<u8>) -> bool {
    forall|k: int, i: int| 0 <= k < 8 && 0 <= i < p.n ==> #[trigger] word(m, k * p.n + i) < q(p)
}

/// The word `w` read as a signed integer.
pub(crate) open spec fn signed_word(w: int) -> int {
    if w < 0x8000 { w } else { w - 0x1_0000 }
}

/// The matrix of signed integers that the words of `m` stand for, row by row.
#[verifier::opaque]
pub(crate) open spec fn smat(m: Seq<u8>, n1: nat, n2: nat) -> Matrix {
    matrix(n1, n2, |i: int, j: int| signed_word(word(m, i * n2 + j)))
}

/// The array of the samples of the words of `raw`.
#[verifier::opaque]
pub(crate) open spec fn samples_of(table: Seq<u8>, raw: Seq<u8>) -> Seq<u8> {
    Seq::new(
        raw.len(),
        |t: int|
            {
                let w = sample_word(table, word(raw, t / 2)) % 0x1_0000;
                (if t % 2 == 0 { w % 256 } else { w / 256 }) as u8
            },
    )
}

/// [`samples_of`] meets [`samples`].
pub(crate) proof fn lemma_samples_of(table: Seq<u8>, raw: Seq<u8>)
    ensures
        samples(table, raw, samples_of(table, raw)),
        samples_of(table, raw).len() == raw.len(),
{
    reveal(samples);
    reveal(samples_of);
    let s = samples_of(table, raw);
    assert forall|i: int| 0 <= i < raw.len() / 2 implies #[trigger] word(s, i) == sample_word(table, word(raw, i)) % 0x1_0000 by {
        assert((2 * i) / 2 == i && (2 * i + 1) / 2 == i && (2 * i) % 2 == 0 && (2 * i + 1) % 2 == 1);
    }
}

/// `C[i,j]` of section 6.7 before its reduction modulo `q`.
pub(crate) open spec fn entries(set: ParamSet, seed_a: Seq<u8>) -> spec_fn(int, int) -> int {
    match set.prg {
        Prg::Aes => aes_matrix(schedule_128(seed_a)),
        Prg::Shake => shake_matrix(seed_a, params(set).n),
    }
}

/// The shape and the entries of [`mat`].
pub(crate) proof fn lemma_mat(p: Params, m: Seq<u8>, n1: nat, n2: nat)
    ensures
        shaped(mat(p, m, n1, n2), n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> #[trigger] mat(p, m, n1, n2)[i][j] == word(m, i * n2 + j) % q(p),
{
    reveal(mat);
}

/// The shape and the entries of [`smat`].
pub(crate) proof fn lemma_smat(m: Seq<u8>, n1: nat, n2: nat)
    ensures
        shaped(smat(m, n1, n2), n1, n2),
        forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2 ==> #[trigger] smat(m, n1, n2)[i][j] == signed_word(word(m, i * n2 + j)),
{
    reveal(smat);
}

/// A word and its signed reading agree modulo `q`, and a second reduction changes nothing.
proof fn lemma_signed_word(set: ParamSet, w: int)
    ensures
        signed_word(w) % q(params(set)) == w % q(params(set)),
        (w % q(params(set))) % q(params(set)) == w % q(params(set)),
{
    lemma_params(set);
    lemma_mod_word(w, q(params(set)));
}

/// `(e + d) mod 2^16`, reduced modulo `q`, is the draft's sum of a product and a signed entry.
proof fn lemma_sum_entry(set: ParamSet, e: int, d: int)
    ensures
        ((e + d) % 0x1_0000) % q(params(set)) == (d % q(params(set)) + signed_word(e)) % q(params(set)),
{
    let m = q(params(set));
    lemma_params(set);
    lemma_mod_word(e + d, m);
    lemma_mod_word(d, m);
    lemma_signed_word(set, e);
    lemma_add_cong(d % m, d, signed_word(e), e, m);
}

/// The draft's `Sample` of the string of a word is the sample of the word, at most 12 from zero.
proof fn lemma_sample_word(set: ParamSet, table: Seq<u8>, w: int)
    requires
        is_table(set, table),
        0 <= w < 0x1_0000,
    ensures
        sample(params(set), string16(w)) == sample_word(table, w),
        -12 <= sample_word(table, w) <= 12,
{
    reveal(sample_word);
    let p = params(set);
    let r = string16(w);
    lemma2_to64();
    let f = |k: int| r[k + 1] * pow2(k as nat);
    assert forall|k: int| 0 <= k < 15 implies #[trigger] f(k) == bit(w / 2, k) * pow2(k as nat) by {
        lemma_bit_of_quotient(w, 1, k);
        assert(r[k + 1] == bit(w / 2, k));
    }
    lemma_sum_of_bits(w / 2, 15, f);
    let t = sum(15, f);
    assert(t == (w / 2) % 0x8000);
    assert(t == w / 2);
    let g = |i: int| if t > p.t_x[i] { 1int } else { 0int };
    let h = |i: int| if w / 2 > word(table, i) { 1int } else { 0int };
    lemma_sum_zero_tail(p.d, 12, h);
    lemma_sum_ext(p.d, g, h);
    lemma_sum_count(12, h);
    assert(r[0] == (w / 1) % 2);
}

/// [`lemma_generate`] for AES.
proof fn lemma_generate_aes(p: Params, seed_a: Seq<u8>, i: int, j: int)
    requires
        seed_a.len() == 16,
        0 <= i < p.n,
        0 <= j < p.n,
    ensures
        gen_aes(p, seed_a)[i][j] == aes_entry(schedule_128(seed_a), i, j) % q(p),
{
    hide(cipher);
    hide(schedule_128);
    hide(aes_input);
    reveal(aes_entry);
    let c = aes(seed_a, aes_input(i, j - j % 8));
    assert(c == cipher(aes_input(i, j - j % 8), 10, schedule_128(seed_a)));
    assert(gen_aes(p, seed_a)[i][j] == (c[2 * (j % 8) + 1] * 256 + c[2 * (j % 8)]) % q(p));
}

/// [`lemma_generate`] for SHAKE128.
proof fn lemma_generate_shake(p: Params, seed_a: Seq<u8>, i: int, j: int)
    requires
        0 <= i < p.n <= 0x1_0000,
        0 <= j < p.n,
    ensures
        gen_shake(p, seed_a)[i][j] == shake_entry(seed_a, p.n, i, j) % q(p),
{
    hide(shake128);
    reveal(shake_entry);
    lemma_bytes_of_string16(i);
    let b = row_input(seed_a, i);
    let row = shake128(b, 2 * p.n);
    lemma_shake128_len(b, 2 * p.n);
    lemma_strings_of_words(row, j);
    lemma_string16_value(word(row, j));
    assert(16 * p.n / 8 == 2 * p.n);
}

/// SHAKE128 gives the bytes asked for.
proof fn lemma_shake128_len(x: Seq<u8>, len: nat)
    ensures
        shake128(x, len).len() == len,
{
    lemma_squeeze_is_stream(finalized(x, 168, crate::sha3::SHAKE_PAD), 168, len);
}

/// The entries of `Gen` agree with [`entries`] modulo `q`.
proof fn lemma_generate(set: ParamSet, seed_a: Seq<u8>, i: int, j: int)
    requires
        seed_a.len() == 16,
        0 <= i < params(set).n,
        0 <= j < params(set).n,
    ensures
        generate(params(set), seed_a)[i][j] % q(params(set)) == entries(set, seed_a)(i, j) % q(params(set)),
{
    hide(gen_aes);
    hide(gen_shake);
    hide(schedule_128);
    reveal(generate);
    let p = params(set);
    lemma_signed_word(set, entries(set, seed_a)(i, j));
    match set.prg {
        Prg::Aes => lemma_generate_aes(p, seed_a, i, j),
        Prg::Shake => lemma_generate_shake(p, seed_a, i, j),
    }
}

/// The samples of the words `at .. at + n1 n2` of a stream are `SampleMatrix` of those strings of
/// the stream, and are [`small`].
pub(crate) proof fn lemma_sampled_part(set: ParamSet, table: Seq<u8>, raw: Seq<u8>, part: Seq<u8>, at: nat, n1: nat, n2: nat)
    requires
        is_table(set, table),
        raw.len() % 2 == 0,
        2 * (at + n1 * n2) <= raw.len(),
        samples(table, raw.subrange(2 * at as int, (2 * (at + n1 * n2)) as int), part),
    ensures
        smat(part, n1, n2) == sample_matrix(params(set), strings16(bits(raw)).subrange(at as int, (at + n1 * n2) as int), n1, n2),
        all_small(part),
{
    let p = params(set);
    let count = n1 * n2;
    let before = raw.subrange(2 * at as int, (2 * (at + count)) as int);
    let r = strings16(bits(raw)).subrange(at as int, (at + count) as int);
    lemma_strings_len(raw);
    assert(part.len() == 2 * count) by {
        reveal(samples);
    }
    assert forall|e: int| 0 <= e < count implies signed_word(#[trigger] word(part, e)) == sample(p, r[e]) && small(word(part, e)) by {
        let w = word(raw, at + e);
        lemma_strings_of_words(raw, at + e);
        lemma_sample_word(set, table, w);
        assert(word(before, e) == w);
        assert(word(part, e) == sample_word(table, w) % 0x1_0000) by {
            reveal(samples);
        }
    }
    assert(all_small(part)) by {
        reveal(all_small);
    }
    lemma_smat(part, n1, n2);
    lemma_sample_matrix(p, r, n1, n2);
    assert forall|i: int, j: int| 0 <= i < n1 && 0 <= j < n2
        implies #[trigger] smat(part, n1, n2)[i][j] == sample_matrix(p, r, n1, n2)[i][j] by {
        lemma_index(i, j, n1, n2);
    }
    lemma_matrix_eq(smat(part, n1, n2), sample_matrix(p, r, n1, n2), n1, n2);
}

/// `B = A S + E` from [`adds_as`].
pub(crate) proof fn lemma_as(set: ParamSet, seed_a: Seq<u8>, st: Seq<u8>, e: Seq<u8>, b: Seq<u8>)
    requires
        seed_a.len() == 16,
        st.len() == 16 * params(set).n,
        e.len() == st.len(),
        b.len() == st.len(),
        adds_as(params(set).n, entries(set, seed_a), st, e, b),
    ensures
        mat(params(set), b, params(set).n, 8) == mat_add(
            params(set),
            mat_mul(params(set), generate(params(set), seed_a), transpose(smat(st, 8, params(set).n))),
            smat(e, params(set).n, 8),
        ),
{
    let p = params(set);
    let n = p.n;
    let a = entries(set, seed_a);
    let (big_a, big_st, big_e) = (generate(p, seed_a), smat(st, 8, n), smat(e, n, 8));
    let big_s = transpose(big_st);
    let product = mat_mul(p, big_a, big_s);
    lemma_params(set);
    lemma_generate_shape(p, seed_a);
    lemma_smat(st, 8, n);
    lemma_smat(e, n, 8);
    lemma_mat(p, b, n, 8);
    lemma_transpose(big_st, 8, n);
    lemma_mat_mul(p, big_a, big_s, n, n, 8);
    lemma_mat_add(p, product, big_e, n, 8);
    assert forall|i: int, k: int| 0 <= i < n && 0 <= k < 8
        implies #[trigger] mat(p, b, n, 8)[i][k] == mat_add(p, product, big_e)[i][k] by {
        let f = |j: int| a(i, j);
        let g = |j: int| word(st, k * n + j);
        assert forall|j: int| 0 <= j < n implies big_a[i][j] % q(p) == #[trigger] f(j) % q(p) by {
            lemma_generate(set, seed_a, i, j);
        }
        assert forall|j: int| 0 <= j < n implies big_s[j][k] % q(p) == #[trigger] g(j) % q(p) by {
            lemma_signed_word(set, g(j));
        }
        lemma_mul_entry(p, big_a, big_s, n, n, 8, i, k, f, g);
        assert(i * 8 + k == 8 * i + k);
        assert(word(b, 8 * i + k) == (word(e, 8 * i + k) + dot(n, f, g)) % 0x1_0000) by {
            reveal(adds_as);
        }
        lemma_sum_entry(set, word(e, 8 * i + k), dot(n, f, g));
    }
    lemma_matrix_eq(mat(p, b, n, 8), mat_add(p, product, big_e), n, 8);
}

/// `B' = S' A + E'` from [`adds_sa`].
pub(crate) proof fn lemma_sa(set: ParamSet, seed_a: Seq<u8>, s: Seq<u8>, e: Seq<u8>, b: Seq<u8>)
    requires
        seed_a.len() == 16,
        s.len() == 16 * params(set).n,
        e.len() == s.len(),
        b.len() == s.len(),
        adds_sa(params(set).n, entries(set, seed_a), s, e, b),
    ensures
        mat(params(set), b, 8, params(set).n) == mat_add(
            params(set),
            mat_mul(params(set), smat(s, 8, params(set).n), generate(params(set), seed_a)),
            smat(e, 8, params(set).n),
        ),
{
    let p = params(set);
    let n = p.n;
    let a = entries(set, seed_a);
    let (big_a, big_s, big_e) = (generate(p, seed_a), smat(s, 8, n), smat(e, 8, n));
    let product = mat_mul(p, big_s, big_a);
    lemma_params(set);
    lemma_generate_shape(p, seed_a);
    lemma_smat(s, 8, n);
    lemma_smat(e, 8, n);
    lemma_mat(p, b, 8, n);
    lemma_mat_mul(p, big_s, big_a, 8, n, n);
    lemma_mat_add(p, product, big_e, 8, n);
    assert forall|k: int, j: int| 0 <= k < 8 && 0 <= j < n
        implies #[trigger] mat(p, b, 8, n)[k][j] == mat_add(p, product, big_e)[k][j] by {
        let f = |i: int| word(s, k * n + i);
        let g = |i: int| a(i, j);
        assert forall|i: int| 0 <= i < n implies big_s[k][i] % q(p) == #[trigger] f(i) % q(p) by {
            lemma_signed_word(set, f(i));
        }
        assert forall|i: int| 0 <= i < n implies big_a[i][j] % q(p) == #[trigger] g(i) % q(p) by {
            lemma_generate(set, seed_a, i, j);
        }
        lemma_mul_entry(p, big_s, big_a, 8, n, n, k, j, f, g);
        assert(word(b, k * n + j) == (word(e, k * n + j) + dot(n, f, g)) % 0x1_0000) by {
            reveal(adds_sa);
        }
        lemma_sum_entry(set, word(e, k * n + j), dot(n, f, g));
    }
    lemma_matrix_eq(mat(p, b, 8, n), mat_add(p, product, big_e), 8, n);
}

/// `B' S` from [`is_dot8`], with `B'` in `x` and `S^T` in `y`.
pub(crate) proof fn lemma_bs(set: ParamSet, x: Seq<u8>, y: Seq<u8>, out: Seq<u8>)
    requires
        x.len() == 16 * params(set).n,
        y.len() == x.len(),
        out.len() == 128,
        is_dot8(params(set).n, x, y, out),
    ensures
        mat(params(set), out, 8, 8) == mat_mul(params(set), mat(params(set), x, 8, params(set).n), transpose(smat(y, 8, params(set).n))),
{
    let p = params(set);
    let n = p.n;
    let (big_x, big_y) = (mat(p, x, 8, n), smat(y, 8, n));
    let big_s = transpose(big_y);
    lemma_params(set);
    lemma_mat(p, x, 8, n);
    lemma_smat(y, 8, n);
    lemma_mat(p, out, 8, 8);
    lemma_transpose(big_y, 8, n);
    lemma_mat_mul(p, big_x, big_s, 8, n, 8);
    assert forall|a: int, b: int| 0 <= a < 8 && 0 <= b < 8
        implies #[trigger] mat(p, out, 8, 8)[a][b] == mat_mul(p, big_x, big_s)[a][b] by {
        let f = |j: int| word(x, a * n + j);
        let g = |j: int| word(y, b * n + j);
        assert forall|j: int| 0 <= j < n implies big_x[a][j] % q(p) == #[trigger] f(j) % q(p) by {
            lemma_signed_word(set, f(j));
        }
        assert forall|j: int| 0 <= j < n implies big_s[j][b] % q(p) == #[trigger] g(j) % q(p) by {
            lemma_signed_word(set, g(j));
        }
        lemma_mul_entry(p, big_x, big_s, 8, n, 8, a, b, f, g);
        assert(a * 8 + b == 8 * a + b);
        assert(word(out, 8 * a + b) == dot(n, f, g) % 0x1_0000) by {
            reveal(is_dot8);
        }
        lemma_mod_word(dot(n, f, g), q(p));
    }
    lemma_matrix_eq(mat(p, out, 8, 8), mat_mul(p, big_x, big_s), 8, 8);
}

/// `(S' B)^T` from [`is_dot8`], with `B^T` in `x` and `S'` in `y`.
pub(crate) proof fn lemma_sb(set: ParamSet, x: Seq<u8>, y: Seq<u8>, out: Seq<u8>, b: Matrix)
    requires
        x.len() == 16 * params(set).n,
        y.len() == x.len(),
        out.len() == 128,
        is_dot8(params(set).n, x, y, out),
        b.len() == params(set).n,
        forall|i: int| 0 <= i < b.len() ==> (#[trigger] b[i]).len() == 8,
        mat(params(set), x, 8, params(set).n) == transpose(b),
    ensures
        transpose(mat(params(set), out, 8, 8)) == mat_mul(params(set), smat(y, 8, params(set).n), b),
{
    let p = params(set);
    let n = p.n;
    let (big_out, big_s) = (mat(p, out, 8, 8), smat(y, 8, n));
    lemma_params(set);
    lemma_mat(p, x, 8, n);
    lemma_smat(y, 8, n);
    lemma_mat(p, out, 8, 8);
    lemma_transpose(b, n, 8);
    lemma_transpose(big_out, 8, 8);
    lemma_mat_mul(p, big_s, b, 8, n, 8);
    assert forall|k: int, i: int| 0 <= k < 8 && 0 <= i < 8
        implies #[trigger] transpose(big_out)[k][i] == mat_mul(p, big_s, b)[k][i] by {
        let f = |j: int| word(x, i * n + j);
        let g = |j: int| word(y, k * n + j);
        assert forall|j: int| 0 <= j < n implies big_s[k][j] % q(p) == #[trigger] g(j) % q(p) by {
            lemma_signed_word(set, g(j));
        }
        assert forall|j: int| 0 <= j < n implies b[j][i] % q(p) == #[trigger] f(j) % q(p) by {
            assert(transpose(b)[i][j] == b[j][i]);
            assert(mat(p, x, 8, n)[i][j] == f(j) % q(p));
            lemma_signed_word(set, f(j));
        }
        lemma_mul_entry(p, big_s, b, 8, n, 8, k, i, g, f);
        lemma_dot_comm(n, f, g);
        assert(i * 8 + k == 8 * i + k);
        assert(word(out, 8 * i + k) == dot(n, f, g) % 0x1_0000) by {
            reveal(is_dot8);
        }
        lemma_mod_word(dot(n, f, g), q(p));
        assert(big_out[i][k] == word(out, i * 8 + k) % q(p));
    }
    lemma_matrix_eq(transpose(big_out), mat_mul(p, big_s, b), 8, 8);
}

/// The words of `S^T` are its bytes in the private key, both ways.
pub(crate) proof fn lemma_st_bytes(set: ParamSet, st: Seq<u8>)
    requires
        st.len() == 16 * params(set).n,
    ensures
        st_to_bytes(params(set), smat(st, 8, params(set).n)) == st,
        st_from_bytes(params(set), st) == smat(st, 8, params(set).n),
{
    lemma_st_to_bytes(set, st);
    lemma_st_from_bytes(set, st);
}

/// Bit `8 j + k` of the strings of `S^T` is bit `k` of byte `j` of `st`.
proof fn lemma_st_bit(st: Seq<u8>, n: nat, j: int, k: int)
    requires
        0 < n,
        st.len() == 16 * n,
        0 <= j < 16 * n,
        0 <= k < 8,
    ensures
        ({
            let t = 8 * j + k;
            string16(smat(st, 8, n)[t / 16 / n as int][t / 16 % n as int])[t % 16] == bit(st[j] as int, k)
        }),
{
    let (t, e) = (8 * j + k, j / 2);
    assert(t / 16 == e && t % 16 == 8 * (j % 2) + k);
    lemma_row_column(e, 8, n);
    lemma_smat(st, 8, n);
    let w = word(st, e);
    assert(smat(st, 8, n)[e / n as int][e % n as int] == signed_word(w));
    lemma2_to64();
    lemma_bit_add_multiple(w, -1, 16, t % 16);
    assert(w + pow2(16) * -1 == w - 0x1_0000);
    lemma_bit_of_word(st, e, k);
}

/// The bytes of the signed entries of `st` are `st`.
proof fn lemma_st_to_bytes(set: ParamSet, st: Seq<u8>)
    requires
        st.len() == 16 * params(set).n,
    ensures
        st_to_bytes(params(set), smat(st, 8, params(set).n)) == st,
{
    reveal(st_to_bytes);
    let p = params(set);
    let m = smat(st, 8, p.n);
    lemma_dimensions(set);
    let b = Seq::new(16 * p.n_hat * p.n, |t: int| string16(m[t / 16 / p.n as int][t / 16 % p.n as int])[t % 16]);
    assert(st_to_bytes(p, m) == bytes(b));
    assert forall|j: int| 0 <= j < st.len() implies bytes(b).len() == st.len() && #[trigger] bytes(b)[j] == st[j] by {
        assert forall|k: int| 0 <= k < 8 implies b[8 * j + k] == #[trigger] bit(st[j] as int, k) by {
            lemma_st_bit(st, p.n, j, k);
        }
        lemma_byte_of_bits(b, j, st[j] as int);
    }
    assert(bytes(b)[0] == st[0]);
    assert(bytes(b) =~= st);
}

/// The signed strings of `st` are its words read as signed integers.
proof fn lemma_st_from_bytes(set: ParamSet, st: Seq<u8>)
    requires
        st.len() == 16 * params(set).n,
    ensures
        st_from_bytes(params(set), st) == smat(st, 8, params(set).n),
{
    reveal(st_from_bytes);
    let p = params(set);
    let n = p.n;
    lemma_smat(st, 8, n);
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < n implies #[trigger] st_from_bytes(p, st)[i][j] == smat(st, 8, n)[i][j] by {
        lemma_index(i, j, 8, n);
        lemma_strings_of_words(st, i * n + j);
        lemma_string16_value(word(st, i * n + j));
    }
    lemma_matrix_eq(st_from_bytes(p, st), smat(st, 8, n), 8, n);
}

/// Two arrays stand for the same matrix exactly when their words agree modulo `q`.
pub(crate) proof fn lemma_mat_eq(set: ParamSet, x: Seq<u8>, y: Seq<u8>, n1: nat, n2: nat)
    requires
        x.len() == 2 * (n1 * n2),
        y.len() == x.len(),
    ensures
        (mat(params(set), x, n1, n2) == mat(params(set), y, n1, n2))
            == (forall|i: int| 0 <= i < n1 * n2 ==> #[trigger] word(x, i) % q(params(set)) == word(y, i) % q(params(set))),
{
    let p = params(set);
    let (a, b) = (mat(p, x, n1, n2), mat(p, y, n1, n2));
    reveal(mat);
    if a == b {
        assert forall|i: int| 0 <= i < n1 * n2 implies #[trigger] word(x, i) % q(p) == word(y, i) % q(p) by {
            assert(n2 > 0) by (nonlinear_arith)
                requires
                    0 <= i < n1 * n2,
            ;
            let (r, c) = (i / n2 as int, i % n2 as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, n2 as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(i, n2 as int);
            assert(0 <= r < n1 && r * n2 + c == i) by (nonlinear_arith)
                requires
                    0 <= i < n1 * n2,
                    i == n2 * r + c,
                    0 <= c < n2,
            ;
            assert(a[r][c] == word(x, r * n2 + c) % q(p));
            assert(b[r][c] == word(y, r * n2 + c) % q(p));
        }
    }
    if forall|i: int| 0 <= i < n1 * n2 ==> #[trigger] word(x, i) % q(p) == word(y, i) % q(p) {
        assert forall|r: int| 0 <= r < n1 implies #[trigger] a[r] == b[r] by {
            assert forall|c: int| 0 <= c < n2 implies #[trigger] a[r][c] == b[r][c] by {
                assert(0 <= r * n2 + c < n1 * n2) by (nonlinear_arith)
                    requires
                        0 <= r < n1,
                        0 <= c < n2,
                ;
                assert(word(x, r * n2 + c) % q(p) == word(y, r * n2 + c) % q(p));
            }
            assert(a[r] =~= b[r]);
        }
        assert(a =~= b);
    }
}

} // verus!
