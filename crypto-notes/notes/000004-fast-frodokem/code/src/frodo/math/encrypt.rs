//! The steps that encapsulation and decapsulation share.

use super::super::spec::bits::*;
use super::super::spec::codec::*;
use super::super::spec::generate::generate;
use super::super::spec::kem::*;
use super::super::spec::sample::sample_matrix;
use super::super::spec::*;
use vstd::prelude::*;

verus! {

/// The bytes of the strings `r^(i)` of sections 7.2 and 7.3.
pub(crate) open spec fn noise(p: Params, seed_se: Seq<u8>) -> Seq<u8> {
    shake(p, seq![0x96u8] + seed_se, 16 * (2 * p.n * p.n_hat + p.n_hat * p.n_hat))
}

/// `(S', E', E")`.
pub(crate) open spec fn noise_matrices(p: Params, seed_se: Seq<u8>) -> (Matrix, Matrix, Matrix) {
    let m = (p.n * p.n_hat) as int;
    let r = strings16(bits(noise(p, seed_se)));
    (
        sample_matrix(p, r.subrange(0, m), p.n_hat, p.n),
        sample_matrix(p, r.subrange(m, 2 * m), p.n_hat, p.n),
        sample_matrix(p, r.subrange(2 * m, 2 * m + p.n_hat * p.n_hat), p.n_hat, p.n_hat),
    )
}

/// `(B', C)` for the message `u` and the seed `seedSE`.
#[verifier::opaque]
pub(crate) open spec fn encrypt(p: Params, pk: Seq<u8>, u: Seq<u8>, seed_se: Seq<u8>) -> (Matrix, Matrix) {
    let (seed_a, b) = cut(pk, p.len_a / 8);
    let (s1, e1, e2) = noise_matrices(p, seed_se);
    (
        mat_add(p, mat_mul(p, s1, generate(p, seed_a)), e1),
        mat_add(p, mat_add(p, mat_mul(p, s1, unpack(p, b, p.n, p.n_hat)), e2), encode(p, bits(u))),
    )
}

/// `u'` of section 7.3 for `S^T = st`.
#[verifier::opaque]
pub(crate) open spec fn decrypt(p: Params, st: Matrix, b1: Matrix, c: Matrix) -> Seq<u8> {
    bytes(decode(p, mat_sub(p, c, mat_mul(p, b1, transpose(st)))))
}

/// `seedSE || k`.
pub(crate) open spec fn derive(p: Params, pkh: Seq<u8>, u: Seq<u8>, salt: Seq<u8>) -> Seq<u8> {
    shake(p, pkh + u + salt, p.len_se + p.len_sec)
}

/// Section 7.2 in these terms.
pub(crate) proof fn lemma_encaps(p: Params, pk: Seq<u8>, u: Seq<u8>, salt: Seq<u8>)
    ensures
        ({
            let (seed_se, k) = cut(derive(p, shake(p, pk, p.len_sec), u, salt), p.len_se / 8);
            let (b1, c) = encrypt(p, pk, u, seed_se);
            let ct = pack(p, b1, p.n_hat, p.n) + pack(p, c, p.n_hat, p.n_hat) + salt;
            encaps(p, pk, u, salt) == (ct, shake(p, ct + k, p.len_sec))
        }),
{
    reveal(encaps);
    reveal(encrypt);
}

/// Section 7.3 in these terms, for `sk = s || pk || S^T || pkh`.
pub(crate) proof fn lemma_decaps(p: Params, c: Seq<u8>, s: Seq<u8>, pk: Seq<u8>, st: Seq<u8>, pkh: Seq<u8>)
    requires
        c.len() == ct_len(p),
        s.len() == p.len_sec / 8,
        pk.len() == pk_len(p),
        st.len() == 2 * p.n_hat * p.n,
    ensures
        ({
            let (c1, rest) = cut(c, packed_len(p));
            let (c2, salt) = cut(rest, c2_len(p));
            let (b1, big_c) = (unpack(p, c1, p.n_hat, p.n), unpack(p, c2, p.n_hat, p.n_hat));
            let u1 = decrypt(p, st_from_bytes(p, st), b1, big_c);
            let (seed_se1, k1) = cut(derive(p, pkh, u1, salt), p.len_se / 8);
            let again = encrypt(p, pk, u1, seed_se1);
            let k_hat = if b1 == again.0 && big_c == again.1 { k1 } else { s };
            decaps(p, c, s + pk + st + pkh) == shake(p, c + k_hat, p.len_sec)
        }),
{
    reveal(decaps);
    reveal(encrypt);
    reveal(decrypt);
    let sk = s + pk + st + pkh;
    let (c1, rest) = cut(c, packed_len(p));
    let (c2, salt) = cut(rest, c2_len(p));
    assert(c1 + c2 + salt =~= c);
    let (s0, r0) = cut(sk, p.len_sec / 8);
    let (a0, r1) = cut(r0, p.len_a / 8);
    let (b0, r2) = cut(r1, packed_len(p));
    let (t0, h0) = cut(r2, 2 * p.n_hat * p.n);
    assert(s0 =~= s);
    assert(a0 =~= cut(pk, p.len_a / 8).0);
    assert(b0 =~= cut(pk, p.len_a / 8).1);
    assert(t0 =~= st);
    assert(h0 =~= pkh);
}

} // verus!
