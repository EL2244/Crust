//! ML-DSA-65's parameters (FIPS 204) and the numbers of the plane block that follow from them
//! (aggregate-inner-proof.md, section 2). The assertions at the end tie them to the literals of the
//! specification.

use mldsa::Set::MlDsa65;

const S: mldsa::Params = MlDsa65.params();
/// The bytes of a public key.
pub const PK_BYTES: usize = MlDsa65.pk_len();
/// The bytes of a signature.
pub const SIG_BYTES: usize = MlDsa65.sig_len();

/// The rows of A: the polynomials of w, w1, y and the hint.
pub const K: usize = S.k;
/// The columns of A: the polynomials of z.
pub const L: usize = S.l;
/// The factors of one ring equation: z_0 to z_(L-1), then c.
pub const LC: usize = L + 1;
/// A key's rows in half 0 (aggregate-inner-proof.md, section 3): K L of A, K of t1 and one of tr.
pub const KEY_POLYS: usize = K * L + K + 1;
/// The coefficients of c that are not zero.
pub const TAU: usize = S.tau;
/// The most ones that a hint holds.
pub const OMEGA: usize = S.omega;
/// The bytes of c~.
pub const CT_BYTES: usize = S.hash;
/// The 64-bit words of c~.
pub const CT_WORDS: usize = CT_BYTES / 8;
/// The 64-bit words of w1Encode(w1).
pub(crate) const W1_WORDS: usize = MlDsa65.w1_len() / 8;

/// The values of a high part, so that gamma2 = (q - 1) / (2 BUCKETS).
pub(crate) const BUCKETS: u32 = S.cells;
/// gamma2.
pub(crate) const G2: u32 = S.gamma2;
/// The factor in 32 w - 1 = k' + 32 (v' + x) with k' < 32 (aggregate-inner-proof.md, section 2).
pub(crate) const Y_MUL: u32 = 2 * BUCKETS;
/// The offset that makes z non-negative: Z = z + Z_OFF lies in [0, B_Z].
pub const Z_OFF: u32 = S.gamma1 - S.beta - 1;
/// The largest value of Z.
pub const B_Z: u32 = 2 * Z_OFF;
/// Z = sum_(e < Z_LOW) 2^e Z_e + Z_TOP Z_(Z_LOW): the low bits of Z have their own weights, and the top bit
/// weighs Z_TOP.
pub const Z_LOW: usize = S.gamma1.trailing_zeros() as usize;
/// The weight of Z's top bit.
pub const Z_TOP: u32 = B_Z - ((1 << Z_LOW) - 1);
/// v' = sum_(e < V_LOW) 2^e v'_e + V_TOP v'_(V_LOW): the top bit of v' weighs V_TOP.
pub(crate) const V_LOW: usize = G2.ilog2() as usize;
/// The weight of the top bit of v'.
pub const V_TOP: u32 = G2 - (1 << V_LOW);

/// The row of A^[k][m] (m < L), or of t1[k] (m = L), among a key's rows: 5 k + m, or 30 + k.
#[inline(always)]
pub const fn col(k: usize, m: usize) -> usize {
    if m < L { L * k + m } else { K * L + k }
}

const _: () = {
    assert!(
        K == 6 && L == 5 && KEY_POLYS == 37 && TAU == 49 && OMEGA == 55 && CT_WORDS == 6 && W1_WORDS == 96
    );
    assert!(
        G2 == 261888
            && Y_MUL == 32
            && Z_OFF == 524091
            && B_Z == 1048182
            && Z_LOW == 19
            && Z_TOP == 1048182 - ((1 << 19) - 1)
            && V_LOW == 17
            && V_TOP == 261888 - (1 << 17)
    );
};
/// A key's rows in half 0, 256 coefficients each.
pub type KeyRow = [[u32; 256]; KEY_POLYS];
/// SHAKE256 of the parts, one after the other.
pub fn shake256<const OUT: usize>(parts: &[&[u8]]) -> [u8; OUT] {
    let mut xof = mldsa::Xof::shake256();
    for p in parts {
        xof.absorb(p)
    }
    let mut out = [0; OUT];
    xof.finish().squeeze(&mut out);
    out
}
