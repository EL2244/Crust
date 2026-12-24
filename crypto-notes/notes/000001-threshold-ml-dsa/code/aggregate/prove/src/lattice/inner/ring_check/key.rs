//! A key's rows (aggregate-inner-proof.md, section 3) and the absent key. The prover builds the key table
//! from these rows; verifiers take com from the registration.

use super::NP;
use crate::lattice::fq::Q;
#[cfg(feature = "wide")]
use crate::lattice::fq::{ZETA, invq, mulq};
use crate::lattice::set::K;
use crate::lattice::set::L;
use crate::lattice::set::PK_BYTES;
use crate::lattice::set::shake256;
use mldsa::Set::MlDsa65;
use mldsa::ring;

/// The nibbles of tr: R[36][u] = (tr[u / 2] >> 4 (u mod 2)) mod 16 for u < TRN, and 0 above.
pub(crate) const TRN: usize = 128;
/// A polynomial of 256 coefficients.
pub type Poly = [u32; 256];
/// x mod q, in [0, q).
#[inline]
pub(crate) fn modq(x: i64) -> u32 {
    x.rem_euclid(Q as i64) as u32
}
/// A key's rows, and the transforms of them that the prover reads.
#[derive(Clone)]
pub struct KeyRows {
    /// The rows in coefficient form.
    pub p: Box<[Poly; NP]>,
    /// R[5 k + a] with coefficient u times ZETA^-u, then FIPS 204's NTT, for products modulo Y^256 - 1.
    #[cfg(feature = "wide")]
    pub(crate) a_cyc: Box<[[Poly; L]; K]>,
    /// -R[30 + k] mod q, transformed as a_cyc.
    #[cfg(feature = "wide")]
    pub(crate) t_cyc: [Poly; K],
    /// FIPS 204's NTT of rows 0 to 35, for the witness builder's products modulo Y^256 + 1. Row 36 is zero.
    pub row: Box<crate::lattice::set::KeyRow>,
}
/// The transform of f[u] ZETA^-u.
#[cfg(feature = "wide")]
fn twist(f: &Poly) -> Poly {
    let z = invq(ZETA);
    let mut x = 1u32;
    let mut g = core::array::from_fn(|u| {
        let o = mulq(f[u] % Q, x);
        x = mulq(x, z);
        o
    });
    ring::ntt(&mut g);
    g
}
impl KeyRows {
    /// The rows of a public key: NTT^-1(A^[k][a]), -2^13 t1[k] mod q and the nibbles of tr.
    pub fn from_pk(pk: &[u8; PK_BYTES]) -> Self {
        let mut o = Box::new([[0u32; 256]; NP]);
        let rho = mldsa::encode::pk_decode(MlDsa65, pk, &mut o[K * L..K * L + K]);
        for k in 0..K {
            for l in 0..L {
                o[L * k + l] = mldsa::sample::expand_a_entry(&rho, k, l);
                ring::intt(&mut o[L * k + l]);
            }
            o[K * L + k] = o[K * L + k].map(|t| modq(-((t as i64) << 13)));
        }
        let tr = mldsa::hash::tr(pk);
        for u in 0..TRN {
            o[NP - 1][u] = ((tr[u / 2] >> (4 * (u % 2))) & 15) as u32;
        }
        Self::with_polys(o)
    }
    /// The absent key: rows 0 to 35 of the key whose bytes are the first 1,952 of SHAKE256 of
    /// "aggregate/absent-key", and R[36][u] = 16 for u < 128 (no nibble equals it) and 0 above.
    pub fn absent() -> Self {
        let label = "aggregate/absent-key";
        let pk: [u8; PK_BYTES] = shake256(&[label.as_bytes()]);
        let mut k = Self::from_pk(&pk);
        k.p[NP - 1] = [0; 256];
        for u in 0..TRN {
            k.p[NP - 1][u] = 16;
        }
        k
    }
    /// The key with these rows.
    pub(crate) fn with_polys(p: Box<[Poly; NP]>) -> Self {
        let mut row: Box<crate::lattice::set::KeyRow> =
            Box::new([[0u32; 256]; crate::lattice::set::KEY_POLYS]);
        for c in 0..K * L + K {
            row[c] = p[c];
            ring::ntt(&mut row[c]);
        }
        Self {
            #[cfg(feature = "wide")]
            a_cyc: Box::new(core::array::from_fn(|k| core::array::from_fn(|l| twist(&p[L * k + l])))),
            #[cfg(feature = "wide")]
            t_cyc: core::array::from_fn(|k| twist(&core::array::from_fn(|u| (Q - p[K * L + k][u]) % Q))),
            p,
            row,
        }
    }
}
