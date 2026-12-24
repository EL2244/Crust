//! The parts of ML-DSA-65 that the protocol uses, on flat vectors of coefficients. The ring and the matrix come from
//! common/mldsa. mu, the commitment hash with w1Encode, and SampleInBall are written here over hash::h, since the proof
//! models H as one oracle of src/hash.rs and the translation to Lean reads them there; a test holds each equal to
//! common/mldsa's own.
use crate::hash;
use mldsa::ring::{Q as MODULUS, intt};
use mldsa::{MAX_K, MAX_L, Matrix, Poly, Set};
use zeroize::Zeroizing;

/// The parameter set.
pub const SET: Set = Set::MlDsa65;
/// The modulus q.
pub const Q: u64 = MODULUS as u64;
/// The coefficients of y, s1 and z.
pub const LEN_L: usize = 5 * 256;
/// The coefficients of y', s2 and w.
pub const LEN_K: usize = 6 * 256;
/// The bytes of a public key.
pub const PK_BYTES: usize = 1_952;
/// The bytes of a signature.
pub const SIGNATURE_BYTES: usize = 3_309;

/// Polynomials from a flat vector of values below q.
fn polys<const M: usize>(x: &[u64], count: usize) -> Zeroizing<[Poly; M]> {
    let mut out = Zeroizing::new([[0; 256]; M]);
    for r in 0..count {
        for j in 0..256 {
            out[r][j] = x[256 * r + j] as u32;
        }
    }
    out
}

/// A public key, decoded and expanded.
pub struct PublicKey {
    bytes: [u8; PK_BYTES],
    a: Matrix,
    tr: [u8; 64],
}

/// The first bytes of H on an input.
fn h_first<const N: usize>(input: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&hash::h(input)[..N]);
    out
}

impl PublicKey {
    /// The key of these bytes, with its matrix and its hash.
    pub fn decode(bytes: &[u8; PK_BYTES]) -> Self {
        let mut rho = [0; 32];
        rho.copy_from_slice(&bytes[..32]);
        Self { bytes: *bytes, a: hash::matrix(&rho), tr: h_first(bytes) }
    }

    /// The encoded key.
    pub fn bytes(&self) -> &[u8; PK_BYTES] {
        &self.bytes
    }

    /// mu for a formatted message M'.
    pub fn mu(&self, formatted: &[u8]) -> [u8; 64] {
        let mut input = self.tr.to_vec();
        input.extend_from_slice(formatted);
        h_first(&input)
    }

    /// A y modulo q, for y of 1,280 values below q.
    pub fn times_a(&self, y: &[u64]) -> Zeroizing<Vec<u64>> {
        let (y, mut w) = (polys::<MAX_L>(y, 5), Zeroizing::new([[0; 256]; MAX_K]));
        self.a.times(&y[..], &mut w[..]);
        let mut out = Zeroizing::new(Vec::with_capacity(LEN_K));
        for r in 0..6 {
            for j in 0..256 {
                out.push(w[r][j] as u64);
            }
        }
        out
    }

    /// The coefficients of the entry of A at this row and column.
    pub fn entry(&self, row: usize, column: usize) -> Poly {
        let mut a = self.a.rows[row][column];
        intt(&mut a);
        a
    }
}

/// The commitment hash of mu and the high bits w1, 1,536 values below 16. w1Encode packs two values into a byte.
pub fn commitment_hash(mu: &[u8; 64], w1: &[i64]) -> [u8; 48] {
    let mut input = mu.to_vec();
    for k in 0..LEN_K / 2 {
        input.push((w1[2 * k] + 16 * w1[2 * k + 1]) as u8);
    }
    h_first(&input)
}

/// SampleInBall on 256 bytes of H. If they run out, which has chance below 2^-256, c has fewer than 49 coefficients
/// other than 0, and the pick refuses it.
pub fn challenge(c_tilde: &[u8; 48]) -> [i64; 256] {
    let (bytes, mut c, mut i) = (hash::h(c_tilde), [0; 256], 207);
    for at in 8..256 {
        let j = bytes[at] as usize;
        if i < 256 && j <= i {
            let n = i - 207;
            c[i] = c[j];
            c[j] = if (bytes[n / 8] >> (n % 8)) % 2 == 1 { -1 } else { 1 };
            i += 1;
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::ring::centre;

    #[test]
    fn these_parts_equal_common_mldsa() {
        for k in 0..64u8 {
            let pk: [u8; PK_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(31) ^ k);
            let key = PublicKey::decode(&pk);
            let formatted = [0u8, 0, k, k.wrapping_add(1)];
            assert_eq!(key.mu(&formatted), mldsa::hash::mu_internal(&mldsa::hash::tr(&pk), &formatted));
            let mu: [u8; 64] = core::array::from_fn(|i| (i as u8) ^ k.wrapping_mul(7));
            let w1: Vec<i64> = (0..LEN_K).map(|i| ((i * 7 + k as usize) % 16) as i64).collect();
            let mut polys = [[0u32; 256]; MAX_K];
            for i in 0..LEN_K {
                polys[i / 256][i % 256] = w1[i] as u32;
            }
            let c_tilde = commitment_hash(&mu, &w1);
            assert_eq!(c_tilde[..], mldsa::hash::commitment_hash(SET, &mu, &polys[..6])[..48]);
            let (theirs, ok) = mldsa::sample::try_challenge(SET, &c_tilde);
            assert!(ok);
            let ours = challenge(&c_tilde);
            assert!((0..256).all(|i| ours[i] == centre(theirs[i]) as i64));
        }
    }
}
