//! ML-KEM (FIPS 203) with the internal, deterministic functions that the memo standard names, and the decryption
//! without re-encryption that rule 7 uses for its first test.
#![allow(deprecated)]
use ml_kem::{Decapsulate, ExpandedKeyEncoding, KeyExport};
use sha3::{Digest, Sha3_256, Sha3_512};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kem {
    MlKem512 = 1,
    MlKem768 = 2,
    MlKem1024 = 3,
}

macro_rules! each {
    ($kem:expr, $m:ident, $body:expr) => {
        match $kem {
            Kem::MlKem512 => {
                use ml_kem::ml_kem_512 as $m;
                $body
            }
            Kem::MlKem768 => {
                use ml_kem::ml_kem_768 as $m;
                $body
            }
            Kem::MlKem1024 => {
                use ml_kem::ml_kem_1024 as $m;
                $body
            }
        }
    };
}

const Q: u32 = 3329;

impl Kem {
    pub const ALL: [Kem; 3] = [Kem::MlKem512, Kem::MlKem768, Kem::MlKem1024];

    pub fn name(self) -> &'static str {
        ["ML-KEM-512", "ML-KEM-768", "ML-KEM-1024"][self as usize - 1]
    }

    /// The rank and the bits kept of each coefficient of the two parts of a ciphertext.
    fn shape(self) -> (usize, usize, usize) {
        [(2, 10, 4), (3, 10, 4), (4, 11, 5)][self as usize - 1]
    }

    pub fn key_len(self) -> usize {
        384 * self.shape().0 + 32
    }

    pub fn ciphertext_len(self) -> usize {
        let (k, du, dv) = self.shape();
        32 * (k * du + dv)
    }

    /// The check on an encapsulation key: its length, and every coefficient below the modulus.
    pub fn key_check(self, ek: &[u8]) -> bool {
        ek.len() == self.key_len() && decode(&ek[..ek.len() - 32], 12).iter().all(|c| *c < Q)
    }

    /// `KeyGen_internal`.
    pub fn keys(self, seed: &[u8; 64]) -> SecretKey {
        each!(self, m, {
            let dk = m::DecapsulationKey::from_seed((*seed).into());
            let ek = dk.encapsulation_key().to_bytes().to_vec();
            let secret = decode(&dk.to_expanded_bytes()[..ek.len() - 32], 12);
            let digest = Sha3_256::digest(&ek).into();
            SecretKey { kem: self, seed: *seed, secret, digest, ek }
        })
    }

    /// `Encaps_internal`: the shared key and the ciphertext. Coefficients of the key are first reduced.
    pub fn encapsulate(self, ek: &[u8], mu: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let (vector, rho) = ek.split_at(ek.len() - 32);
        let mut reduced = vec![];
        for pair in decode(vector, 12).chunks(2) {
            reduced.extend(&((pair[0] % Q) | ((pair[1] % Q) << 12)).to_le_bytes()[..3]);
        }
        reduced.extend(rho);
        each!(self, m, {
            let key = m::EncapsulationKey::new(&reduced[..].try_into().unwrap()).unwrap();
            let (ct, k) = key.encapsulate_deterministic(&(*mu).into());
            (k.into(), ct.to_vec())
        })
    }
}

pub struct SecretKey {
    kem: Kem,
    seed: [u8; 64],
    /// The secret vector in the NTT domain.
    secret: Vec<u32>,
    digest: [u8; 32],
    pub ek: Vec<u8>,
}

impl SecretKey {
    /// Decrypts and derives the shared key, without the re-encryption check. The caller gives a ciphertext of the
    /// KEM's length.
    pub fn trial(&self, ct: &[u8]) -> [u8; 32] {
        let (k, du, dv) = self.kem.shape();
        let (c1, c2) = ct.split_at(32 * k * du);
        let mut sum = [0; 256];
        for (u, s) in c1.chunks(32 * du).zip(self.secret.chunks(256)) {
            let mut u: Vec<u32> = decode(u, du).iter().map(|x| decompress(*x, du)).collect();
            ntt(&mut u);
            multiply_add(&mut sum, s, &u);
        }
        inverse_ntt(&mut sum);
        let mut m = [0u8; 32];
        for (i, v) in decode(c2, dv).iter().enumerate() {
            let w = (decompress(*v, dv) + Q - sum[i]) % Q;
            m[i / 8] |= ((((2 * w + Q / 2) / Q) & 1) as u8) << (i % 8);
        }
        Sha3_512::new().chain_update(m).chain_update(self.digest).finalize()[..32].try_into().unwrap()
    }

    /// `Decaps`, with no result where it gives the implicit-rejection key or the ciphertext has another length.
    pub fn decapsulate(&self, ct: &[u8]) -> Option<[u8; 32]> {
        let k: [u8; 32] = each!(self.kem, m, {
            m::DecapsulationKey::from_seed(self.seed.into()).decapsulate(&ct.try_into().ok()?).into()
        });
        (k == self.trial(ct)).then_some(k)
    }
}

fn decode(bytes: &[u8], bits: usize) -> Vec<u32> {
    let (mut out, mut acc, mut have) = (Vec::with_capacity(8 * bytes.len() / bits), 0u32, 0);
    for b in bytes {
        acc |= (*b as u32) << have;
        have += 8;
        while have >= bits {
            out.push(acc & ((1 << bits) - 1));
            acc >>= bits;
            have -= bits;
        }
    }
    out
}

fn decompress(x: u32, bits: usize) -> u32 {
    (x * Q + (1 << (bits - 1))) >> bits
}

/// Powers of the root 17, at bit-reversed exponents.
const ZETAS: [u32; 128] = {
    let mut z = [0; 128];
    let mut i = 0;
    let mut power = 1;
    while i < 128 {
        z[((i as u8).reverse_bits() >> 1) as usize] = power;
        power = power * 17 % Q;
        i += 1;
    }
    z
};

fn ntt(f: &mut [u32]) {
    let mut i = 1;
    for len in [128, 64, 32, 16, 8, 4, 2] {
        for start in (0..256).step_by(2 * len) {
            for j in start..start + len {
                let t = ZETAS[i] * f[j + len] % Q;
                f[j + len] = (f[j] + Q - t) % Q;
                f[j] = (f[j] + t) % Q;
            }
            i += 1;
        }
    }
}

fn inverse_ntt(f: &mut [u32]) {
    let mut i = 127;
    for len in [2, 4, 8, 16, 32, 64, 128] {
        for start in (0..256).step_by(2 * len) {
            for j in start..start + len {
                let t = f[j];
                f[j] = (t + f[j + len]) % Q;
                f[j + len] = ZETAS[i] * (f[j + len] + Q - t) % Q;
            }
            i -= 1;
        }
    }
    for x in f {
        *x = *x * 3303 % Q;
    }
}

fn multiply_add(sum: &mut [u32], a: &[u32], b: &[u32]) {
    for i in 0..128 {
        let zeta = ZETAS[64 + i / 2];
        let gamma = if i % 2 == 0 { zeta } else { Q - zeta };
        let (a0, a1, b0, b1) = (a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1]);
        sum[2 * i] = (sum[2 * i] + a0 * b0 + a1 * b1 % Q * gamma) % Q;
        sum[2 * i + 1] = (sum[2 * i + 1] + a0 * b1 + a1 * b0) % Q;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trial_agrees_with_decapsulation_and_rejection_is_seen() {
        for kem in Kem::ALL {
            let key = kem.keys(&[7; 64]);
            assert!(kem.key_check(&key.ek));
            for i in 0..50 {
                let (k, mut ct) = kem.encapsulate(&key.ek, &[i; 32]);
                assert_eq!(ct.len(), kem.ciphertext_len());
                assert_eq!(key.trial(&ct), k);
                assert_eq!(key.decapsulate(&ct), Some(k));
                ct[0] ^= 1;
                assert_eq!(key.trial(&ct), k);
                assert_eq!(key.decapsulate(&ct), None);
                assert_eq!(key.decapsulate(&ct[1..]), None);
            }
        }
    }
}
