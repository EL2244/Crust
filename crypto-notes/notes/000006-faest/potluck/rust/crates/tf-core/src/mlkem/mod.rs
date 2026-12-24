//! ML-KEM-768 (FIPS 203), with the matrix split off from the rest of an encapsulation key, a [`Vector`].
//!
//! Everything except [`Matrix::expand`] and [`Vector::parse`] is constant-time in all its inputs.

mod poly;

use crate::guard::guarded_deep;
use crate::shake::{Shake128, Shake256, keccak_f};
use crate::{bits, ct};
use poly::Poly;
use std::array::from_fn;

const RANK: usize = 3;
const POLY_BYTES: usize = 384;
const U_BITS: usize = 10;
const V_BITS: usize = 4;
const U_BYTES: usize = 32 * U_BITS;

/// The length of an encoded [`Vector`].
pub const VECTOR_BYTES: usize = RANK * POLY_BYTES;
/// The length of a ciphertext.
pub const CIPHERTEXT_BYTES: usize = RANK * U_BYTES + 32 * V_BITS;

/// An encapsulation. Every string of this length is one.
pub type Ciphertext = [u8; CIPHERTEXT_BYTES];

/// The `t` part of an encapsulation key.
#[derive(Clone, Copy)]
pub struct Vector([Poly; RANK]);

crate::spare!(Vector { 0 });

impl Vector {
    /// The encoding.
    pub fn to_bytes(self) -> [u8; VECTOR_BYTES] {
        let mut out = [0; VECTOR_BYTES];
        self.0.iter().zip(out.chunks_mut(POLY_BYTES)).for_each(|(poly, bytes)| poly.encode(12, bytes));
        out
    }

    /// Reads a public vector, with the modulus check of Section 7.2.
    pub fn parse(encoding: &[u8; VECTOR_BYTES]) -> Option<Self> {
        let poly = |i: usize| Poly::parse(&encoding[i * POLY_BYTES..][..POLY_BYTES]);
        Some(Self([poly(0)?, poly(1)?, poly(2)?]))
    }
}

/// A decapsulation key.
pub struct KeyPair {
    /// The encapsulation key.
    pub public: Vector,
    secret: [Poly; RANK],
    rejection_seed: [u8; 32],
}

crate::spare!(KeyPair { public, secret, rejection_seed });

impl Drop for KeyPair {
    fn drop(&mut self) {
        ct::wipe(&mut self.public.0);
        ct::wipe(&mut self.secret);
        ct::wipe(&mut self.rejection_seed);
    }
}

/// The public matrix and its seed.
pub struct Matrix {
    rho: [u8; 32],
    entries: [[Poly; RANK]; RANK],
}

impl Matrix {
    /// Expands the public seed `rho`.
    pub fn expand(rho: [u8; 32]) -> Self {
        let stream = |i: usize, j: usize| Shake128::new().absorb(&rho).absorb(&[j as u8, i as u8]).finish();
        Self { rho, entries: from_fn(|i| from_fn(|j| Poly::sample_by_rejection(&mut stream(i, j)))) }
    }

    /// Algorithms 13 and 16, from the point where `sigma` has been derived.
    pub fn key_pair(&self, sigma: &[u8; 32], rejection_seed: [u8; 32]) -> KeyPair {
        guarded_deep(|| self.key_pair_inner(sigma, rejection_seed))
    }

    fn key_pair_inner(&self, sigma: &[u8; 32], rejection_seed: [u8; 32]) -> KeyPair {
        let secret = from_fn(|i| noise(sigma, i).ntt());
        let public =
            from_fn(|i| Poly::dot(self.entries[i].each_ref(), &secret) + noise(sigma, RANK + i).ntt());
        KeyPair { public: Vector(public), secret, rejection_seed }
    }

    /// Algorithm 17: the shared secret and ciphertext for a uniform `message`.
    pub fn encapsulate(&self, key: &Vector, message: &[u8; 32]) -> ([u8; 32], Ciphertext) {
        guarded_deep(|| self.encapsulate_inner(key, message))
    }

    fn encapsulate_inner(&self, key: &Vector, message: &[u8; 32]) -> ([u8; 32], Ciphertext) {
        let [key_hash] = sha3(&[&key.to_bytes(), &self.rho]);
        let [shared, coins] = sha3(&[message, &key_hash]);
        let y = from_fn(|i| noise(&coins, i).ntt());
        let mut ciphertext = [0; CIPHERTEXT_BYTES];
        let (u_bytes, v_bytes) = ciphertext.split_at_mut(RANK * U_BYTES);
        for (i, bytes) in u_bytes.chunks_mut(U_BYTES).enumerate() {
            let u = Poly::dot(from_fn(|j| &self.entries[j][i]), &y).inverse_ntt() + noise(&coins, RANK + i);
            u.compress(U_BITS, bytes);
        }
        let pad = Poly::dot(key.0.each_ref(), &y).inverse_ntt() + noise(&coins, 2 * RANK);
        (pad + Poly::decompress(1, message)).compress(V_BITS, v_bytes);
        (shared, ciphertext)
    }

    /// Algorithm 18. It never fails: a malformed ciphertext gives a pseudorandom secret.
    pub fn decapsulate(&self, key: &KeyPair, ciphertext: &Ciphertext) -> [u8; 32] {
        guarded_deep(|| self.decapsulate_inner(key, ciphertext))
    }

    fn decapsulate_inner(&self, key: &KeyPair, ciphertext: &Ciphertext) -> [u8; 32] {
        let u = from_fn(|i| Poly::decompress(U_BITS, &ciphertext[i * U_BYTES..][..U_BYTES]).ntt());
        let v = Poly::decompress(V_BITS, &ciphertext[RANK * U_BYTES..]);
        let mut message = [0; 32];
        (v - Poly::dot(key.secret.each_ref(), &u).inverse_ntt()).compress(1, &mut message);
        let (shared, expected) = self.encapsulate_inner(&key.public, &message);
        let rejection = Shake256::new().absorb(&key.rejection_seed).absorb(ciphertext).finish().bytes();
        select(ct::eq(&expected, ciphertext), [&rejection, &shared])
    }
}

/// `options[choice]`, in constant time.
fn select<const N: usize>(choice: bool, options: [&[u8; N]; 2]) -> [u8; N] {
    let mask = ct::mask(choice) as u8;
    from_fn(|i| options[0][i] ^ ((options[0][i] ^ options[1][i]) & mask))
}

fn noise(seed: &[u8; 32], counter: usize) -> Poly {
    Poly::sample_noise(&Shake256::new().absorb(seed).absorb(&[counter as u8]).finish().bytes())
}

/// SHA3-256 (`PARTS` = 1) or SHA3-512 (`PARTS` = 2) of the concatenated `fields`.
fn sha3<const PARTS: usize>(fields: &[&[u8]]) -> [[u8; 32]; PARTS] {
    let rate = 25 - 8 * PARTS;
    let (mut state, mut position) = ([0; 25], 0);
    for field in fields {
        let (words, rest) = field.as_chunks();
        for word in words {
            state[position] ^= u64::from_le_bytes(*word);
            position += 1;
            if position == rate {
                keccak_f(&mut state);
                position = 0;
            }
        }
        assert!(rest.is_empty(), "only whole words are hashed here");
    }
    state[position] ^= 0x06;
    state[rate - 1] ^= 1 << 63;
    keccak_f(&mut state);
    from_fn(|i| bits::bytes(&state).as_chunks().0[i])
}

#[cfg(test)]
#[path = "../../tests/support/mlkem.rs"]
mod published;

#[cfg(test)]
mod tests {
    use super::*;

    /// The vectors come from OpenSSL, through `tools/mlkem_vectors.py`.
    #[test]
    fn matches_openssl() {
        let unhex = |hex: &str| from_fn(|i| u8::from_str_radix(&hex[2 * i..][..2], 16).unwrap());
        let lines: Vec<_> =
            include_str!("vectors.txt").lines().filter(|line| !line.starts_with('#')).collect();
        assert!(!lines.is_empty());
        for (index, line) in lines.into_iter().enumerate() {
            let fields: Vec<[u8; 32]> = line.split(' ').map(unhex).collect();
            let [rho, sigma, z, message, key_hash, ciphertext_hash, shared, rejected] =
                fields.try_into().unwrap();
            let matrix = Matrix::expand(rho);
            let key = matrix.key_pair(&sigma, z);
            assert_eq!(sha3(&[&key.public.to_bytes(), &rho]), [key_hash]);
            let public = Vector::parse(&key.public.to_bytes()).unwrap();
            let (secret, mut ciphertext) = matrix.encapsulate(&public, &message);
            assert_eq!((secret, sha3(&[&ciphertext])), (shared, [ciphertext_hash]));
            assert_eq!(matrix.decapsulate(&key, &ciphertext), shared);
            ciphertext[CIPHERTEXT_BYTES - 1 - 67 * index % CIPHERTEXT_BYTES] ^= 1 << (index % 8);
            assert_eq!(matrix.decapsulate(&key, &ciphertext), rejected);
        }
    }
}
