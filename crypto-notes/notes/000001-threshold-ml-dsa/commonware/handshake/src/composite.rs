//! The composite id-MLKEM1024-ECDH-P521-SHA3-256 (draft-ietf-lamps-pq-composite-kem): ML-KEM-1024 and ECDH on P-521 as
//! one KEM, on explicit randomness.

use crate::{ext, hash};
use alloc::vec::Vec;
use zeroize::Zeroize as _;

pub(crate) const MLKEM_EK: usize = 1568;
pub(crate) const MLKEM_CT: usize = 1568;
/// Bytes of an encapsulation key.
pub const EK: usize = MLKEM_EK + 133;
/// Bytes of a ciphertext.
pub const CT: usize = MLKEM_CT + 133;

/// "MLKEM1024-P521".
const LABEL: [u8; 14] = [0x4d, 0x4c, 0x4b, 0x45, 0x4d, 0x31, 0x30, 0x32, 0x34, 0x2d, 0x50, 0x35, 0x32, 0x31];

/// A decapsulation key after the expansion of its seed, wiped on drop.
pub struct Secret {
    mlkem: [u8; 64],
    scalar: [u8; 98],
    point: [u8; 133],
}

impl Drop for Secret {
    fn drop(&mut self) {
        self.mlkem.zeroize();
        self.scalar.zeroize();
    }
}

/// The N bytes of input from position at, which the caller has checked to be there.
pub(crate) fn part<const N: usize>(input: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    for i in 0..N {
        out[i] = input[at + i];
    }
    out
}

fn combine(shared_m: &[u8; 32], shared_t: &[u8; 66], ct_t: &[u8; 133], pk_t: &[u8; 133]) -> [u8; 32] {
    let mut input = Vec::with_capacity(32 + 66 + 2 * 133 + LABEL.len());
    input.extend_from_slice(shared_m);
    input.extend_from_slice(shared_t);
    input.extend_from_slice(ct_t);
    input.extend_from_slice(pk_t);
    input.extend_from_slice(&LABEL);
    let shared = hash::composite_combine(&input);
    input.zeroize();
    shared
}

/// The key pair of a seed.
pub fn generate(seed: &[u8; 32]) -> (Secret, [u8; EK]) {
    let mut expanded = hash::composite_expand(seed);
    let mlkem: [u8; 64] = part(&expanded, 0);
    let scalar: [u8; 98] = part(&expanded, 64);
    let pk_m = ext::mlkem_public(&mlkem);
    let point = ext::p521_base(&scalar);
    expanded.zeroize();
    let mut public = [0; EK];
    public[..MLKEM_EK].copy_from_slice(&pk_m);
    public[MLKEM_EK..].copy_from_slice(&point);
    let secret = Secret { mlkem, scalar, point };
    (secret, public)
}

/// The ciphertext and the shared secret on given coins, or None if the key is malformed or the call on the curve
/// fails. Coins serve one call.
pub fn encapsulate(public: &[u8; EK], coins: &[u8; 130]) -> Option<([u8; CT], [u8; 32])> {
    let pk_m: [u8; MLKEM_EK] = part(public, 0);
    let pk_t: [u8; 133] = part(public, MLKEM_EK);
    if !ext::p521_valid(&pk_t) {
        return None;
    }
    let mut m: [u8; 32] = part(coins, 0);
    let encapsulated = ext::mlkem_encaps(&pk_m, &m);
    m.zeroize();
    let (ct_m, mut shared_m) = encapsulated?;
    let mut scalar: [u8; 98] = part(coins, 32);
    let ct_t = ext::p521_base(&scalar);
    let mut shared_t = match ext::p521(&scalar, &pk_t) {
        Some(shared_t) => shared_t,
        None => {
            scalar.zeroize();
            shared_m.zeroize();
            return None;
        }
    };
    let shared = combine(&shared_m, &shared_t, &ct_t, &pk_t);
    scalar.zeroize();
    shared_m.zeroize();
    shared_t.zeroize();
    let mut ciphertext = [0; CT];
    ciphertext[..MLKEM_CT].copy_from_slice(&ct_m);
    ciphertext[MLKEM_CT..].copy_from_slice(&ct_t);
    Some((ciphertext, shared))
}

/// The shared secret, or None if the point of the ciphertext is malformed or the call on the curve fails. The test
/// reads no secret. A key serves one call, since it holds the seed that the curve takes for it.
pub fn decapsulate(secret: &Secret, ciphertext: &[u8; CT]) -> Option<[u8; 32]> {
    let ct_m: [u8; MLKEM_CT] = part(ciphertext, 0);
    let ct_t: [u8; 133] = part(ciphertext, MLKEM_CT);
    if !ext::p521_valid(&ct_t) {
        return None;
    }
    let mut shared_t = ext::p521(&secret.scalar, &ct_t)?;
    let mut shared_m = ext::mlkem_decaps(&secret.mlkem, &ct_m);
    let shared = combine(&shared_m, &shared_t, &ct_t, &secret.point);
    shared_m.zeroize();
    shared_t.zeroize();
    Some(shared)
}
