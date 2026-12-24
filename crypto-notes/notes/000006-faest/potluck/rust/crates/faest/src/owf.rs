//! The one-way function (Section 3.1.1) and its extended witness (Fig. 7.13).

use crate::Params;
use tf_core::aes::{self, Aes128};
use tf_core::{BitMatrix, Gf128, ct};

/// The output `y` for secret `k` and public input `x`.
pub fn evaluate(params: &Params, k: &[u8; 16], x: &[u8; 16]) -> [u8; 16] {
    let (k, x) = (Gf128::from_bytes(*k), Gf128::from_bytes(*x));
    if params.even_mansour {
        return (aes::encrypt_once(x, [k])[0] ^ k).to_bytes();
    }
    aes::encrypt_once(k, [x])[0].to_bytes()
}

/// The key and the plaintext of the encryption.
fn key_and_input(params: &Params, k: &[u8; 16], x: &[u8; 16]) -> (Gf128, Gf128) {
    let (k, x) = (Gf128::from_bytes(*k), Gf128::from_bytes(*x));
    if params.even_mansour { (x, k) } else { (k, x) }
}

/// One row of `ell` bits: `k`; unless Even-Mansour, the first word of round keys 1 to 10; and the
/// state after ShiftRows in rounds 2, 4, 6 and 8.
pub fn extend_witness(params: &Params, k: &[u8; 16], x: &[u8; 16]) -> BitMatrix {
    let (key, input) = key_and_input(params, k, x);
    let cipher = Aes128::new(key);
    let round_keys = cipher.round_keys();

    let mut bytes = Vec::with_capacity(params.ell / 8);
    bytes.extend_from_slice(k);
    if !params.even_mansour {
        for round in 1..11 {
            bytes.extend_from_slice(&round_keys[round].to_bytes()[..4]);
        }
    }
    let mut state = input ^ round_keys[0];
    for round in 1..9 {
        if round % 2 == 0 {
            bytes.extend_from_slice(&aes::last_round(state, Gf128::ZERO).to_bytes());
        }
        state = aes::round(state, round_keys[round]);
    }
    let witness = BitMatrix::from_bytes(1, params.ell, &bytes);
    ct::wipe(&mut bytes);
    witness
}
