//! ML-KEM-1024 (FIPS 203) on arrays of bytes, from the crate kem.
use crate::table::{DK_BYTES, KEM_BYTES};
use kem::Set::MlKem1024;

/// KeyGen_internal on the seed d followed by z: the encapsulation key, and the decapsulation key that holds it
/// after the 1,536 bytes of the secret vector.
pub fn keygen(seed: &[u8; 64]) -> ([u8; KEM_BYTES], [u8; DK_BYTES]) {
    let (mut ek, mut dk) = ([0; KEM_BYTES], [0; DK_BYTES]);
    dk.copy_from_slice(&kem::expanded_key(MlKem1024, seed));
    ek.copy_from_slice(&dk[1536..1536 + KEM_BYTES]);
    (ek, dk)
}

/// The encapsulation key of keygen, with no copy of the other key.
pub fn public_key(seed: &[u8; 64]) -> [u8; KEM_BYTES] {
    let mut ek = [0; KEM_BYTES];
    ek.copy_from_slice(&kem::public_key(MlKem1024, seed));
    ek
}

/// The check on an encapsulation key (section 7.2), and the test for blank keys.
pub fn valid_key(ek: &[u8; KEM_BYTES]) -> bool {
    kem::valid_key(MlKem1024, ek)
}

/// Encaps_internal. It is called only on keys of a Table, which passed valid_key. On another key, as after a fault in
/// a stored table, it gives a ciphertext of zeros and the secret coins as key, so that nobody opens the slot.
pub fn encaps(ek: &[u8; KEM_BYTES], coins: &[u8; 32]) -> ([u8; KEM_BYTES], [u8; 32]) {
    let (mut c, mut key) = ([0; KEM_BYTES], *coins);
    if let Some(x) = kem::encapsulate(MlKem1024, ek, coins) {
        c.copy_from_slice(&x.0);
        key = *x.1;
    }
    (c, key)
}

/// Decaps under a key from keygen. A key that fails the hash check or the modulus check gives zeros.
pub fn decaps(dk: &[u8; DK_BYTES], c: &[u8; KEM_BYTES]) -> [u8; 32] {
    match kem::decapsulate_expanded(MlKem1024, dk, c) {
        Some(key) => *key,
        None => [0; 32],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_key_out_of_range_gives_no_public_key_for_the_slot() {
        let mut ek = public_key(&[7; 64]);
        (ek[0], ek[1]) = (0xff, ek[1] | 0x0f);
        assert!(!valid_key(&ek));
        assert_eq!(encaps(&ek, &[5; 32]), ([0; KEM_BYTES], [5; 32]));
    }
}
