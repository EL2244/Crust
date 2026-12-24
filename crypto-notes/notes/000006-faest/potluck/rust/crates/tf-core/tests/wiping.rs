//! Values that hold secrets leave none behind when they are dropped.

#[path = "support/remains.rs"]
mod remains;

use remains::{assert_wiped, remains};
use tf_core::aes::Aes128;
use tf_core::mlkem::Matrix;
use tf_core::shake::Shake128;
use tf_core::{Gf128, Prg, ct};

const SECRET: [u8; 32] = *b"thirty-two bytes that are secret";

fn nonzero(bytes: Vec<u8>) -> usize {
    bytes.into_iter().filter(|&byte| byte != 0).count()
}

#[test]
fn plain_values_are_seen() {
    assert_eq!(remains(SECRET), SECRET);
    assert!(remains(SECRET.to_vec()).starts_with(&SECRET));
    assert!(std::panic::catch_unwind(|| assert_wiped(SECRET.to_vec(), &[&SECRET])).is_err());
}

#[test]
fn wipe_writes_zeros() {
    let mut secret = SECRET;
    ct::wipe(&mut secret);
    assert_eq!(secret, [0; 32]);
}

#[test]
fn ciphers_and_sponges_are_wiped() {
    assert_eq!(nonzero(remains(Aes128::new(Gf128::from_bytes([7; 16])))), 0);
    let mut sponge = Shake128::new();
    sponge.absorb(&[1; 168]);
    // The alignment leaves 56 bytes of padding.
    assert!(nonzero(remains(sponge.times8())) <= 56);
    assert_eq!(nonzero(remains(sponge)), 0);
}

#[test]
fn a_generator_keeps_only_its_salt_and_counter() {
    let mut prg = Prg::new(SECRET);
    prg.gf128();
    // The salt, the counter and eight bytes of padding.
    assert!(nonzero(remains(prg)) <= 16 + 1 + 8);
}

#[test]
fn a_key_pair_is_wiped() {
    assert_eq!(nonzero(remains(Matrix::expand([1; 32]).key_pair(&[2; 32], SECRET))), 0);
}
