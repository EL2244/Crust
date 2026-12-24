//! Signatures whose hashes are all consistent, from a signer that breaks one rule. A changed byte
//! is caught by the last hash whatever else the verifier does; these test the other checks.

#[path = "support/signer.rs"]
mod signer;

use faest::vole::Commitment;
use faest::{EM_128F, FAEST_128F, PublicKey, Scheme, Variant};
use signer::Signer;
use std::sync::Arc;
use tf_core::BitMatrix;

const MESSAGE: &[u8] = b"message";

impl Signer {
    fn is_accepted(&self) -> bool {
        self.key.verify(MESSAGE, &self.sign(MESSAGE))
    }
}

/// One honest signer for each variant and each one-way function.
fn signers() -> impl Iterator<Item = Signer> {
    let of_set =
        |params| Variant::ALL.map(|variant| Signer::honest(Scheme { params, variant }, [0x42; 16], [7; 16]));
    [EM_128F, FAEST_128F].into_iter().flat_map(of_set).inspect(|signer| assert!(signer.is_accepted()))
}

#[test]
fn every_bit_of_the_witness_and_of_the_public_key_is_constrained() {
    for honest in signers() {
        // The variants have the same constraints, so each takes half of the bits.
        let bits = |count: usize| (honest.key.scheme.variant as usize..count).step_by(2);
        for bit in bits(honest.witness.lanes()) {
            let mut signer = honest.clone();
            signer.witness.words_mut()[bit / 64] ^= 1 << (bit % 64);
            assert!(!signer.is_accepted(), "{:?}, witness bit {bit}", signer.key.scheme);
        }
        for bit in bits(256) {
            let mut key = honest.key.to_bytes();
            key[bit / 8] ^= 1 << (bit % 8);
            let key = PublicKey::from_bytes(honest.key.scheme, &key);
            assert!(!Signer { key, ..honest.clone() }.is_accepted(), "{:?}, key bit {bit}", key.scheme);
        }
    }
}

#[test]
fn the_two_lowest_key_bits_cannot_both_be_set() {
    for scheme in signers().map(|signer| signer.key.scheme) {
        for bits in 0..4 {
            assert_eq!(Signer::honest(scheme, [bits; 16], [7; 16]).is_accepted(), bits != 3);
        }
    }
}

#[test]
fn every_grinding_bit_must_be_zero() {
    for honest in signers() {
        for (bit, tidy) in (0..honest.key.scheme.params.w_grind()).flat_map(|bit| [(bit, false), (bit, true)])
        {
            assert!(!Signer { grinding_bits: 1 << bit, tidy, ..honest.clone() }.is_accepted());
        }
    }
}

#[test]
fn a_long_opening_is_rejected() {
    for honest in signers() {
        assert!(
            [false, true].iter().all(|&tidy| !Signer { fits: false, tidy, ..honest.clone() }.is_accepted())
        );
    }
}

/// A single wrong correction passes whenever the challenge bits that it multiplies are zero, so
/// these change one witness bit in every vector, and one mask in every gate.
#[test]
fn wrong_corrections_are_rejected() {
    let tampers: [fn(&mut Commitment); 2] = [
        |Commitment { c, .. }| *c ^= &BitMatrix::from_fn(c.rows(), c.lanes(), |_, bit| bit == 200),
        |Commitment { c_mult, .. }| {
            *c_mult ^= &BitMatrix::from_fn(c_mult.rows(), c_mult.lanes(), |mask, _| mask == 9)
        },
    ];
    for honest in signers() {
        for tamper in tampers {
            assert!(!Signer { tamper: Arc::new(tamper), ..honest.clone() }.is_accepted());
        }
    }
}
