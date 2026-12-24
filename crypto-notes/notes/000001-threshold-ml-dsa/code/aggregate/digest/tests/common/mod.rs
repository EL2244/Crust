//! Keys, signatures and planted matrices for the tests.
#![allow(dead_code)]
use aggregate_digest::*;
use harness::seed::fixed;
use harness::stock::{Set, Signer};

/// One signer's public key, message and signature.
pub struct Signed {
    pub pk: Vec<u8>,
    pub message: Vec<u8>,
    pub sig: Vec<u8>,
}

impl Signed {
    pub fn new(j: usize) -> Signed {
        let signer = Signer::from_seed(Set::MlDsa65, &fixed("digest/key", j as u64));
        let message = format!("message {j}").into_bytes();
        Signed { pk: signer.public_key(), sig: signer.sign(b"", &message), message }
    }

    /// M' for the empty context.
    pub fn formatted(&self) -> Vec<u8> {
        [&[0, 0], &self.message[..]].concat()
    }

    pub fn digits(&self) -> Digits {
        pack(&self.sig).unwrap()
    }

    pub fn stream(&self) -> Stream {
        stream(&address(&self.pk))
    }

    /// The matrix that the programmed stream gives.
    pub fn planted(&self, k: &Trapdoor, j: usize, marked: bool) -> KeyMatrix {
        let mut x = self.stream();
        let mut m = matrix_of(&x).unwrap();
        k.encrypt(&mut m, &fixed("digest/error", j as u64), marked);
        plant(&mut x, &m);
        matrix_of(&x).unwrap()
    }
}

pub fn trapdoor(i: u64) -> Trapdoor {
    Trapdoor::from_coins(&fixed("digest/trapdoor", i))
}

/// The digest of these signers in the world that marks one of them, and the sum of their matrices.
pub fn planted_digest(k: &Trapdoor, all: &[Signed], marked: usize) -> (Digest, KeyMatrix) {
    let (mut sum, mut matrices) = (Sum::zero(), KeyMatrix::zero());
    for (j, s) in all.iter().enumerate() {
        let m = s.planted(k, j, j == marked);
        assert!(k.fits(&m, j == marked) && !k.fits(&m, j != marked));
        sum.add(&m, &s.digits());
        matrices.add(&m);
    }
    let digest = sum.round();
    assert!(sum.opens(&digest));
    (digest, matrices)
}
