//! Helpers that the test files share.
#![allow(dead_code)]
use mldsa::{Poly, Q, Set, Stream, Xof};

pub const SETS: [Set; 3] = [Set::MlDsa44, Set::MlDsa65, Set::MlDsa87];

pub fn hex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// A seeded source of test inputs.
pub struct Coins(Stream);

impl Coins {
    pub fn new(label: &str) -> Self {
        Coins(Xof::labelled(label.as_bytes()).finish())
    }
    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut a = [0; N];
        self.0.squeeze(&mut a);
        a
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        let mut a = vec![0; n];
        self.0.squeeze(&mut a);
        a
    }
    pub fn below(&mut self, n: u64) -> u64 {
        u64::from_le_bytes(self.array()) % n
    }
    pub fn poly(&mut self) -> Poly {
        core::array::from_fn(|_| self.below(Q as u64) as u32)
    }
}

pub fn keys(set: Set, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, seed, &mut pk, &mut sk));
    (pk, sk)
}

pub fn signed(set: Set, sk: &[u8], ctx: &[u8], m: &[u8], rnd: &[u8; 32]) -> Vec<u8> {
    let mut sig = vec![0; set.sig_len()];
    assert!(mldsa::sign(set, sk, ctx, m, rnd, &mut sig));
    sig
}
