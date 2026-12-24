//! Signers for the tests, the demo and the benchmark.
#![allow(dead_code)]
use harness::stock::{Set, Signer};

/// Keys, messages of 32 bytes and signatures with an empty context.
pub struct List {
    pub keys: Vec<Vec<u8>>,
    pub messages: Vec<Vec<u8>>,
    pub signatures: Vec<Vec<u8>>,
}

impl List {
    /// A list of this length, on one message or on a message for each signer.
    pub fn new(count: usize, each: bool) -> List {
        let number = |tag: u8, i: usize| [&[tag; 24][..], &(i as u64).to_le_bytes()].concat();
        let signers: Vec<_> =
            (0..count).map(|i| Signer::from_seed(Set::MlDsa65, &number(1, i).try_into().unwrap())).collect();
        let messages: Vec<_> = (0..count).map(|i| number(7, if each { i } else { 0 })).collect();
        let signatures = signers.iter().zip(&messages).map(|(signer, m)| signer.sign(b"", m)).collect();
        List { keys: signers.iter().map(Signer::public_key).collect(), messages, signatures }
    }

    pub fn key_bytes(&self) -> Vec<&[u8]> {
        self.keys.iter().map(|key| &key[..]).collect()
    }

    pub fn signed(&self) -> Vec<aggregate_list::Signed<'_>> {
        let pairs = self.messages.iter().zip(&self.signatures);
        pairs.map(|(m, signature)| aggregate_list::Signed::new(b"", m, signature).unwrap()).collect()
    }
}
