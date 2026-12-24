//! AES, SHA-256 and SHAKE from the RustCrypto crates, as independent references.

use aes::cipher::{BlockEncrypt, KeyInit};
use sha3::digest::ExtendableOutput;

pub(crate) use sha2::{Digest, Sha256};

#[allow(clippy::large_enum_variant)]
pub(crate) enum AesKey {
    Aes128(aes::Aes128Enc),
    Aes256(aes::Aes256Enc),
}

impl AesKey {
    pub(crate) fn new(key: &[u8]) -> Option<Self> {
        match key.len() {
            16 => aes::Aes128Enc::new_from_slice(key).ok().map(Self::Aes128),
            32 => aes::Aes256Enc::new_from_slice(key).ok().map(Self::Aes256),
            _ => None,
        }
    }

    pub(crate) fn encrypt_block_in_place(&self, block: &mut [u8; 16]) {
        match self {
            Self::Aes128(k) => k.encrypt_block(block.into()),
            Self::Aes256(k) => k.encrypt_block(block.into()),
        }
    }

    pub(crate) fn encrypt_block(&self, input: &[u8; 16], output: &mut [u8; 16]) {
        *output = *input;
        self.encrypt_block_in_place(output);
    }
}

pub(crate) fn shake128(data: &[u8], out: &mut [u8]) {
    sha3::Shake128::digest_xof(data, out);
}

pub(crate) fn shake256(data: &[u8], out: &mut [u8]) {
    sha3::Shake256::digest_xof(data, out);
}
