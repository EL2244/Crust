//! Calls of the generic and inlined functions of the interface, whose code the library itself does
//! not hold, for `verus_same.py`.
use fastfrodo::error::OpaqueError;
use fastfrodo::{Ciphertext, DecapsulationKey, EncapsulationKey, ephemeral};
#[allow(unused_imports)]
use vstd::prelude::*;

type Kdf = fn(&[u8]) -> u64;

pub fn encapsulate(key: &EncapsulationKey, kdf: Kdf) -> Result<(Ciphertext, u64), OpaqueError> {
    key.encapsulate_with(kdf)
}

pub fn decapsulate(key: &DecapsulationKey, ciphertext: &[u8], kdf: Kdf) -> Result<u64, OpaqueError> {
    key.decapsulate_with(ciphertext, kdf)
}

pub fn encapsulate_once(key: ephemeral::EncapsulationKey, kdf: Kdf) -> Result<(Ciphertext, u64), OpaqueError> {
    key.encapsulate_with(kdf)
}

pub fn decapsulate_once(key: ephemeral::DecapsulationKey, ciphertext: &[u8], kdf: Kdf) -> Result<u64, OpaqueError> {
    key.decapsulate_with(ciphertext, kdf)
}
