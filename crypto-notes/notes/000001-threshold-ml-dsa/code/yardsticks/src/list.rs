//! A certificate with no cryptography of its own: a bitmap and one stock ML-DSA-65 signature from
//! each signer. Signing and verification are those of AWS-LC, with an empty context string.

use crate::{Error, bitmap};
use aws_lc_rs::signature::{KeyPair, ML_DSA_65, ML_DSA_65_SIGNING, PqdsaKeyPair, UnparsedPublicKey};

/// Bytes of an ML-DSA-65 public key.
pub const PUBLIC_KEY_BYTES: usize = 1952;

/// Bytes of an ML-DSA-65 signature.
pub const SIGNATURE_BYTES: usize = 3309;

/// One party's own signing key, which the library keeps expanded.
pub struct Signer(PqdsaKeyPair);

impl Signer {
    /// Expands a seed into a key pair (FIPS 204, Algorithm 6).
    pub fn new(seed: &[u8; 32]) -> Result<Signer, Error> {
        PqdsaKeyPair::from_seed(&ML_DSA_65_SIGNING, seed).map(Signer).map_err(|_| Error::Malformed)
    }

    /// The public key.
    pub fn public(&self) -> Vec<u8> {
        self.0.public_key().as_ref().to_vec()
    }

    /// Signs in the hedged mode. The library draws the 32 random bytes itself.
    pub fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        let mut signature = vec![0u8; SIGNATURE_BYTES];
        self.0.sign(message, &mut signature).map_err(|_| Error::Malformed)?;
        Ok(signature)
    }
}

/// Verifies one signature. A key of another length is refused.
pub fn verify_one(key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error> {
    if key.len() != PUBLIC_KEY_BYTES {
        return Err(Error::Malformed);
    }
    // The key goes in as a SubjectPublicKeyInfo.
    const HEAD: [u8; 22] =
        [0x30, 0x82, 7, 0xb2, 0x30, 11, 6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 3, 18, 3, 0x82, 7, 0xa1, 0];
    let info = [&HEAD[..], key].concat();
    UnparsedPublicKey::new(&ML_DSA_65, info).verify(message, signature).map_err(|_| Error::Invalid)
}

/// The coordinator checks each signature, names the first false one, and joins them. The identifiers
/// ascend, and the keys are distinct.
pub fn certify(keys: &[Vec<u8>], message: &[u8], signatures: &[(u16, Vec<u8>)]) -> Result<Vec<u8>, Error> {
    if signatures.is_empty() {
        return Err(Error::Threshold);
    }
    let mut certificate = bitmap::encode(signatures.iter().map(|(id, _)| *id), keys.len())?;
    for (id, signature) in signatures {
        verify_one(&keys[usize::from(*id) - 1], message, signature).map_err(|_| Error::Cheater(*id))?;
        certificate.extend_from_slice(signature);
    }
    Ok(certificate)
}

/// Checks that at least the threshold of listed parties signed the message. A key listed twice would
/// count twice, so the caller keeps the keys distinct.
pub fn verify(keys: &[Vec<u8>], threshold: usize, message: &[u8], certificate: &[u8]) -> Result<(), Error> {
    let (signers, signatures) = bitmap::decode(certificate, threshold, keys.len())?;
    if signatures.len() != signers.len() * SIGNATURE_BYTES {
        return Err(Error::Malformed);
    }
    for (signer, signature) in signers.iter().zip(signatures.as_chunks::<SIGNATURE_BYTES>().0) {
        verify_one(&keys[*signer], message, signature)?;
    }
    Ok(())
}
