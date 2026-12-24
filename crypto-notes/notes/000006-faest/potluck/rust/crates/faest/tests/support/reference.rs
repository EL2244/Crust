//! The FAEST team's reference library, `libfaest.so`, for one parameter set.

use super::differential::function;
use faest::Params;
use std::ffi::c_int;

type Bytes = *const u8;

/// Their functions. A secret key is `x || k`, and a public key is `x || y`.
pub struct Reference {
    keygen: unsafe extern "C" fn(*mut u8, *mut u8) -> c_int,
    validate: unsafe extern "C" fn(Bytes, Bytes) -> c_int,
    sign: unsafe extern "C" fn(Bytes, Bytes, usize, Bytes, usize, *mut u8, *mut usize) -> c_int,
    verify: unsafe extern "C" fn(Bytes, Bytes, usize, Bytes, usize) -> c_int,
}

// SAFETY, for every call: keys have 32 bytes, and every other buffer is passed with its length.
#[allow(clippy::undocumented_unsafe_blocks)]
impl Reference {
    pub fn load(path: &str, params: &Params) -> Self {
        let name = |part| format!("faest_{}_{part}", params.name().to_lowercase().replace('-', "_"));
        unsafe {
            Self {
                keygen: function(path, &name("keygen")),
                validate: function(path, &name("validate_keypair")),
                sign: function(path, &name("sign_with_randomness")),
                verify: function(path, &name("verify")),
            }
        }
    }

    /// A secret key and its public key.
    pub fn keygen(&self) -> ([u8; 32], [u8; 32]) {
        let (mut secret, mut public) = ([0; 32], [0; 32]);
        assert_eq!(unsafe { (self.keygen)(public.as_mut_ptr(), secret.as_mut_ptr()) }, 0);
        (secret, public)
    }

    pub fn is_pair(&self, secret: &[u8; 32], public: &[u8; 32]) -> bool {
        unsafe { (self.validate)(public.as_ptr(), secret.as_ptr()) == 0 }
    }

    pub fn sign(&self, secret: &[u8; 32], message: &[u8], rho: &[u8]) -> Vec<u8> {
        let mut signature = vec![0; 1 << 13];
        let mut length = signature.len();
        let (message, bytes, out) = (message.as_ptr(), message.len(), signature.as_mut_ptr());
        let status = unsafe {
            (self.sign)(secret.as_ptr(), message, bytes, rho.as_ptr(), rho.len(), out, &mut length)
        };
        assert_eq!(status, 0);
        signature.truncate(length);
        signature
    }

    pub fn verify(&self, public: &[u8; 32], message: &[u8], signature: &[u8]) -> bool {
        let (message, bytes) = (message.as_ptr(), message.len());
        unsafe { (self.verify)(public.as_ptr(), message, bytes, signature.as_ptr(), signature.len()) == 0 }
    }
}
