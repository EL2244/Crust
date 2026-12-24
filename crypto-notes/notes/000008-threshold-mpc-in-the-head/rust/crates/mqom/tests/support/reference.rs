//! The MQOM team's reference code for one parameter set, as `code/reference/build_mqom.sh` builds it.

use super::differential::function;
use std::ffi::c_int;

type Bytes = *const u8;

/// Their functions. A secret key is the public key followed by the solution.
pub struct Reference {
    set_coins: unsafe extern "C" fn(Bytes, usize),
    coins_left: unsafe extern "C" fn() -> usize,
    keygen: unsafe extern "C" fn(*mut u8, *mut u8) -> c_int,
    sign: unsafe extern "C" fn(*mut u8, *mut u64, Bytes, u64, Bytes) -> c_int,
    verify: unsafe extern "C" fn(Bytes, u64, Bytes, u64, Bytes) -> c_int,
}

// SAFETY, for every call: keys have the lengths of level 1, the buffer for a signature is longer
// than any signature of that level, and every other buffer is passed with its length.
#[allow(clippy::undocumented_unsafe_blocks)]
impl Reference {
    pub fn load(path: &str) -> Self {
        unsafe {
            Self {
                set_coins: function(path, "set_coins"),
                coins_left: function(path, "coins_left"),
                keygen: function(path, "crypto_sign_keypair"),
                sign: function(path, "crypto_sign_signature"),
                verify: function(path, "crypto_sign_verify"),
            }
        }
    }

    fn with_coins(&self, coins: &[u8], call: impl FnOnce() -> c_int) {
        unsafe { (self.set_coins)(coins.as_ptr(), coins.len()) };
        assert_eq!((call(), unsafe { (self.coins_left)() }), (0, 0));
    }

    /// The secret key and the public key for this solution and seed.
    pub fn keygen(&self, x: &[u8; 32], seed: &[u8; 32]) -> ([u8; 96], [u8; 64]) {
        let (mut secret, mut public) = ([0; 96], [0; 64]);
        let coins = [*x, *seed].concat();
        self.with_coins(&coins, || unsafe { (self.keygen)(public.as_mut_ptr(), secret.as_mut_ptr()) });
        (secret, public)
    }

    pub fn sign(&self, secret: &[u8; 96], master: &[u8; 16], salt: &[u8; 16], message: &[u8]) -> Vec<u8> {
        let (mut signature, mut length) = (vec![0; 1 << 13], 0);
        let (out, bytes) = (signature.as_mut_ptr(), message.len() as u64);
        self.with_coins(&[*master, *salt].concat(), || unsafe {
            (self.sign)(out, &mut length, message.as_ptr(), bytes, secret.as_ptr())
        });
        signature.truncate(length as usize);
        signature
    }

    pub fn verify(&self, public: &[u8; 64], message: &[u8], signature: &[u8]) -> bool {
        let [length, bytes] = [signature, message].map(|part| part.len() as u64);
        unsafe { (self.verify)(signature.as_ptr(), length, message.as_ptr(), bytes, public.as_ptr()) == 0 }
    }
}
