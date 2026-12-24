//! SLH-DSA-SHA2-128s (FIPS 205) from OpenSSL 3.5, with deterministic signing.

use crate::oracle::Digest;
use crate::wire::bytes;
use std::ffi::{c_char, c_int, c_void, CStr};
use std::ptr::{null, null_mut};

pub const SIGNATURE_BYTES: usize = 7856;
const NAME: &CStr = c"SLH-DSA-SHA2-128s";
type Ptr = *mut c_void;

#[repr(C)]
struct Param {
    key: *const c_char,
    kind: u32,
    data: *const c_void,
    size: usize,
    returned: usize,
}

fn params(key: &CStr, kind: u32, data: &[u8]) -> [Param; 2] {
    let first = Param { key: key.as_ptr(), kind, data: data.as_ptr().cast(), size: data.len(), returned: usize::MAX };
    [first, Param { key: null(), kind: 0, data: null(), size: 0, returned: 0 }]
}

#[link(name = "crypto")]
extern "C" {
    fn EVP_PKEY_CTX_new_from_name(lib: Ptr, name: *const c_char, query: *const c_char) -> Ptr;
    fn EVP_PKEY_CTX_new_from_pkey(lib: Ptr, key: Ptr, query: *const c_char) -> Ptr;
    fn EVP_PKEY_CTX_set_params(ctx: Ptr, params: *const Param) -> c_int;
    fn EVP_PKEY_CTX_free(ctx: Ptr);
    fn EVP_PKEY_keygen_init(ctx: Ptr) -> c_int;
    fn EVP_PKEY_generate(ctx: Ptr, key: *mut Ptr) -> c_int;
    fn EVP_PKEY_get_raw_private_key(key: Ptr, out: *mut u8, len: *mut usize) -> c_int;
    fn EVP_PKEY_new_raw_private_key_ex(
        lib: Ptr,
        name: *const c_char,
        q: *const c_char,
        k: *const u8,
        len: usize,
    ) -> Ptr;
    fn EVP_PKEY_new_raw_public_key_ex(lib: Ptr, name: *const c_char, q: *const c_char, k: *const u8, len: usize)
    -> Ptr;
    fn EVP_PKEY_free(key: Ptr);
    fn EVP_SIGNATURE_fetch(lib: Ptr, name: *const c_char, query: *const c_char) -> Ptr;
    fn EVP_SIGNATURE_free(alg: Ptr);
    fn EVP_PKEY_sign_message_init(ctx: Ptr, alg: Ptr, params: *const Param) -> c_int;
    fn EVP_PKEY_verify_message_init(ctx: Ptr, alg: Ptr, params: *const Param) -> c_int;
    fn EVP_PKEY_sign(ctx: Ptr, sig: *mut u8, len: *mut usize, m: *const u8, m_len: usize) -> c_int;
    fn EVP_PKEY_verify(ctx: Ptr, sig: *const u8, len: usize, m: *const u8, m_len: usize) -> c_int;
}

/// The secret key of FIPS 205, whose second half is the public key.
#[derive(Clone)]
pub struct SigningKey([u64; 8]);

impl SigningKey {
    pub fn from_seed(seed: &[u64; 6]) -> SigningKey {
        let (mut key, mut raw, mut len) = (null_mut(), [0u64; 8], 64);
        unsafe {
            let ctx = EVP_PKEY_CTX_new_from_name(null_mut(), NAME.as_ptr(), null());
            assert!(EVP_PKEY_keygen_init(ctx) == 1);
            assert!(EVP_PKEY_CTX_set_params(ctx, params(c"seed", 5, bytes(seed)).as_ptr()) == 1);
            assert!(EVP_PKEY_generate(ctx, &mut key) == 1);
            assert!(EVP_PKEY_get_raw_private_key(key, raw.as_mut_ptr().cast(), &mut len) == 1 && len == 64);
            EVP_PKEY_free(key);
            EVP_PKEY_CTX_free(ctx);
        }
        SigningKey(raw)
    }

    pub fn public(&self) -> Digest {
        self.0[4..].try_into().unwrap()
    }

    pub fn sign(&self, message: &Digest) -> Vec<u8> {
        let (mut signature, mut len) = (vec![0; SIGNATURE_BYTES], SIGNATURE_BYTES);
        unsafe {
            let key = EVP_PKEY_new_raw_private_key_ex(null_mut(), NAME.as_ptr(), null(), self.0.as_ptr().cast(), 64);
            with_context(key, |ctx, alg| {
                let deterministic = params(c"deterministic", 1, bytes(&[1u32]));
                assert!(EVP_PKEY_sign_message_init(ctx, alg, deterministic.as_ptr()) == 1);
                assert!(EVP_PKEY_sign(ctx, signature.as_mut_ptr(), &mut len, message.as_ptr().cast(), 32) == 1);
            });
        }
        signature
    }
}

pub fn verify(public: &Digest, message: &Digest, signature: &[u8]) -> bool {
    unsafe {
        let key = EVP_PKEY_new_raw_public_key_ex(null_mut(), NAME.as_ptr(), null(), public.as_ptr().cast(), 32);
        with_context(key, |ctx, alg| {
            EVP_PKEY_verify_message_init(ctx, alg, null()) == 1
                && EVP_PKEY_verify(ctx, signature.as_ptr(), signature.len(), message.as_ptr().cast(), 32) == 1
        })
    }
}

/// Runs f with a context for the key, and frees both.
unsafe fn with_context<T>(key: Ptr, f: impl FnOnce(Ptr, Ptr) -> T) -> T {
    assert!(!key.is_null());
    let ctx = EVP_PKEY_CTX_new_from_pkey(null_mut(), key, null());
    let alg = EVP_SIGNATURE_fetch(null_mut(), NAME.as_ptr(), null());
    let result = f(ctx, alg);
    EVP_SIGNATURE_free(alg);
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(key);
    result
}
