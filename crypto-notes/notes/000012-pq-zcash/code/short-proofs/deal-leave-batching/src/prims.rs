//! The primitives of Section A.3: X is keyed BLAKE3 with extendable output; ML-KEM-768, ML-DSA-65 and AES-256-GCM come
//! from OpenSSL.
use std::ffi::{c_char, c_int, c_void, CStr};
use std::ptr::{null, null_mut};

pub type Key = [u8; 32];
/// X under a key, with the first fields of its label absorbed. Each field is prefixed by its length.
#[derive(Clone)]
pub struct Label(blake3::Hasher);
impl Label {
    pub fn new(key: &Key, purpose: &str) -> Label {
        Label(blake3::Hasher::new_keyed(key)).with(purpose.as_bytes())
    }
    pub fn with(mut self, field: &[u8]) -> Label {
        self.0.update(&(field.len() as u64).to_le_bytes());
        self.0.update(field);
        self
    }
    pub fn expand(&self) -> blake3::OutputReader {
        self.0.finalize_xof()
    }
}
pub fn erase<T: Copy>(a: &mut [T]) {
    unsafe {
        std::ptr::write_bytes(a.as_mut_ptr(), 0, a.len());
        std::arch::asm!("/* {0} */", in(reg) a.as_ptr());
    }
}

type P = *mut c_void;
#[repr(C)]
struct Param {
    key: *const c_char,
    kind: u32,
    data: *const u8,
    size: usize,
    ret: usize,
}
#[link(name = "crypto")]
extern "C" {
    fn RAND_bytes(b: *mut u8, n: c_int) -> c_int;
    fn EVP_PKEY_CTX_new_from_name(l: P, n: *const c_char, q: *const c_char) -> P;
    fn EVP_PKEY_CTX_new_from_pkey(l: P, k: P, q: *const c_char) -> P;
    fn EVP_PKEY_CTX_free(c: P);
    fn EVP_PKEY_keygen_init(c: P) -> c_int;
    fn EVP_PKEY_keygen(c: P, k: *mut P) -> c_int;
    fn EVP_PKEY_free(k: P);
    fn EVP_PKEY_up_ref(k: P) -> c_int;
    fn EVP_PKEY_get_raw_public_key(k: P, o: *mut u8, n: *mut usize) -> c_int;
    fn EVP_PKEY_new_raw_public_key_ex(l: P, n: *const c_char, q: *const c_char, p: *const u8, len: usize) -> P;
    fn EVP_PKEY_encapsulate_init(c: P, p: *const Param) -> c_int;
    fn EVP_PKEY_encapsulate(c: P, ct: *mut u8, n: *mut usize, ss: *mut u8, m: *mut usize) -> c_int;
    fn EVP_PKEY_decapsulate_init(c: P, p: *const Param) -> c_int;
    fn EVP_PKEY_decapsulate(c: P, ss: *mut u8, m: *mut usize, ct: *const u8, n: usize) -> c_int;
    fn EVP_SIGNATURE_fetch(l: P, n: *const c_char, q: *const c_char) -> P;
    fn EVP_SIGNATURE_free(s: P);
    fn EVP_PKEY_sign_message_init(c: P, s: P, p: *const Param) -> c_int;
    fn EVP_PKEY_verify_message_init(c: P, s: P, p: *const Param) -> c_int;
    fn EVP_PKEY_sign(c: P, s: *mut u8, n: *mut usize, m: *const u8, l: usize) -> c_int;
    fn EVP_PKEY_verify(c: P, s: *const u8, n: usize, m: *const u8, l: usize) -> c_int;
    fn EVP_CIPHER_CTX_new() -> P;
    fn EVP_CIPHER_CTX_free(c: P);
    fn EVP_aes_256_gcm() -> P;
    fn EVP_CipherInit_ex(c: P, t: P, e: P, k: *const u8, iv: *const u8, enc: c_int) -> c_int;
    fn EVP_CipherUpdate(c: P, o: *mut u8, n: *mut c_int, i: *const u8, l: c_int) -> c_int;
    fn EVP_CipherFinal_ex(c: P, o: *mut u8, n: *mut c_int) -> c_int;
    fn EVP_CIPHER_CTX_ctrl(c: P, t: c_int, a: c_int, p: *mut u8) -> c_int;
}
const KEM: &CStr = c"ML-KEM-768";
const SIG: &CStr = c"ML-DSA-65";
pub const PK: usize = 1184;
pub const CT: usize = 1088;
pub fn random(b: &mut [u8]) {
    assert_eq!(unsafe { RAND_bytes(b.as_mut_ptr(), b.len() as c_int) }, 1);
}

/// A key pair or a public key. OpenSSL clears it when the last reference goes.
pub struct Pkey(P);
unsafe impl Send for Pkey {}
impl Drop for Pkey {
    fn drop(&mut self) {
        unsafe { EVP_PKEY_free(self.0) }
    }
}
impl Clone for Pkey {
    fn clone(&self) -> Pkey {
        unsafe {
            EVP_PKEY_up_ref(self.0);
        }
        Pkey(self.0)
    }
}
impl Pkey {
    fn generate(n: &CStr) -> Pkey {
        unsafe {
            let c = EVP_PKEY_CTX_new_from_name(null_mut(), n.as_ptr(), null());
            let mut k = null_mut();
            assert!(EVP_PKEY_keygen_init(c) == 1 && EVP_PKEY_keygen(c, &mut k) == 1);
            EVP_PKEY_CTX_free(c);
            Pkey(k)
        }
    }
    fn import(n: &CStr, b: &[u8]) -> Option<Pkey> {
        let k = unsafe { EVP_PKEY_new_raw_public_key_ex(null_mut(), n.as_ptr(), null(), b.as_ptr(), b.len()) };
        (!k.is_null()).then(|| Pkey(k))
    }
    fn with<T>(&self, f: impl FnOnce(P) -> T) -> T {
        unsafe {
            let c = EVP_PKEY_CTX_new_from_pkey(null_mut(), self.0, null());
            let r = f(c);
            EVP_PKEY_CTX_free(c);
            r
        }
    }
    pub fn kem() -> Pkey {
        Pkey::generate(KEM)
    }
    pub fn signer() -> Pkey {
        Pkey::generate(SIG)
    }
    pub fn public(&self) -> Vec<u8> {
        let (mut b, mut n) = (vec![0; 2048], 2048);
        assert_eq!(unsafe { EVP_PKEY_get_raw_public_key(self.0, b.as_mut_ptr(), &mut n) }, 1);
        b.truncate(n);
        b
    }
    pub fn decapsulate(&self, ct: &[u8]) -> Option<Key> {
        self.with(|c| unsafe {
            let (mut k, mut n) = ([0; 32], 32);
            (EVP_PKEY_decapsulate_init(c, null()) == 1
                && EVP_PKEY_decapsulate(c, k.as_mut_ptr(), &mut n, ct.as_ptr(), ct.len()) == 1)
                .then_some(k)
        })
    }
    pub fn sign(&self, m: &[u8]) -> Vec<u8> {
        self.with(|c| unsafe {
            let s = EVP_SIGNATURE_fetch(null_mut(), SIG.as_ptr(), null());
            let (mut o, mut n) = (vec![0; 4096], 4096);
            assert!(
                EVP_PKEY_sign_message_init(c, s, null()) == 1
                    && EVP_PKEY_sign(c, o.as_mut_ptr(), &mut n, m.as_ptr(), m.len()) == 1
            );
            EVP_SIGNATURE_free(s);
            o.truncate(n);
            o
        })
    }
}
pub fn encapsulate(pk: &[u8], coins: &Key) -> Option<(Vec<u8>, Key)> {
    Pkey::import(KEM, pk)?.with(|c| unsafe {
        let p = [
            Param { key: c"ikme".as_ptr(), kind: 5, data: coins.as_ptr(), size: 32, ret: usize::MAX },
            Param { key: null(), kind: 0, data: null(), size: 0, ret: 0 },
        ];
        let (mut ct, mut n, mut k, mut m) = (vec![0; CT], CT, [0; 32], 32);
        (EVP_PKEY_encapsulate_init(c, p.as_ptr()) == 1
            && EVP_PKEY_encapsulate(c, ct.as_mut_ptr(), &mut n, k.as_mut_ptr(), &mut m) == 1)
            .then_some((ct, k))
    })
}
pub fn verify_signature(vk: &[u8], m: &[u8], sig: &[u8]) -> bool {
    Pkey::import(SIG, vk).is_some_and(|k| {
        k.with(|c| unsafe {
            let s = EVP_SIGNATURE_fetch(null_mut(), SIG.as_ptr(), null());
            let ok = EVP_PKEY_verify_message_init(c, s, null()) == 1
                && EVP_PKEY_verify(c, sig.as_ptr(), sig.len(), m.as_ptr(), m.len()) == 1;
            EVP_SIGNATURE_free(s);
            ok
        })
    })
}
/// AES-256-GCM in place. Sealing writes the tag, and opening checks it.
pub fn gcm(key: &Key, nonce: u128, data: &mut [u8], tag: &mut [u8; 16], seal: bool) -> bool {
    unsafe {
        let (c, mut n) = (EVP_CIPHER_CTX_new(), 0);
        let p = data.as_mut_ptr();
        let ok = EVP_CipherInit_ex(
            c,
            EVP_aes_256_gcm(),
            null_mut(),
            key.as_ptr(),
            nonce.to_le_bytes().as_ptr(),
            seal as c_int,
        ) == 1
            && EVP_CipherUpdate(c, p, &mut n, p, data.len() as c_int) == 1
            && (seal || EVP_CIPHER_CTX_ctrl(c, 0x11, 16, tag.as_mut_ptr()) == 1)
            && EVP_CipherFinal_ex(c, p, &mut n) == 1
            && (!seal || EVP_CIPHER_CTX_ctrl(c, 0x10, 16, tag.as_mut_ptr()) == 1);
        EVP_CIPHER_CTX_free(c);
        ok
    }
}
