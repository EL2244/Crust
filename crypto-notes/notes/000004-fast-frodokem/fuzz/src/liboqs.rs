//! liboqs, behind the refusals that claims C6 to C8 of SOUNDNESS.md state. liboqs takes no lengths and
//! checks no key. In release 0.15 the ephemeral sets go by the names of the standard ones.

use crate::{Kem, Set};
use std::cell::RefCell;
use std::ffi::{CStr, CString, c_char, c_int};

/// The first fields of OQS_KEM.
#[repr(C)]
struct Scheme {
    name: *const c_char,
    version: *const c_char,
    level: u8,
    ind_cca: bool,
    public: usize,
    private: usize,
    ciphertext: usize,
    secret: usize,
}

unsafe extern "C" {
    safe fn OQS_version() -> *const c_char;
    safe fn OQS_randombytes_custom_algorithm(source: unsafe extern "C" fn(*mut u8, usize));
    fn OQS_KEM_new(name: *const c_char) -> *mut Scheme;
    fn OQS_KEM_free(kem: *mut Scheme);
    fn OQS_KEM_keypair(kem: *const Scheme, public: *mut u8, private: *mut u8) -> c_int;
    fn OQS_KEM_encaps(kem: *const Scheme, ciphertext: *mut u8, secret: *mut u8, public: *const u8) -> c_int;
    fn OQS_KEM_decaps(kem: *const Scheme, secret: *mut u8, ciphertext: *const u8, private: *const u8) -> c_int;
}

thread_local! {
    static DRAW: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

unsafe extern "C" fn source(out: *mut u8, len: usize) {
    // SAFETY: liboqs gives a buffer of this length.
    let out = unsafe { std::slice::from_raw_parts_mut(out, len) };
    DRAW.with_borrow_mut(|draw| out.iter_mut().zip(draw.drain(..len)).for_each(|(to, from)| *to = from));
}

/// Calls `call` with the scheme that has the name and the sizes of `set`, and with `draw` as random bytes.
fn with<T>(set: Set, draw: &[u8], call: impl FnOnce(*const Scheme) -> T) -> Option<T> {
    let s = set.sizes();
    OQS_randombytes_custom_algorithm(source);
    DRAW.set(draw.to_vec());
    for name in [set.name(), set.name().trim_start_matches('e')] {
        // SAFETY: the name is zero-terminated; the result is null or a scheme freed once.
        unsafe {
            let kem = OQS_KEM_new(CString::new(name).unwrap().as_ptr());
            let sizes = kem.as_ref().map(|k| (k.public, k.private, k.ciphertext, k.secret));
            if sizes == Some((s.public, s.private, s.ciphertext, s.secret)) {
                let result = call(kem);
                OQS_KEM_free(kem);
                return Some(result);
            }
            OQS_KEM_free(kem);
        }
    }
    None
}

pub fn version() -> &'static str {
    // SAFETY: a static string.
    unsafe { CStr::from_ptr(OQS_version()) }.to_str().unwrap()
}

pub fn has(set: Set) -> bool {
    with(set, &[], |_| ()).is_some()
}

fn accepted(draw: &[u8]) -> bool {
    draw.chunks(16).all(|part| part != [0; 16])
}

fn keypair(set: Set, seed: &[u8]) -> Vec<u8> {
    let (mut public, mut private) = (vec![0; set.sizes().public], vec![0; set.sizes().private]);
    // SAFETY, of this call and the two below: the buffers have the sizes of the scheme.
    let call = |kem| unsafe { OQS_KEM_keypair(kem, public.as_mut_ptr(), private.as_mut_ptr()) };
    assert_eq!(with(set, seed, call), Some(0));
    private
}

pub struct Liboqs;

impl Kem for Liboqs {
    fn generate(&self, set: Set, draw: &[u8]) -> Option<Vec<u8>> {
        accepted(draw).then(|| keypair(set, draw))
    }

    fn from_seed(&self, set: Set, bytes: &[u8]) -> Option<Vec<u8>> {
        let s = set.sizes();
        let private = (bytes.len() == s.seed + s.secret).then(|| keypair(set, bytes))?;
        private.ends_with(&bytes[s.seed..]).then_some(private)
    }

    fn encapsulate(&self, set: Set, public: &[u8], draw: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
        let s = set.sizes();
        let (mut ciphertext, mut secret) = (vec![0; s.ciphertext], vec![0; s.secret]);
        (public.len() == s.public && accepted(draw)).then_some(())?;
        let call = |kem| unsafe { OQS_KEM_encaps(kem, ciphertext.as_mut_ptr(), secret.as_mut_ptr(), public.as_ptr()) };
        assert_eq!(with(set, draw, call), Some(0));
        Some((ciphertext, secret))
    }

    fn decapsulate(&self, set: Set, private: &[u8], ciphertext: &[u8]) -> Option<Vec<u8>> {
        let s = set.sizes();
        (private.len() == s.private && ciphertext.len() == s.ciphertext).then_some(())?;
        let (public, rest) = private[s.secret..].split_at(s.public);
        let (matrix, pkh) = rest.split_at(16 * s.n);
        let small = |&word| (-s.bound..=s.bound).contains(&i16::from_le_bytes(word));
        (matrix.as_chunks().0.iter().all(small) && pkh == set.pkh(public)).then_some(())?;
        let mut secret = vec![0; s.secret];
        let call = |kem| unsafe { OQS_KEM_decaps(kem, secret.as_mut_ptr(), ciphertext.as_ptr(), private.as_ptr()) };
        assert_eq!(with(set, &[], call), Some(0));
        Some(secret)
    }
}
