//! ML-KEM, ML-DSA and SHA-3: the functions of `include/fastpq.h`, which documents them.
//!
//! The caller supplies random bytes. Results are written in place, so that no move leaves a copy of a secret behind.
//! Prepared keys are large and belong in a `Box` or a static. Prepared keys and hash states are cleared on drop, but
//! moving them may leave a copy. ML-KEM uses up to 40 KiB of stack, and signing with an encoded key up to 150 KiB.
//!
//! ```
//! use fastpq::{mlkem768 as kem, Cpu};
//! let cpu = Cpu::detect();
//! let (seed, m) = ([1; 64], [2; 32]); // from the system's random generator
//! let (mut ek, mut dk, mut ct) = ([0; kem::EK], [0; kem::DK], [0; kem::CT]);
//! let (mut sent, mut received) = ([0; 32], [0; 32]);
//! kem::keygen(cpu, &mut ek, &mut dk, &seed);
//! kem::encaps(cpu, &mut ct, &mut sent, &ek, &m)?;
//! kem::decaps(cpu, &mut received, &ct, &dk)?;
//! assert_eq!(sent, received);
//! # Ok::<(), fastpq::Refused>(())
//! ```
#![no_std]
use core::ffi::{c_int, c_uint};

/// An input was rejected: a key that fails its check or was not prepared, a context over 255 bytes, or an invalid
/// signature. Also returned if an ML-DSA loop reaches its iteration limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;
type Result = core::result::Result<(), Refused>;

fn verdict(r: c_int) -> Result {
    if r == 1 {
        Ok(())
    } else {
        Err(Refused)
    }
}

/// The target to run, as in fastpq.h.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct Cpu(c_uint);

impl Cpu {
    /// The portable target, with PSTATE.DIT if `self` has the flag.
    pub const fn portable(self) -> Cpu {
        Cpu(self.0 & !255)
    }
    /// Queries the processor. This is slow, so cache the result.
    pub fn detect() -> Cpu {
        unsafe { fastpq_cpu() }
    }
    /// # Safety
    /// The processor must support the target and flags that `value` names (see fastpq.h).
    pub const unsafe fn named(value: u32) -> Cpu {
        Cpu(value)
    }
}

mod size {
    include!(concat!(env!("OUT_DIR"), "/sizes.rs"));
}

/// Aligned storage for a C structure, cleared on drop.
#[repr(C, align(64))]
struct Room<const N: usize> {
    bytes: [u8; N],
    ready: bool,
}

impl<const N: usize> Room<N> {
    const EMPTY: Self = Room { bytes: [0; N], ready: false };
    fn fill(&mut self, f: impl FnOnce(*mut u8) -> c_int) -> Result {
        let r = verdict(f(self.bytes.as_mut_ptr()));
        self.ready = r.is_ok();
        r
    }
    fn with(&self, f: impl FnOnce(*const u8) -> c_int) -> Result {
        verdict(if self.ready { f(self.bytes.as_ptr()) } else { 0 })
    }
}

impl<const N: usize> Drop for Room<N> {
    fn drop(&mut self) {
        unsafe { fastpq_edge_wipe_portable(self.bytes.as_mut_ptr(), N) }
    }
}

macro_rules! prepared {
    ($name:ident, $bytes:expr, $doc:literal) => {
        #[doc = $doc]
        pub struct $name(Room<{ $bytes }>);
        impl $name {
            /// An empty key. All operations on it fail until it is prepared.
            pub const fn new() -> Self {
                $name(Room::EMPTY)
            }
        }
        impl Default for $name {
            fn default() -> Self {
                Self::new()
            }
        }
    };
}

/// Declares fastpq_PREFIX_name for each name.
macro_rules! link {
    ($prefix:literal, $(fn $name:ident($($a:ident: $t:ty),*) $(-> $r:ty)?;)*) => {
        mod c {
            use super::*;
            extern "C" { $(#[link_name = concat!("fastpq_", $prefix, "_", stringify!($name))] pub fn $name($($a: $t),*) $(-> $r)?;)* }
        }
    };
}

extern "C" {
    fn fastpq_cpu() -> Cpu;
    fn fastpq_edge_wipe_portable(p: *mut u8, bytes: usize);
    fn fastpq_sha3_224_init(cpu: Cpu, h: *mut u8);
    fn fastpq_sha3_256_init(cpu: Cpu, h: *mut u8);
    fn fastpq_sha3_384_init(cpu: Cpu, h: *mut u8);
    fn fastpq_sha3_512_init(cpu: Cpu, h: *mut u8);
    fn fastpq_shake128_init(cpu: Cpu, h: *mut u8);
    fn fastpq_shake256_init(cpu: Cpu, h: *mut u8);
    fn fastpq_sha3_absorb(h: *mut u8, m: *const u8, n: usize);
    fn fastpq_sha3_squeeze(h: *mut u8, m: *mut u8, n: usize);
    fn fastpq_mldsa_mu(cpu: Cpu, mu: &mut [u8; 64], tr: &[u8; 64], domain: c_int, c: *const u8, cn: usize, m: *const u8, n: usize) -> c_int;
}

pub mod sha3 {
    use super::*;

    /// A hash state that absorbs input.
    pub struct Absorbing<const OUT: usize>(Room<{ size::SHA3 }>);
    /// A SHAKE state that produces output.
    pub struct Squeezing(Absorbing<0>);

    impl<const OUT: usize> Absorbing<OUT> {
        fn start(cpu: Cpu, init: unsafe extern "C" fn(Cpu, *mut u8)) -> Self {
            let mut h = Absorbing(Room::EMPTY);
            unsafe { init(cpu, h.0.bytes.as_mut_ptr()) };
            h
        }
        pub fn absorb(&mut self, m: &[u8]) -> &mut Self {
            unsafe { fastpq_sha3_absorb(self.0.bytes.as_mut_ptr(), m.as_ptr(), m.len()) };
            self
        }
    }
    macro_rules! digest {
        ($($name:ident, $init:ident, $n:literal;)*) => {$(
            pub fn $name(cpu: Cpu) -> Absorbing<$n> {
                Absorbing::start(cpu, $init)
            }
            impl Absorbing<$n> {
                pub fn finish(mut self, out: &mut [u8; $n]) {
                    unsafe { fastpq_sha3_squeeze(self.0.bytes.as_mut_ptr(), out.as_mut_ptr(), $n) }
                }
            }
        )*};
    }
    digest! {
        sha3_224, fastpq_sha3_224_init, 28;
        sha3_256, fastpq_sha3_256_init, 32;
        sha3_384, fastpq_sha3_384_init, 48;
        sha3_512, fastpq_sha3_512_init, 64;
    }
    pub fn shake128(cpu: Cpu) -> Absorbing<0> {
        Absorbing::start(cpu, fastpq_shake128_init)
    }
    pub fn shake256(cpu: Cpu) -> Absorbing<0> {
        Absorbing::start(cpu, fastpq_shake256_init)
    }
    impl Absorbing<0> {
        pub fn finish(self) -> Squeezing {
            Squeezing(self)
        }
    }
    impl Squeezing {
        pub fn squeeze(&mut self, out: &mut [u8]) {
            unsafe { fastpq_sha3_squeeze(self.0 .0.bytes.as_mut_ptr(), out.as_mut_ptr(), out.len()) }
        }
    }
}

macro_rules! mlkem {
    ($module:ident, $prefix:literal, $pe:ident, $pd:ident, $ek:literal, $dk:literal, $ct:literal) => {
        pub mod $module {
            use super::*;
            pub const EK: usize = $ek;
            pub const DK: usize = $dk;
            pub const CT: usize = $ct;
            link! { $prefix,
                fn keygen(cpu: Cpu, ek: &mut [u8; EK], dk: &mut [u8; DK], seed: &[u8; 64]);
                fn encaps(cpu: Cpu, ct: &mut [u8; CT], key: &mut [u8; 32], ek: &[u8; EK], m: &[u8; 32]) -> c_int;
                fn decaps(cpu: Cpu, key: &mut [u8; 32], ct: &[u8; CT], dk: &[u8; DK]) -> c_int;
                fn prepare_ek(cpu: Cpu, p: *mut u8, ek: &[u8; EK]) -> c_int;
                fn prepare_dk(cpu: Cpu, p: *mut u8, dk: &[u8; DK]) -> c_int;
                fn keygen_prepared(cpu: Cpu, ek: &mut [u8; EK], p: *mut u8, seed: &[u8; 64]);
                fn encaps_prepared(ct: &mut [u8; CT], key: &mut [u8; 32], p: *const u8, m: &[u8; 32]) -> c_int;
                fn decaps_prepared(key: &mut [u8; 32], ct: &[u8; CT], p: *const u8) -> c_int;
            }
            pub fn keygen(cpu: Cpu, ek: &mut [u8; EK], dk: &mut [u8; DK], seed: &[u8; 64]) {
                unsafe { c::keygen(cpu, ek, dk, seed) }
            }
            pub fn encaps(cpu: Cpu, ct: &mut [u8; CT], key: &mut [u8; 32], ek: &[u8; EK], m: &[u8; 32]) -> Result {
                verdict(unsafe { c::encaps(cpu, ct, key, ek, m) })
            }
            pub fn decaps(cpu: Cpu, key: &mut [u8; 32], ct: &[u8; CT], dk: &[u8; DK]) -> Result {
                verdict(unsafe { c::decaps(cpu, key, ct, dk) })
            }
            prepared!(PreparedEk, size::$pe, "An encapsulation key with its matrix.");
            impl PreparedEk {
                pub fn prepare(&mut self, cpu: Cpu, ek: &[u8; EK]) -> Result {
                    self.0.fill(|p| unsafe { c::prepare_ek(cpu, p, ek) })
                }
                pub fn encaps(&self, ct: &mut [u8; CT], key: &mut [u8; 32], m: &[u8; 32]) -> Result {
                    self.0.with(|p| unsafe { c::encaps_prepared(ct, key, p, m) })
                }
            }
            prepared!(PreparedDk, size::$pd, "A decapsulation key with its matrix.");
            impl PreparedDk {
                pub fn prepare(&mut self, cpu: Cpu, dk: &[u8; DK]) -> Result {
                    self.0.fill(|p| unsafe { c::prepare_dk(cpu, p, dk) })
                }
                pub fn keygen(&mut self, cpu: Cpu, ek: &mut [u8; EK], seed: &[u8; 64]) {
                    let _ = self.0.fill(|p| (unsafe { c::keygen_prepared(cpu, ek, p, seed) }, 1).1);
                }
                pub fn decaps(&self, key: &mut [u8; 32], ct: &[u8; CT]) -> Result {
                    self.0.with(|p| unsafe { c::decaps_prepared(key, ct, p) })
                }
            }
        }
    };
}
mlkem!(mlkem512, "mlkem512", MLKEM512_EK, MLKEM512_DK, 800, 1632, 768);
mlkem!(mlkem768, "mlkem768", MLKEM768_EK, MLKEM768_DK, 1184, 2400, 1088);
mlkem!(mlkem1024, "mlkem1024", MLKEM1024_EK, MLKEM1024_DK, 1568, 3168, 1568);

/// The message representative of ML-DSA; for HashML-DSA, hashed is true and the message is OID ‖ PH(M).
pub fn mldsa_mu(cpu: Cpu, mu: &mut [u8; 64], tr: &[u8; 64], hashed: bool, context: &[u8], message: &[u8]) -> Result {
    let (c, m) = (context, message);
    verdict(unsafe { fastpq_mldsa_mu(cpu, mu, tr, hashed as c_int, c.as_ptr(), c.len(), m.as_ptr(), m.len()) })
}

macro_rules! mldsa {
    ($module:ident, $prefix:literal, $ps:ident, $pv:ident, $pk:literal, $sk:literal, $sig:literal) => {
        pub mod $module {
            use super::*;
            pub const PK: usize = $pk;
            pub const SK: usize = $sk;
            pub const SIG: usize = $sig;
            type Bytes = *const u8;
            link! { $prefix,
                fn keygen(cpu: Cpu, pk: &mut [u8; PK], sk: &mut [u8; SK], seed: &[u8; 32]) -> c_int;
                fn sign(cpu: Cpu, sig: &mut [u8; SIG], sk: &[u8; SK], m: Bytes, n: usize, c: Bytes, cn: usize, rnd: &[u8; 32]) -> c_int;
                fn sign_mu(cpu: Cpu, sig: &mut [u8; SIG], sk: &[u8; SK], mu: &[u8; 64], rnd: &[u8; 32]) -> c_int;
                fn verify(cpu: Cpu, pk: &[u8; PK], sig: &[u8; SIG], m: Bytes, n: usize, c: Bytes, cn: usize) -> c_int;
                fn verify_mu(cpu: Cpu, pk: &[u8; PK], sig: &[u8; SIG], mu: &[u8; 64]) -> c_int;
                fn prepare_sk(cpu: Cpu, p: *mut u8, sk: &[u8; SK]) -> c_int;
                fn keygen_prepared(cpu: Cpu, pk: &mut [u8; PK], p: *mut u8, seed: &[u8; 32]) -> c_int;
                fn sign_prepared(sig: &mut [u8; SIG], p: Bytes, m: Bytes, n: usize, c: Bytes, cn: usize, rnd: &[u8; 32]) -> c_int;
                fn sign_prepared_mu(sig: &mut [u8; SIG], p: Bytes, mu: &[u8; 64], rnd: &[u8; 32]) -> c_int;
                fn prepare_pk(cpu: Cpu, p: *mut u8, pk: &[u8; PK]) -> c_int;
                fn verify_prepared(p: Bytes, sig: &[u8; SIG], m: Bytes, n: usize, c: Bytes, cn: usize) -> c_int;
                fn verify_prepared_mu(p: Bytes, sig: &[u8; SIG], mu: &[u8; 64]) -> c_int;
            }
            pub fn keygen(cpu: Cpu, pk: &mut [u8; PK], sk: &mut [u8; SK], seed: &[u8; 32]) -> Result {
                verdict(unsafe { c::keygen(cpu, pk, sk, seed) })
            }
            pub fn sign(cpu: Cpu, sig: &mut [u8; SIG], sk: &[u8; SK], m: &[u8], context: &[u8], rnd: &[u8; 32]) -> Result {
                verdict(unsafe { c::sign(cpu, sig, sk, m.as_ptr(), m.len(), context.as_ptr(), context.len(), rnd) })
            }
            pub fn sign_mu(cpu: Cpu, sig: &mut [u8; SIG], sk: &[u8; SK], mu: &[u8; 64], rnd: &[u8; 32]) -> Result {
                verdict(unsafe { c::sign_mu(cpu, sig, sk, mu, rnd) })
            }
            pub fn verify(cpu: Cpu, pk: &[u8; PK], sig: &[u8; SIG], m: &[u8], context: &[u8]) -> Result {
                verdict(unsafe { c::verify(cpu, pk, sig, m.as_ptr(), m.len(), context.as_ptr(), context.len()) })
            }
            pub fn verify_mu(cpu: Cpu, pk: &[u8; PK], sig: &[u8; SIG], mu: &[u8; 64]) -> Result {
                verdict(unsafe { c::verify_mu(cpu, pk, sig, mu) })
            }
            prepared!(Signer, size::$ps, "A private key with its matrix.");
            impl Signer {
                pub fn prepare(&mut self, cpu: Cpu, sk: &[u8; SK]) -> Result {
                    self.0.fill(|p| unsafe { c::prepare_sk(cpu, p, sk) })
                }
                pub fn keygen(&mut self, cpu: Cpu, pk: &mut [u8; PK], seed: &[u8; 32]) -> Result {
                    self.0.fill(|p| unsafe { c::keygen_prepared(cpu, pk, p, seed) })
                }
                pub fn sign(&self, sig: &mut [u8; SIG], m: &[u8], context: &[u8], rnd: &[u8; 32]) -> Result {
                    self.0.with(|p| unsafe { c::sign_prepared(sig, p, m.as_ptr(), m.len(), context.as_ptr(), context.len(), rnd) })
                }
                pub fn sign_mu(&self, sig: &mut [u8; SIG], mu: &[u8; 64], rnd: &[u8; 32]) -> Result {
                    self.0.with(|p| unsafe { c::sign_prepared_mu(sig, p, mu, rnd) })
                }
            }
            prepared!(Verifier, size::$pv, "A public key with its matrix.");
            impl Verifier {
                pub fn prepare(&mut self, cpu: Cpu, pk: &[u8; PK]) -> Result {
                    self.0.fill(|p| unsafe { c::prepare_pk(cpu, p, pk) })
                }
                pub fn verify(&self, sig: &[u8; SIG], m: &[u8], context: &[u8]) -> Result {
                    self.0.with(|p| unsafe { c::verify_prepared(p, sig, m.as_ptr(), m.len(), context.as_ptr(), context.len()) })
                }
                pub fn verify_mu(&self, sig: &[u8; SIG], mu: &[u8; 64]) -> Result {
                    self.0.with(|p| unsafe { c::verify_prepared_mu(p, sig, mu) })
                }
            }
        }
    };
}
mldsa!(mldsa44, "mldsa44", MLDSA44_SIGNER, MLDSA44_VERIFIER, 1312, 2560, 2420);
mldsa!(mldsa65, "mldsa65", MLDSA65_SIGNER, MLDSA65_VERIFIER, 1952, 4032, 3309);
mldsa!(mldsa87, "mldsa87", MLDSA87_SIGNER, MLDSA87_VERIFIER, 2592, 4896, 4627);
