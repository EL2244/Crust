//! The crate, through its public interface, under the selection of routines that SELECTION names.

use crate::{Kem, Set};
use fastfrodo::error::OpaqueError;
use fastfrodo::frodo::{self, ephemeral};
use std::cell::RefCell;
use std::sync::Once;

/// A name, the features to hide and the variant. All of them differ on Ice Lake.
#[cfg(target_arch = "x86_64")]
pub const SELECTIONS: [(&str, &str, &str); 7] = [
    ("icx", "", ""),
    ("spr", "zmm-hint", "inner"),
    ("gnr", "zmm-hint", "no-inner"),
    ("zen4", "zmm-hint,intel", "inner"),
    ("clx", "vaes", ""),
    ("vaes", "avx512f,avx512bw,avx512vl,vnni", ""),
    ("aesni", "avx512", ""),
];
/// A name, the bits of AT_HWCAP to hide and the part number of the core.
#[cfg(target_arch = "aarch64")]
pub const SELECTIONS: [(&str, u64, u64); 4] =
    [("n1", 1 << 17 | 1 << 24, 0xd0c), ("v1", 0, 0xd40), ("nosha3", 1 << 17, 0xd40), ("sha3", 0, 0xd8e)];

thread_local! {
    static DRAW: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn source(out: &mut [u8]) -> Result<(), OpaqueError> {
    out.copy_from_slice(&DRAW.take());
    Ok(())
}

fn start(draw: &[u8]) {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        fastfrodo::rng::install_entropy_source(source).unwrap();
        let Ok(name) = std::env::var("SELECTION") else { return };
        let (_, hidden, choice) = *SELECTIONS.iter().find(|row| row.0 == name).expect("a known selection");
        // SAFETY: the programs have no other thread that reads the environment.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            std::env::set_var("FASTFRODO_CPU_DISABLE", hidden);
            std::env::set_var("FASTFRODO_VARIANT", choice);
        }
        // SAFETY: the features are those of this processor, or fewer.
        #[cfg(target_arch = "aarch64")]
        unsafe {
            unsafe extern "C" {
                safe fn getauxval(kind: u64) -> u64;
            }
            let hwcap = if cfg!(miri) { !0 } else { getauxval(16) };
            assert!(fastfrodo::cpu::aarch64::init_from_hwcap(hwcap & !hidden, Some(0x41 << 24 | choice << 4)));
        }
    });
    DRAW.set(draw.to_vec());
}

pub struct Ours;

impl Kem for Ours {
    fn generate(&self, set: Set, draw: &[u8]) -> Option<Vec<u8>> {
        start(draw);
        let s = set.sizes();
        let (private, public) = match set {
            Set::Standard(alg) => {
                let key = frodo::DecapsulationKey::generate(alg).ok()?;
                let private = key.expose_bytes();
                assert!(key.expose_seed().unwrap() == [&draw[..s.seed], &private[s.private - s.secret..]].concat());
                (private.to_vec(), key.encapsulation_key().bytes().to_vec())
            }
            Set::Ephemeral(alg) => {
                let key = ephemeral::DecapsulationKey::generate(alg).ok()?;
                (key.expose_bytes().to_vec(), key.encapsulation_key_bytes().to_vec())
            }
        };
        assert!(public == private[s.secret..][..s.public]);
        Some(private)
    }

    fn from_seed(&self, set: Set, bytes: &[u8]) -> Option<Vec<u8>> {
        start(&[]);
        let Set::Standard(alg) = set else { unreachable!() };
        let key = frodo::DecapsulationKey::from_seed(alg, bytes).ok()?;
        assert!(key.expose_seed() == Some(bytes));
        Some(key.expose_bytes().to_vec())
    }

    fn encapsulate(&self, set: Set, public: &[u8], draw: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
        start(draw);
        let (ciphertext, secret) = match set {
            Set::Standard(alg) => frodo::EncapsulationKey::from_bytes(alg, public).ok()?.encapsulate(),
            Set::Ephemeral(alg) => ephemeral::EncapsulationKey::from_bytes(alg, public).ok()?.encapsulate(),
        }
        .ok()?;
        Some((ciphertext.as_ref().to_vec(), secret.expose().to_vec()))
    }

    fn decapsulate(&self, set: Set, private: &[u8], ciphertext: &[u8]) -> Option<Vec<u8>> {
        start(&[]);
        let secret = match set {
            Set::Standard(alg) => {
                let key = frodo::DecapsulationKey::from_bytes(alg, private).ok()?;
                assert!(key.expose_bytes() == private && key.expose_seed().is_none());
                key.decapsulate(ciphertext)
            }
            Set::Ephemeral(alg) => {
                let key = ephemeral::DecapsulationKey::from_bytes(alg, private).ok()?;
                assert!(key.expose_bytes() == private);
                key.decapsulate(ciphertext)
            }
        };
        Some(secret.ok()?.expose().to_vec())
    }
}
