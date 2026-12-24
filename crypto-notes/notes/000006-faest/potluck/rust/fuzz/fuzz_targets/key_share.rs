//! Key shares from disk, with and without a matching checksum.
#![no_main]

use faest::SecretKey;
use std::sync::LazyLock;
use tf_core::shake::tagged_hash;
use tf_threshold::{Access, KeyShare, keygen};

static VALID: LazyLock<Vec<u8>> = LazyLock::new(|| {
    let key = SecretKey::generate(faest::Scheme::all().next().unwrap());
    keygen::split(&key, Access { threshold: 2, helpers: 1 }, 4).unwrap()[1].to_bytes().to_vec()
});

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    let (mut bytes, forged) = (input.edit(&VALID), input.flag());
    if forged {
        tf_fuzz::repair(&mut bytes, |body| tagged_hash("threshold-faest key file", &[body]).bytes::<32>());
    }
    let share = KeyShare::from_bytes(&bytes);
    assert!(forged || share.is_ok() == (bytes == *VALID));
    if let Ok(share) = share {
        assert_eq!(*share.to_bytes(), bytes);
        assert!(share.parties().contains(share.me()) && share.holders().is_subset(share.parties()));
        assert!((2..=share.holders().len()).contains(&share.threshold()));
        share.fingerprint();
    }
});
