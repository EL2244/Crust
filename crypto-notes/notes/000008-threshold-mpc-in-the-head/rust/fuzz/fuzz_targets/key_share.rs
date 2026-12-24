//! Key shares from disk, with and without a matching checksum.
#![no_main]

use mqom::{FAST, Params, SecretKey};
use mqom_threshold::KeyShare;
use std::sync::LazyLock;
use tf_core::shake::tagged_hash;

static VALID: LazyLock<Vec<u8>> = LazyLock::new(|| {
    mqom_threshold::split(&SecretKey::generate(&FAST), 2, 4).unwrap()[1].to_bytes().to_vec()
});

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    let (mut bytes, forged, set) = (input.edit(&VALID), input.flag(), Params::ALL[input.below(2)].name());
    if forged {
        tf_fuzz::repair(&mut bytes, |body| {
            tagged_hash("tmqom key file", &[set.as_bytes(), body]).bytes::<32>()
        });
    }
    let share = KeyShare::from_bytes(&bytes);
    assert!(forged || share.is_ok() == (bytes == *VALID));
    if let Ok(share) = share {
        assert_eq!(*share.to_bytes(), bytes);
        assert!(
            share.parties().contains(share.me()) && (2..=share.parties().len()).contains(&share.threshold())
        );
        share.fingerprint();
    }
});
