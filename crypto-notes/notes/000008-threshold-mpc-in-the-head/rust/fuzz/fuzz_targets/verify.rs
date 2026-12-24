//! Edited keys, messages and signatures fail; the original verifies.
#![no_main]

use mqom::{Params, PublicKey, SecretKey, challenge::Challenge};
use std::sync::OnceLock;
use tf_core::Gf128;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static SIGNED: [OnceLock<(PublicKey, Vec<u8>)>; 2] = [const { OnceLock::new() }; 2];
    let input = &mut tf_fuzz::Input(data);
    let set = mqom_fuzz::set(input);
    let (key, valid) = SIGNED[set].get_or_init(|| {
        let key = SecretKey::new(Params::ALL[set], [0x42; 32], [7; 32]);
        (*key.public_key(), key.sign_with(Gf128::new(1), Gf128::new(2), b"message"))
    });
    let (path, e) = (16 * key.params.depth, input.below(key.params.tau));
    let fields = [32, 16, 4, e * (path + 64), path, 32, 16, 16];
    let (mut signature, mend) = (input.edit_field(valid, &fields), input.flag());
    // Moves on to a valid counter, so that other challenges reach the last hash.
    if mend && signature.len() == valid.len() {
        let (id, first) =
            (*signature.first_chunk().unwrap(), u32::from_le_bytes(*signature[48..].first_chunk().unwrap()));
        let nonce = (first..=u32::MAX).find(|&nonce| Challenge::derive(&key.params, id, nonce).is_some());
        signature[48..52].copy_from_slice(&nonce.unwrap_or(first).to_le_bytes());
    }
    let message = input.edit(b"message");
    let other = input
        .edit(&key.to_bytes())
        .try_into()
        .map_or(*key, |bytes| PublicKey::from_bytes(&key.params, &bytes));
    let unchanged = (&other, &message[..], &signature) == (key, b"message", valid);
    assert_eq!(mqom_fuzz::verify(&other, &message, &signature), unchanged);
});
