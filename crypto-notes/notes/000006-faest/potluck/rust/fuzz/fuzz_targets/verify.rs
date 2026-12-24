//! Edited keys, messages and signatures: only the original verifies, and what parses is canonical.
#![no_main]

use faest::params::{N_MASK, N_MULT};
use faest::{PublicKey, SecretKey, challenge::Chall3, signature::Signature};
use std::sync::OnceLock;

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static SIGNED: [OnceLock<(PublicKey, Vec<u8>)>; 8] = [const { OnceLock::new() }; 8];
    let input = &mut tf_fuzz::Input(data);
    let (index, scheme) = tf_fuzz::scheme(input);
    let (key, valid) = SIGNED[index].get_or_init(|| {
        let key = SecretKey::new(scheme, [0x42; 16], [7; 16]).unwrap();
        (*key.public_key(), key.sign_with(b"message", &[1; 16]))
    });
    let (tau, ell, t_open) = (scheme.params.tau(), scheme.params.ell(), scheme.params.t_open());
    let opening = [tau * scheme.params.leaf_commitment_bytes(), 16 * t_open];
    let fields = [(tau - 1) * ell / 8, N_MASK * N_MULT / 8, 64, ell / 8, 96, opening[0], opening[1], 16, 16];
    let (mut signature, mend) = (input.edit_field(valid, &fields), input.flag());
    // Clears the grinding bits and the padding, letting other challenges reach the last hash.
    if mend && signature.len() == valid.len() {
        let (params, end) = (scheme.params, valid.len() - 36);
        let bits =
            u128::from_le_bytes(*signature[end..].first_chunk().unwrap()) & (u128::MAX >> params.w_grind());
        let unused = params
            .t_open()
            .saturating_sub(Chall3::from_bytes(&params, bits.to_le_bytes()).unwrap().revealed_nodes().len());
        signature[end..][..16].copy_from_slice(&bits.to_le_bytes());
        signature[end - 16 * unused..end].fill(0);
    }
    let message = input.edit(b"message");
    let other =
        input.edit(&key.to_bytes()).try_into().map_or(*key, |bytes| PublicKey::from_bytes(scheme, &bytes));
    let mu = other.mu(&message);
    if let Some(fields) = Signature::parse(&other, &mu, &signature) {
        assert_eq!(fields.to_bytes(&other, &mu), signature);
    }
    let unchanged = (&other, &message[..], &signature) == (key, b"message", valid);
    assert_eq!(tf_fuzz::verify(&other, &message, &signature), unchanged);
});
