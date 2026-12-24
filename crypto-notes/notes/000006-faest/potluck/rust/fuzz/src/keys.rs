//! What must hold for the key shares that honest parties end with.

use crate::cheaters::recover;
use faest::SecretKey;
use tf_threshold::KeyShare;

/// The shares belong to one sharing. If they are enough, they hold the secret key and a valid tag.
pub fn assert_consistent(keys: &[&KeyShare]) {
    let Some(first) = keys.first() else { return };
    let bytes: Vec<_> = keys.iter().map(|key| key.to_bytes()).collect();
    let files: Vec<_> = keys.iter().zip(&bytes).map(|(key, bytes)| (key.me().into(), &bytes[..])).collect();
    // The holder's number, the access, the secrets, the pair keys and the checksum come last.
    let common = bytes[0].len() - 3 - 48 - 32 * first.parties().len() - 32;
    assert!(bytes.iter().all(|own| own[..common] == bytes[0][..common]), "keys or groups differ");
    assert!(keys.iter().all(|key| (key.threshold(), key.holders()) == (first.threshold(), first.holders())));
    if let Some([k, xi, tag]) =
        recover(&files, first.parties().len(), first.holders().len(), first.threshold())
    {
        let key = first.public_key();
        let secret = SecretKey::new(key.scheme, k.to_bytes(), key.x).expect("an allowed key");
        assert!(secret.public_key() == key, "the shares hold another key");
        assert!(tag == xi * (k ^ (xi * xi)), "a wrong tag");
    }
}
