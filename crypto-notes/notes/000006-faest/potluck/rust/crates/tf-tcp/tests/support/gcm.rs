//! AES-128-GCM on the vectors of NIST and Wycheproof.

#[path = "../../../tf-core/tests/support/vectors.rs"]
mod vectors;

use super::*;
use vectors::{for_each, unhex};

#[test]
fn published_gcm() {
    for file in ["cavp_gcm", "wycheproof_gcm"] {
        for_each(file, |fields| {
            let [key, nonce, associated, plain, cipher, tag] = [2, 3, 4, 5, 6, 7].map(|i| unhex(fields[i]));
            let (gcm, nonce) = (Gcm::new(key.try_into().unwrap()), nonce.try_into().unwrap());
            let (valid, mut text) = (fields[1] == "1", vec![1; cipher.len()]);
            if valid {
                assert_eq!(gcm.seal(nonce, &associated, &plain, &mut text)[..tag.len()], tag, "{fields:?}");
                assert_eq!(text, cipher, "{fields:?}");
            }
            // The standard allows shorter tags; this code does not.
            let accepted = gcm.open(nonce, &associated, &cipher, &tag, &mut text);
            assert_eq!(accepted, valid && tag.len() == TAG, "{fields:?}");
            assert_eq!(text, if accepted { plain } else { vec![0; cipher.len()] }, "{fields:?}");
        });
    }
}
