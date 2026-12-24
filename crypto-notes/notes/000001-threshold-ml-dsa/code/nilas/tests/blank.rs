//! A blank key, under which stock verifiers take a signature from anyone.
use harness::stock::{assert_verifies, blank_signature};

#[test]
fn no_signature_counts_under_a_blank_key() {
    for key in [[0; 1952], [255; 1952]] {
        let sig = blank_signature(&key, b"", b"message");
        assert_verifies(&key, b"", b"message", &sig);
        assert!(!nilas::ext::verify(mldsa::Set::MlDsa65, &key, b"", b"message", &sig));
    }
}
