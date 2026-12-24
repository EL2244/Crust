//! A blank key, under which stock verifiers take a signature from anyone.
use harness::stock::{assert_verifies, blank_signature};

#[test]
fn no_signature_counts_under_a_blank_key() {
    for key in [[0; 2592], [255; 2592]] {
        let sig = blank_signature(&key, b"", b"message");
        assert_verifies(&key, b"", b"message", &sig);
        assert!(!rime::parts::verify(&key, b"", b"message", &sig));
    }
}
