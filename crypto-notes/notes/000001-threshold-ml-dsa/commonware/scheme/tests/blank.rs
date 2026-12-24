//! A blank key, under which stock verifiers take a signature from anyone.
use chain_scheme::backend::{AwsLc, Backend, Plain, RustCrypto};
use harness::stock::{assert_verifies, blank_signature};

fn by<B: Backend>(key: &[u8; 1952], sig: &[u8]) -> bool {
    B::verify(&B::expand(key), b"message", sig)
}

#[test]
fn no_signature_counts_under_a_blank_key() {
    for key in [[0; 1952], [255; 1952]] {
        let sig = blank_signature(&key, b"", b"message");
        assert_verifies(&key, b"", b"message", &sig);
        assert!(!by::<Plain>(&key, &sig) && !by::<RustCrypto>(&key, &sig) && !by::<AwsLc>(&key, &sig));
    }
}
