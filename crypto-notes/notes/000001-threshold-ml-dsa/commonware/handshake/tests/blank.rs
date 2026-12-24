//! A blank key, under which stock verifiers take a signature from anyone.
use chain_handshake::{Identity, forms, hash};
use harness::stock::{assert_verifies, blank_signature};
use mldsa::Set::MlDsa65;

#[test]
fn no_signature_counts_under_a_blank_key() {
    let me = forms::Stock::new(MlDsa65, &[1; 32], false).unwrap();
    for key in [[0; 1952], [255; 1952]] {
        let framed = forms::frame(b"space", b"message");
        let sig = blank_signature(&key, b"", &framed);
        assert_verifies(&key, b"", &framed, &sig);
        let carried = [&key[..], &sig].concat();
        assert!(!forms::verify_named(MlDsa65, &hash::name(&key), b"space", b"message", &carried));
        assert!(!me.verify(&key, b"space", b"message", &sig) && forms::expand(MlDsa65, &key).is_none());
    }
}
