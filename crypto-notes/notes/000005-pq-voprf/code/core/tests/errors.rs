//! The text of each error.
use sylvanite_core::error::ApiError::*;

#[test]
fn messages() {
    for (e, text) in [
        (Deserialize, "malformed key encoding"),
        (InvalidKey, "invalid public key"),
        (InvalidInput, "invalid input or tag"),
        (InvalidRequest, "invalid request"),
        (Verify, "invalid response"),
        (Blind, "blinding failed"),
        (KeyGen, "key generation failed"),
        (Rng, "random number generator failed"),
        (Fault, "hardware fault detected"),
    ] {
        assert_eq!(e.to_string(), text);
    }
}
