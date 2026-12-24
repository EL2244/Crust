//! Glaze on ML-DSA-87's verifier: whole signatures through the coordinator with real proofs on a dealt key, which the
//! stock ML-DSA-87 verifiers accept.
#[allow(dead_code)]
mod common;
use glaze::params;
use glaze::params::Format;
use harness::meter::Meter;
use harness::seed::Seeds;

#[test]
fn eight_of_eight_at_ml_dsa_87() {
    let row = params::find(Format::MlDsa87, 8, 8, 8, params::WIDTHS_RIME_87, 11).expect("a row");
    let mut meter = Meter::new(8);
    let (pk, sig) = common::whole_row(&mut meter, row, 8, Seeds::Fixed("glaze/test-87"), &|_| {}, &|_| {})
        .expect("signed");
    // The key and signature have ML-DSA-87's lengths, and every stock verifier accepts them.
    assert_eq!((pk.len(), sig.len()), (2592, 4627));
    harness::stock::assert_verifies(&pk, &[], b"a message", &sig);
    harness::stock::assert_refused(&pk, &[], b"another message", &sig);
}
