//! End to end with a dealer and the ideal test: signatures that the stock verifiers accept.
use glaze::lab::Lab;
use glaze::params;

#[test]
fn eight_of_eight_signs() {
    let lab = Lab::deal(8, 8, &harness::seed::fixed("glaze/test-deal", 0)).expect("dealt");
    let mut attempts = 0;
    for k in 0..2u64 {
        let msg = format!("message {k}");
        let (sig, st) = lab.sign(&harness::seed::fixed("glaze/test-sign", k), msg.as_bytes());
        let sig = sig.expect("signed");
        harness::stock::assert_verifies(&lab.public.pk, &[], msg.as_bytes(), &sig);
        eprintln!("{st:?}");
        assert!(st.gap < lab.derived.slack, "party 0's sent score within the slack of the proved one");
        attempts += st.attempts;
    }
    eprintln!("attempts {attempts}");
}

#[test]
fn eight_of_eight_signs_at_ml_dsa_87() {
    let row = params::find(params::Format::MlDsa87, 8, 8, 8, params::WIDTHS_RIME_87, 11).expect("a row");
    let lab = Lab::deal_for(row, &harness::seed::fixed("glaze/test-deal", 0)).expect("dealt");
    for k in 0..2u64 {
        let msg = format!("message {k}");
        let (sig, st) = lab.sign(&harness::seed::fixed("glaze/test-sign-87", k), msg.as_bytes());
        let sig = sig.expect("signed");
        assert_eq!(sig.len(), 4627);
        harness::stock::assert_verifies(&lab.public.pk, &[], msg.as_bytes(), &sig);
        assert!(st.gap < lab.derived.slack, "party 0's sent score within the slack of the proved one");
    }
}
