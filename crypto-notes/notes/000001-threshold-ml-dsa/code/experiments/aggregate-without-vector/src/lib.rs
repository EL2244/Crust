//! The whole runs of the crate aggregate, on its default build: the provers over the verifier with no feature.
#![forbid(unsafe_code)]

#[test]
fn the_verifier_has_no_feature() {
    assert_eq!([aggregate_verify::CLMUL_BUILD, aggregate_verify::VECTOR_BUILD], [false; 2])
}
