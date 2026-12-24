//! The bound form: all honest signers repeat their bytes of Name, and means of responses and scores give a rest.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use pingo::bound::Form;
use regress_support::repeat::{controls, latents_return};

#[test]
#[ignore = "about five minutes on four cores"]
fn five_pools_and_controls() {
    latents_return(Some(Form::Bound), 410, &[1, 3, 5]);
    controls(Form::Bound);
}
