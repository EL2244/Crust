//! Late binding: all honest signers repeat their bytes of Name, and means of responses and scores give a rest.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use pingo::bound::Form;
use regress_support::repeat::{controls, latents_return};

#[test]
fn one_pool() {
    latents_return(Some(Form::Late), 330, &[1]);
}

#[test]
#[ignore = "about eight minutes on four cores"]
fn ten_pools_and_controls() {
    latents_return(Some(Form::Late), 410, &[3, 5, 10]);
    controls(Form::Late);
}
