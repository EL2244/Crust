//! The plain form: all honest signers are copied before Commit, or repeat their bytes of Name, and releases give a rest.
#[allow(dead_code)]
#[path = "../../../glaze/shared/tests/common/mod.rs"]
mod common;
#[allow(dead_code)]
mod regress_support;
use regress_support::repeat::{latents_return, masks_return};

#[test]
#[ignore = "about four minutes on four cores"]
fn copies_of_a_ready_pool() {
    latents_return(None, 410, &[1, 3, 5]);
}

#[test]
#[ignore = "about four minutes on four cores"]
fn repeats_of_name() {
    masks_return(true, 2100, &[256, 512, 1024, 2048]);
    masks_return(false, 1000, &[256]);
}
