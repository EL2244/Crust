//! The boxes, and the lists with empty places, that hold the state of a signer are overwritten when they are freed.
//! A new signer and a new host take along no long run of the stack.
extern crate glaze_lasting_levers as own;
#[path = "cases/boxed_signer.rs"]
mod boxed_signer;
#[path = "../../lasting/tests/cases/boxes.rs"]
mod boxes;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "../../lasting/tests/common/keep.rs"]
mod keep;
