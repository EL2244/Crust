//! The watch on freed blocks, at 7 of 10 with all jobs of one party.
#[allow(dead_code)]
mod common;
#[path = "cases/wipe.rs"]
mod wipe;

#[test]
fn no_secret_is_left() {
    wipe::no_secret_is_left(common::SMALL, 7);
}
