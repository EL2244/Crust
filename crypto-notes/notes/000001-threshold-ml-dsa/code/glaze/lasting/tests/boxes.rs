//! The boxes, and the lists with empty places, that hold the state of a set-up and of a signer are overwritten
//! when they are freed. A new signer and a new host take along no long run of the stack.
extern crate glaze_lasting as own;
#[path = "cases/boxed_setup.rs"]
mod boxed_setup;
#[path = "cases/boxed_signer.rs"]
mod boxed_signer;
#[path = "cases/boxes.rs"]
mod boxes;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/keep.rs"]
mod keep;

use boxes::Sizes;
use own::error::WipedVec;

/// The sizes in a set-up with three partners. A list that grows may take four places.
fn run_sizes(run: usize, places: [usize; 3]) -> Sizes {
    Sizes([&[run][..], &places.map(|x| 3 * x), &places.map(|x| 4 * x)].concat(), Vec::new())
}

#[test]
fn a_list_that_grows_leaves_no_block() {
    let grown = || {
        let mut list = WipedVec::with_capacity(1);
        (1..9u8).for_each(|x| list.push([x; 32]));
        list.reserve_exact(99);
        assert_eq!((list.len(), list[0], list[7]), (8, [1; 32], [8; 32]));
        list
    };
    assert!(keep::freed(grown).is_empty());
}
