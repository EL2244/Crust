//! No block up to 1 MB that a load, a start, a session, a call or a signer frees holds a listed secret. The list has
//! the first values of shares, tags, keys, digits, seeds, draws, pads, masks, nonces, verdicts and kept lists.
#[path = "cases/alike.rs"]
mod alike;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/keep.rs"]
mod keep;
#[path = "cases/pool_wipe.rs"]
mod pool_wipe;
#[path = "cases/tree_wipe.rs"]
mod tree_wipe;

use glaze_joined::form::Form;

#[test]
fn working_copies_of_a_tree_are_wiped() {
    for kind in [Form::PLAIN, Form::TOSSED] {
        tree_wipe::none_stays(common::play::Play::new(kind, 5, 3, 1, 1));
    }
    // A path of five digests would grow.
    let leaves = Vec::from_iter((0..17).map(|i| core::array::from_fn(|x| if x < 48 { 7 + i } else { 0 })));
    let tree = || drop(glaze_lasting::strings::root_and_path(&[1; 70], &leaves, 3));
    assert!(!keep::frees(tree, tree_wipe::digests));
}
