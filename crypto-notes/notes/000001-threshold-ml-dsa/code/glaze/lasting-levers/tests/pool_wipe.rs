//! No block up to 1 MB that a load, a start, a session, a call or a signer frees holds a listed secret. The list has
//! the first values of shares, tags, keys, digits, seeds, draws, pads, masks, nonces, verdicts and kept lists.
#[path = "../../lasting/tests/cases/alike.rs"]
mod alike;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "../../lasting/tests/common/keep.rs"]
mod keep;
#[path = "cases/pool_wipe.rs"]
mod pool_wipe;
#[path = "../../lasting/tests/cases/tree_wipe.rs"]
mod tree_wipe;
#[path = "cases/wiped.rs"]
mod wiped;

use pool_wipe::{chains, pad, squares, vectors};

#[test]
fn working_copies_of_a_tree_are_wiped() {
    tree_wipe::none_stays(common::play::Play::new(5, 3, 1, 1));
}
