//! The boxes, and the lists with empty places, that hold the state of a set-up are overwritten when they are freed.
extern crate glaze_lasting_samples as own;
#[path = "../../lasting/tests/cases/boxed_setup.rs"]
mod boxed_setup;
#[path = "../../lasting/tests/cases/boxes.rs"]
mod boxes;
#[allow(dead_code)]
#[path = "../../lasting/tests/common/keep.rs"]
mod keep;

use boxes::Sizes;

mod common {
    use own::params::Form;

    /// The form of the short runs. It is not secure.
    pub const SMALL: Form = Form::small(2, 1, [2, 1]);
}

/// The sizes in a set-up with three partners.
fn run_sizes(run: usize, [pair, side, held]: [usize; 3]) -> Sizes {
    Sizes(vec![run, 3 * pair], vec![3 * side, 3 * held])
}
