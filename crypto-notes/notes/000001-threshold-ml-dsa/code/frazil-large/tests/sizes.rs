//! The rows for few signers, and the length of a stored share.
mod common;

use common::{dealt, recorded};
use frazil_large::profile::Profile;
use harness::{Meter, seed::Seeds};

#[test]
fn each_row_has_a_form_for_few_signers() {
    for (n, f) in [(7, 2), (13, 4), (25, 8), (50, 16), (100, 33)] {
        let p = Profile::few(f + 1, n, f).unwrap();
        assert!(p.valid() && Profile::decode(&p.encode()) == Some(p) && Profile::few(f, n, f).is_none());
    }
}

#[test]
fn a_share_names_the_length_of_its_stored_form() {
    let (p, seeds) = (Profile::row(5, 7, 2).unwrap(), Seeds::Fixed("sizes"));
    let (keys, holders) = recorded(&mut Meter::new(7), &p, seeds);
    let share = dealt(&p, &holders, &keys, seeds).swap_remove(0);
    assert_eq!(share.stored_bytes(), share.encode().len());
}
