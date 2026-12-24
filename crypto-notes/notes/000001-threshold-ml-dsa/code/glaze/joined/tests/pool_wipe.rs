//! No block of the heap that a signer's session frees holds a pair key, a key of the channel, a secret of
//! the run, a seed, kappa, a half or a padded share of a coin, at its end or after an abort. The boxes of Pool, Gates
//! and Squares go as zeros, and a ready pool has no padding.
#[allow(dead_code)]
mod common;
#[path = "cases/pool_wipe.rs"]
mod wipe;

use glaze_joined::form::Form;

fn leave_none(form: Form) {
    let (mut group, mut keys) = common::pool::cut(&[0, 1], 2, 4, 3, 128);
    group.row.form = form;
    keys.iter_mut().for_each(|k| k.form = form);
    wipe::leave_none((group, keys));
}

#[test]
fn a_session_leaves_no_secret() {
    leave_none(Form::PLAIN);
}

#[test]
fn a_session_of_the_tossed_form_leaves_no_secret() {
    leave_none(Form::TOSSED);
}
