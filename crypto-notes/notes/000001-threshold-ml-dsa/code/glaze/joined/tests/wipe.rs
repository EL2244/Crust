//! No block of the heap that a signer frees while it signs holds a key, a seed, a share of a coin, a direction or a
//! nonce, after each step, a refusal or the end.
#[allow(dead_code)]
mod common;
#[path = "cases/wipe.rs"]
mod wipe;

use common::run;
use glaze_joined::form::{Form, LATE};

#[test]
fn signing_leaves_no_secret() {
    wipe::leaves_none(|| run::small_in(Form::PLAIN, 5, 2, 0));
}

#[test]
fn signing_in_the_tossed_form_leaves_no_secret() {
    wipe::leaves_none(|| run::small_in(Form::TOSSED, 5, 2, 0));
}

#[test]
fn entries_take_no_old_bytes_of_the_stack() {
    wipe::entries_are_clean([run::SMALL, 201], 40);
}

#[test]
fn a_dealer_leaves_no_secret() {
    wipe::dealers_leave_none(201);
}

#[test]
fn tested_rests_take_no_old_bytes_of_the_stack() {
    wipe::tested_rests_are_clean(Form::PLAIN, 201);
    wipe::tested_rests_are_clean(Form { kind: LATE, level: 192 }, 201);
}

#[test]
fn a_reply_that_is_too_long_is_not_copied() {
    wipe::long_replies_stay(run::small_in(Form::TOSSED, 5, 2, 0));
}

#[test]
fn a_group_takes_no_old_bytes_of_the_stack() {
    wipe::groups_are_clean([run::SMALL, 201]);
}

#[test]
fn a_dropped_pool_frees_its_blocks_wiped() {
    wipe::blocks_go_wiped(run::small(5, 2, 0));
}
