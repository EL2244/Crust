//! Altered messages cause no panic and no false signature: five signers on ML-DSA-87, with blocks of two attempts,
//! on dealt coins that pass the window and on a session of the insecure engine.
#[allow(dead_code)]
mod common;
use common::keys::{Listed, REDUCED};
use common::run;
use glaze_joined::form::Form;
use glaze_joined::keys::Group;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

/// The key, dealt once, and its group. Each replay loads the keys again.
fn dealt(form: Form) -> (Listed, Arc<Group>) {
    let key = Listed::passing_in(form, &[run::SMALL], 0, 1).under_reduced();
    let group = key.group(run::SMALL, REDUCED, key.assumed(run::SMALL, REDUCED)).expect("a group");
    (key, Arc::new(group))
}

#[test]
fn each_change_in_signing_is_refused_or_borne() {
    signing(Form::PLAIN);
}

#[test]
fn each_change_in_tossed_signing_is_refused_or_borne() {
    signing(Form::TOSSED);
}

fn signing(form: Form) {
    let (key, group) = dealt(form);
    let play = |meter: &mut Meter, seeds| run::short(meter, &group, key.keys(run::SMALL), seeds);
    campaign(|| Meter::new(5), play).assert_clean();
}

#[test]
fn each_change_in_a_whole_run_is_refused_or_borne() {
    whole(Form::PLAIN);
}

#[test]
fn each_change_in_a_whole_tossed_run_is_refused_or_borne() {
    whole(Form::TOSSED);
}

fn whole(form: Form) {
    let (key, group) = dealt(form);
    let play = |meter: &mut Meter, seeds| {
        run::whole::<moulin_mpc::engine::Plain>(meter, &group, key.keys(run::SMALL), 2, seeds)
    };
    campaign(|| Meter::new(5), play).assert_clean();
}
