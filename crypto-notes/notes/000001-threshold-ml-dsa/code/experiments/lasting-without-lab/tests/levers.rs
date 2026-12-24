//! The library glaze-lasting-levers in its full form.
extern crate levers as glaze_lasting;
extern crate levers as glaze_lasting_levers;
#[path = "common/files.rs"]
mod files;
#[allow(dead_code)]
#[path = "../../../glaze/lasting-levers/support/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "common/marks.rs"]
mod marks;
#[allow(dead_code)]
#[path = "../../../glaze/lasting-levers/tests/common/run.rs"]
mod run;

use glaze_joined::form::Form as Kind;
use glaze_lasting::class::Class;
use glaze_lasting::params::{COLUMNS, Form};
use glaze_lasting::pool::{Levers, Request};
use marks::{Case, SET};

const CASE: Case = Case {
    form: Form::SAMPLES,
    small: &[254, 2, 1, 2, 1],
    label: b"glaze-samples/store",
    tag: 200 + Form::SAMPLES.dealt() * 132 / 8 + (2 + 3 * COLUMNS) * Form::SAMPLES.long(),
};

#[test]
fn the_tasks_are_those_of_the_vectors() {
    marks::tasks("lasting-samples/vectors/setup", CASE.form);
}

#[test]
fn a_run_meets_its_vectors_and_false_stores_are_refused() {
    let head = "glaze-lasting-levers in the full form: 5 of 5 on row 207, a set-up and a pool in each class.";
    let mut v = files::open("levers", head, Form::read(CASE.small).is_some());
    marks::whole(&mut v, "", Kind::PLAIN, &CASE, &|group, loaded| {
        let one = |(class, tree, ahead)| {
            let levers = Levers { class, tree, ahead };
            let request = Request::new(group, loaded.name(), loaded.form(), &SET, 5, 3, levers);
            (format!("{levers:?}"), request.expect("a request"))
        };
        let all = [
            (Class::A, true, true),
            (Class::B, true, false),
            (Class::C, false, false),
            (Class::HashedA, true, false),
            (Class::HashedB, false, false),
            (Class::HashedC, true, true),
        ];
        Vec::from(all.map(one))
    });
    v.finish();
}
