//! The library glaze-lasting in its full form.
extern crate lasting as glaze_lasting;
#[path = "common/files.rs"]
mod files;
#[allow(dead_code)]
#[path = "../../../glaze/lasting/support/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "common/marks.rs"]
mod marks;
#[allow(dead_code)]
#[path = "../../../glaze/lasting/tests/common/run.rs"]
mod run;

use glaze_joined::form::Form as Kind;
use glaze_lasting::params::{COLUMNS, Form};
use glaze_lasting::pool::Request;
use marks::{Case, SET};

const CASE: Case = Case {
    form: Form::LATE,
    small: &[255, 2, 3],
    label: b"glaze-lasting/store",
    tag: 198 + Form::LATE.dealt() * 132 / 8 + 32 * COLUMNS,
};

#[test]
fn the_tasks_are_those_of_the_vectors() {
    marks::tasks("lasting/vectors/setup", CASE.form);
}

#[test]
fn a_run_meets_its_vectors_and_false_stores_are_refused() {
    let head =
        "glaze-lasting in the late form: 5 of 5 on row 207, a set-up and two pools for a key of each kind.";
    let mut v = files::open("lasting", head, Form::read(CASE.small).is_some());
    for (kind, name) in [(Kind::PLAIN, "plain, "), (Kind::TOSSED, "tossed, ")] {
        marks::whole(&mut v, name, kind, &CASE, &|group, loaded| {
            let request = |tree| Request::new(group, loaded.name(), loaded.form(), &SET, 5, 3, tree);
            Vec::from([true, false].map(|tree| (format!("tree {tree}"), request(tree).expect("a request"))))
        });
    }
    v.finish();
}
