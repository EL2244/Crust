//! The provers make the files of the shared vectors again. The switches of the false provers hold for the whole
//! process, so the tests take turns, and a failure stops the other test.
mod common;
use aggregate_vectors::{FORMS, folder};
use common::objects::made_again;
use std::sync::Mutex;

static TURN: Mutex<()> = Mutex::new(());

fn each_is_made(wanted: &dyn Fn(&str, &str) -> bool) {
    let _turn = TURN.lock().unwrap();
    for form in FORMS {
        let names =
            folder().join(form).read_dir().unwrap().map(|e| e.unwrap().file_name().into_string().unwrap());
        let mut stored: Vec<String> = names.filter(|name| wanted(form, name)).collect();
        let mut made = made_again(form, &|name| wanted(form, name));
        stored.sort();
        made.sort();
        assert_eq!(made, stored)
    }
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn false_aggregates_are_made_again() {
    each_is_made(&|_, name| name.contains("-cheat-") || name.contains("-short-"))
}

/// The constants come with the pins, and the cases of two forms hold values that a proof fixes.
#[test]
#[ignore = "takes about an hour of one core with vector instructions, and 12 GB"]
fn each_file_is_made_again() {
    each_is_made(&|form, name| match name {
        "cases.json" => ["two-layer", "any-keys"].contains(&form),
        _ => !["kw0", "kw1", "clear-at"].iter().any(|k| name.starts_with(k)),
    })
}
