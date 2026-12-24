//! A build with no feature generates keys, makes pools and signs in the three forms, with the bytes of the vectors.
mod common;
use common::{Lines, Task, task};
use harness::hex;
use harness::vectors::read;
use pingo::bound::Form;

/// Holds the lines of a run against those of a file under a head, and gives the count of lines that both have.
fn met(file: &str, head: &str, lines: &Lines) -> usize {
    let stored = read(format!("{}/../../glaze/shared/vectors/{file}.txt", env!("CARGO_MANIFEST_DIR")));
    let mut count = 0;
    for (name, value) in lines {
        let text = if *name == "blocks used" { value[0].to_string() } else { hex(value) };
        if let Some(line) = stored.iter().find(|line| line.0 == format!("{head}, {name}")) {
            assert_eq!(line.1, text, "{file}: {name}");
            count += 1;
        }
    }
    count
}

/// Work ahead of the message changes no byte.
#[test]
fn runs_on_generated_keys_meet_the_vectors() {
    for ahead in [false, true] {
        let (task, head) = (Task { ahead, ..task(5, 3, &[0, 1, 2, 3, 4], 6) }, "5 of 5, 3 active");
        assert_eq!(met("runs", head, &common::plain(task, 0).expect("a signature")), 13);
        let bound = common::bound(Form::Bound, task, 0).expect("a signature");
        assert_eq!([met("bound", head, &bound), met("bound-keys", "form 2, 5 of 5", &bound)], [12, 2]);
        assert_eq!(met("late", head, &common::bound(Form::Late, task, 0).expect("a signature")), 12);
    }
}

#[test]
fn a_set_with_gaps_signs() {
    let task = task(7, 5, &[0, 2, 3, 5, 6], 6);
    let late = common::bound(Form::Late, task, 0).expect("a signature");
    assert_eq!(met("bound-keys", "form 3, 5 of 7", &late), 2);
    assert!((0..4).any(|run| common::bound(Form::Bound, task, run).is_ok()));
    assert!((0..4).any(|run| common::plain(task, run).is_ok()));
}
