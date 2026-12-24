//! Known answers, which the files of vectors/ hold. WRITE_VECTORS=1 writes them afresh.
mod common;
#[path = "vectors/whole.rs"]
mod whole;

use common::{LOPSIDED, STANDARD};
use moulin_unaided::engine::Plain;
use whole::{held, run, varied};

#[test]
fn vectors_of_whole_runs() {
    held(
        "runs.txt",
        &(run::<Plain>("standard", STANDARD, true) + &run::<Plain>("lopsided", LOPSIDED, false)),
    );
}

#[test]
fn vectors_of_a_varied_run() {
    held("varied-run.txt", &varied::<Plain>("varied 6", 952));
}

#[test]
fn vectors_of_the_sessions() {
    held("sessions.txt", &moulin_unaided::vectors::session_vectors());
}

#[test]
fn vectors_of_the_layouts() {
    held("layouts.txt", &moulin_unaided::vectors::layout_vectors());
}

#[test]
fn vectors_of_the_programs() {
    held("programs.txt", &moulin_unaided::vectors::program_vectors());
}
