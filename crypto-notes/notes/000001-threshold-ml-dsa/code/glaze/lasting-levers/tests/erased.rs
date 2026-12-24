//! Early erasures, seen in the live blocks of the heap.
extern crate glaze_lasting_levers as glaze_lasting;
#[allow(dead_code)]
mod common;
#[path = "cases/early.rs"]
mod early;
#[path = "../../lasting/tests/cases/erased.rs"]
mod erased;
#[path = "../../lasting/tests/cases/live.rs"]
mod live;
