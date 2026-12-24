//! One run of the five rounds with its Load, for the check of constant time (CT_EXAMPLE=ct-runs bash ct.sh).
#[path = "../tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let row = rime_earned::Row::find(205).expect("a row");
    common::runs::Keys::make(&mut Meter::new(10), &row, Seeds::Fixed("ct"), 1).expect("a key");
}
