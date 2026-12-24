//! The heap bytes that a loaded store holds at one party of 10, 19 and 25, beside the length of the store on disk.
//! cargo run --release -p glaze-lasting-samples --example loaded
#[allow(dead_code)]
#[path = "../../shared/tests/common/peak.rs"]
mod peak;

use glaze_lasting_samples::params::Form;
use glaze_lasting_samples::{deal, store};

fn main() {
    peak::control();
    for (t, n) in [(7, 10), (13, 19), (17, 25)] {
        let members = deal::members(t, n, &[1; 32]);
        let (bytes, marks) = deal::stores(Form::SAMPLES, &members, &[2; 32]).0.swap_remove(0).write();
        let (loaded, held, most) = peak::watch(|| store::load(&members[0], &bytes, &marks));
        assert!(loaded.is_ok(), "the store loads");
        println!("{t} of {n}: {} B on disk, {held} B held after the load, {most} B at its peak", bytes.len());
    }
}
