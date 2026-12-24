//! The bytes and the time of one check of an aggregate in each class, on one thread, with the tables loaded before.
#[path = "../tests/common/mod.rs"]
mod common;
use aggregate_reference::aggregate::{Need, verify};
use aggregate_reference::tables::load;
use common::{file, header, signed, term_list};
use harness::{Row, Setting};

fn main() {
    let all = [("256", 16), ("1024", 24), ("16128", 48)];
    for (name, system) in &all[..if harness::bench::quick() { 1 } else { 3 }] {
        let (list, tables) = (header(name), [load(&term_list(*system)).unwrap()]);
        let (message, bytes) = (signed(), file("aggregate", &system.to_string()));
        let check = || verify(&list, &tables, &message, &bytes, Need::AtLeast(1)).unwrap();
        let setting = Setting::default()
            .with_text("verifier", "reference")
            .with("n", list.keys())
            .with("t", check().len());
        Row::exact("moraine-two-layer", &setting, "verify-bytes", bytes.len(), "B").print();
        Row::time("moraine-two-layer", &setting, "verify-time", check).print();
    }
}
