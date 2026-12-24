//! The size of a published object, and the time of its check on one thread. The prover's crate has the other cells.
include!("../tests/kit/name.rs");
#[path = "../tests/kit/mod.rs"]
mod kit;

use flat_verify::Serial;
use harness::{Row, Setting};
use kit::*;

fn main() {
    let (_, name, id) = FORMS[0];
    let v = published(SETS[0]);
    let setting = Setting::default().with("signers", v.signers.len()).with("keys", v.keys.len());
    let setting = setting.with("category", CATEGORY).with_text("form", name).with_text("input", "vector");
    Row::exact(id, &setting, "verify-bytes", v.object.len(), "B").print();
    Row::time(id, &setting, "verify-time", || v.verifier.check(&v.message, &v.object, &Serial).unwrap())
        .print();
}
