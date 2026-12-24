//! The objects and tables that the verifier publishes come from these provers. With WRITE_VECTORS=1 the tests write
//! the objects and their rows.
include!("kit/name.rs");
mod kit;

use flat_verify::Serial;
use harness::seed::Seeds;
use harness::vectors::{Vectors, digest};
use kit::*;

/// Makes a set's objects again. They must equal the published ones, unless the files are being written.
fn remake(set: Published) {
    let (form, name, n, s) = set;
    let v = Signed { keys: listed(n), ..Signed::new(Seeds::Fixed("vectors"), s, n, b"a block") };
    let setup = Setup::new(form, &v.keys);
    let object = setup.aggregate(&v).unwrap();
    let forged = if n == 12 { cheats::forged(&setup, &v) } else { vec![] };
    if !std::env::var("WRITE_VECTORS").is_ok_and(|v| v == "1") {
        let stored = published(set);
        assert!(stored.object == object, "{name}");
        assert!(
            stored.forged.iter().map(|f| (&f.0[..], &f.1)).eq(forged.iter().map(|f| (f.0, &f.1))),
            "{name}"
        );
        return;
    }
    let folder = env!("CARGO_PKG_NAME").replace("aggregate-flat-prove", "flat-verify");
    let folder = format!("{}/../{folder}", env!("CARGO_MANIFEST_DIR"));
    let head = "The digest of an accepted object in ../data, then changes of one bit and forged objects, each with\nits verdicts in two orders of checks.";
    let mut out = Vectors::open(format!("{folder}/vectors/{name}.txt"), head);
    let check = |x: &[u8]| {
        [setup.check(&v.message, x, &Serial), setup.check(&v.message, x, &Backwards)].map(Result::unwrap_err)
    };
    out.digest("keys digest", v.keys.as_flattened());
    out.bytes("message", &v.message);
    if let Some((id, header)) = setup.header() {
        out.bytes("id", &id);
        out.bytes("header", &header)
    }
    out.digest("object", &object);
    std::fs::write(format!("{folder}/data/{name}.dat"), &object).unwrap();
    if n == 64 {
        for (at, mask, verdict) in changes(check, &object, 1, nonce_bytes(form, n, s)) {
            out.text(&format!("xor {at} {mask}"), &verdict)
        }
    }
    for (cheat, x) in forged {
        let [first, back] = check(&x);
        out.text(&format!("forged {cheat}"), &format!("{} {first:?}, {back:?}", harness::hex(&digest(&x))));
        std::fs::write(format!("{folder}/data/{name}-{cheat}.dat"), x).unwrap()
    }
    out.finish()
}
#[test]
fn the_published_objects_are_made_again() {
    SETS.into_iter().filter(|set| set.2 == 64).for_each(remake)
}
#[test]
#[cfg_attr(not(target_feature = "avx512f"), ignore = "takes minutes without vector instructions")]
fn the_forged_and_the_larger_objects_are_made_again() {
    SETS.into_iter().filter(|set| set.2 != 64).for_each(remake)
}
#[test]
fn the_tables_come_from_the_circuit() {
    let [terms, constants] = flat_prove::tables::slot_tables();
    assert!(terms == include_bytes!("../../flat-verify/tables/slot-terms.dat"));
    assert!(constants == include_bytes!("../../flat-verify/tables/slot-constants.dat"));
}
