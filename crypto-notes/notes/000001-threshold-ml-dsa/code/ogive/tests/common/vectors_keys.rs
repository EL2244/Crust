//! Vectors of key generation: whole runs on fixed seeds.
use super::keys::keygen;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use ogive::Form::{Pairs, Slots, Three};

pub fn check() {
    let head = "Key generation. Seeds and fresh bytes are those of harness::seed under the label vectors.\n\
                Long values are SHAKE256 digests of 32 bytes.";
    let mut v = Vectors::open(format!("{}/vectors/keys.txt", env!("CARGO_MANIFEST_DIR")), head);
    for (form, row, t, n, team) in
        [(Three, 1, 2, 3, 0), (Three, 12, 3, 5, 0), (Pairs, 13, 3, 4, 3), (Slots, 16, 4, 5, 0b01101)]
    {
        let mut meter = Meter::new(n).with_transcript();
        let w = keygen(&mut meter, form, row, t, n, team, Seeds::Fixed("vectors")).unwrap();
        v.text(&format!("case {row}"), &format!("{form:?} row {row} t {t} n {n} team {team}"));
        v.bytes(&format!("seeds {row}"), &w.seeds.concat());
        v.digest(&format!("description {row}"), &w.description);
        v.bytes(&format!("messages {row}"), &meter.transcript());
        v.digest(&format!("data {row}"), &w.data);
        v.bytes(&format!("gid {row}"), w.group.gid());
        v.digest(&format!("key {row}"), w.group.public_key());
    }
    v.finish();
}
