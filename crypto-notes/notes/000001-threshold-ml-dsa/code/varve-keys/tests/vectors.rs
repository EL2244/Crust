//! Values of one fixed run.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use varve::{Plan, open::packed};
use varve_keys::key;

#[test]
fn vectors() {
    let head = "A run of four parties with the keyed views 2 and 4, on the seeds of the label vectors.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/run.txt"), head);
    let world = World::new(
        4,
        Plan { views: 4, spare: 0, first: 2, every: 2, count: 2, timely: true },
        Seeds::Fixed("vectors"),
    );
    let (table, carries) = prepare(&world, &[]);
    let mut meter = Meter::new(4).with_transcript();
    let (keys, _, _) = keys(&mut meter, &world, &table, carries, &mut Calm).unwrap();
    v.bytes("transcript", &meter.transcript());
    v.bytes("run", &table.head.run);
    v.bytes("root", &keys.root());
    v.bytes("leaf of view 4", &key::leaf(&keys.keys[1]));
    let key = keys.keys[1].as_ref().unwrap();
    let sealed = key.seal(&world.setup, b"label", &[7; 32], 3, &[1; 32]).unwrap();
    v.bytes("sealed", &sealed);
    let released = key.released(&value(&world, &table, 4, &[1, 2, 4])).unwrap();
    v.bytes("released", &packed(&released));
    let opened = key.open(&released).unwrap();
    v.digest("decapsulation key", &opened.dk);
    v.bytes("message", &opened.unseal(b"label", &sealed).unwrap());
    v.finish();
}
