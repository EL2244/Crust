//! Keys, signatures and the hashes of all messages on fixed seeds.
mod common;

use common::World;
use frazil_large::profile::Profile;
use harness::{Meter, Vectors, seed::Seeds};

#[test]
fn signatures() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"),
        "Runs. Long values are digests.",
    );
    for made in [true, false] {
        let p = if made { Profile::row(5, 7, 2).unwrap() } else { Profile::row(5, 7, 2).unwrap().chained() };
        let (mut m, seeds) = (Meter::new(7).with_transcript(), Seeds::Fixed("vectors"));
        let mut w = if made { World::made(&mut m, &p, seeds) } else { World::dealt(&mut m, &p, seeds) }
            .small(if made { 8 } else { 4 }, 8);
        let name =
            if made { "generated key, deep circuits" } else { "dealt key, short circuits, fold 2, chains" };
        w.short = !made;
        w.coordinator.reschedule(if made { 1 } else { 3 }, 1).unwrap();
        v.bytes(&format!("{name} kid"), w.parties[0].group().kid());
        for i in 0..2 {
            let sig = w.sign(&mut m, &w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    let (p, mut m) = (Profile::row(9, 13, 4).unwrap().on_groups(), Meter::new(13).with_transcript());
    let mut w = World::dealt(&mut m, &p, Seeds::Fixed("vectors")).small(12, 12);
    v.digest("keys of three signature", &w.sign(&mut m, &w.signers(3), b"context", b"message").unwrap());
    v.bytes("keys of three transcript", &m.transcript());
    let (p, mut m) = (Profile::row(5, 7, 2).unwrap().with_absent(), Meter::new(7).with_transcript());
    let mut w = World::made(&mut m, &p, Seeds::Fixed("vectors")).small(4, 8);
    w.seat(&[0, 2, 3, 4, 6]);
    v.digest("absent holders signature", &w.sign(&mut m, &[0, 2, 3, 4, 6], b"context", b"message").unwrap());
    v.bytes("absent holders transcript", &m.transcript());
    v.finish();
}
