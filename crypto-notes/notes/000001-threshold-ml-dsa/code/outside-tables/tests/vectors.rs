//! Keys, signatures and the hashes of all messages on fixed seeds.
mod common;

use common::World;
use harness::{Meter, Vectors, seed::Seeds};
use outside_tables::coordinator::Schedule;
use outside_tables::profile::Profile;
use seed_engine::keys::Long;

#[test]
fn signatures() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"),
        "Runs. Long values are digests.",
    );
    for (m, h, n, t, long, width) in
        [(3, 1, 3, 2, Long::Keccak, 1), (4, 1, 4, 3, Long::Aes, 0), (7, 2, 5, 5, Long::Aes, 2)]
    {
        let (p, mut meter) = (Profile::row(m, h, n, t).unwrap(), Meter::new(m + n).with_transcript());
        let mut w = World::made(&mut meter, &p, long, Seeds::Fixed("vectors")).small(5);
        w.short = width == 1;
        w.coordinator.reschedule(Schedule { width, early: width == 0, length: 4, least: 1 }).unwrap();
        let name = format!("{t} of {n} on {m}");
        v.bytes(&format!("{name} record"), w.record.name());
        for i in 0..2 {
            let sig = w.sign(&mut meter, w.signers(i), b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &meter.transcript());
    }
    v.finish();
}
