//! Keys, signatures and the hashes of all messages of the sealed form on fixed seeds.
mod common;

use common::World;
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::keys::Long;
use serac::profile::Profile;

#[test]
fn sealed() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/sealed.txt");
    let (mut v, seeds) =
        (Vectors::open(path, "The sealed form. Long values are digests."), Seeds::Fixed("vectors"));
    for (t, n, f, stages, long) in
        [(3, 4, 1, 2, Long::Aes), (5, 5, 2, 3, Long::Keccak), (2, 3, 1, 1, Long::Aes)]
    {
        let (p, mut m) = (Profile::row(t, n, f, stages).unwrap().sealed(), Meter::new(n).with_transcript());
        let mut w = World::generated(&mut m, &p, long, seeds).unwrap();
        let sig = w.sign(&mut m, b"context", b"message", [3, 4, 8]).unwrap();
        v.bytes(&format!("{t} of {n} kid"), &w.parties[0].group().kid);
        v.bytes(&format!("{t} of {n} transcript"), &m.transcript());
        v.digest(&format!("{t} of {n} signature"), &sig);
    }
    v.finish();
}
