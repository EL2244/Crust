//! Keys, signatures and the hashes of all messages on fixed seeds.
mod common;

use common::{World, keys};
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::keys::Long;
use serac::profile::Profile;

#[test]
fn signatures() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"),
        "Runs. Long values are digests.",
    );
    for (t, n, f, stages, long) in
        [(3, 4, 1, 2, Long::Aes), (7, 10, 3, 3, Long::Keccak), (2, 3, 1, 1, Long::Aes)]
    {
        let p = Profile::row(t, n, f, stages).unwrap();
        let (mut w, mut m) =
            (World::dealt(&p, long, Seeds::Fixed("vectors")), Meter::new(n).with_transcript());
        let sig = w.sign(&mut m, b"context", b"message", [3, 4, 8]).unwrap();
        v.bytes(&format!("{t} of {n} kid"), &w.parties[0].group().kid);
        v.bytes(&format!("{t} of {n} transcript"), &m.transcript());
        v.digest(&format!("{t} of {n} signature"), &sig);
    }
    v.finish();
}

#[test]
fn keys() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/keys.txt");
    let (mut v, seeds) = (Vectors::open(path, "Keys. Long values are digests."), Seeds::Fixed("vectors"));
    for (t, n, f, long) in [(2, 3, 1, Long::Aes), (3, 5, 2, Long::Keccak), (7, 10, 3, Long::Aes)] {
        let (p, mut m) = (Profile::row(t, n, f, 2).unwrap(), Meter::new(n).with_transcript());
        let set_up = keys::set_up(&p, long, seeds);
        let made = keys::generate(&mut m, &p, (&set_up, &keys::Record::dealt(n)), seeds).unwrap();
        v.bytes(&format!("{t} of {n} kid"), &made[0].group().kid);
        v.bytes(&format!("{t} of {n} transcript"), &m.transcript());
        v.digest(&format!("{t} of {n} generated share 1"), &made[1].encode());
        let dealt = keys::dealt(&p, &set_up, seeds).remove(1);
        v.digest(&format!("{t} of {n} dealt share 1"), &dealt.encode());
        v.bytes(&format!("{t} of {n} handed 1"), &serac::dealer::handed(&dealt)[..]);
    }
    v.finish();
}
