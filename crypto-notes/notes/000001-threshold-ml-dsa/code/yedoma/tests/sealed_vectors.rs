//! Keys, transcripts and signatures of the sealed form on fixed seeds.
mod common;

use common::World;
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

#[test]
fn runs() {
    let head = "Sealed set-ups, key generations and runs, with AES, the build 06...06 and the context ctx: inputs, and digests of\n\
                pk, signatures and all messages. The coordinator's choices are those of the crate. The last lines are those of an\n\
                import on a dealt set-up, under the keys 05...05 of the dealer and 09...09 of the owner (32 bytes each).";
    let mut v = Vectors::open(format!("{}/vectors/sealed.txt", env!("CARGO_MANIFEST_DIR")), head);
    let named = Profile { n: 5, m: 4, t: 3, ..Profile::least(1) };
    let free = Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) };
    let all =
        [Profile::least(1), Profile::least(4), named, free, Profile::packed(1)].map(|p| p.under(Seals::All));
    for p in all.into_iter().chain([Profile::packed(2).under(Seals::Lean)]) {
        let (seeds, name) = (Seeds::Fixed("vectors/sealed"), harness::hex(&p.encode()));
        let mut m = Meter::new(p.n).with_transcript();
        let mut world = World::generated(&mut m, &p, Long::Aes, seeds).unwrap();
        v.digest(&format!("{name} pk"), &world.pk());
        v.digest(&format!("{name} signature"), &world.sign(&mut m, b"ctx", b"m", 3).unwrap());
        for j in 0..p.n {
            v.bytes(&format!("{name} lasting key of holder {j}"), &seeds.get::<32>("lasting", j, 0));
            for what in ["kem", "set-up", "keygen"] {
                v.bytes(&format!("{name} {what} bytes of holder {j}"), &seeds.get::<64>(what, j, 0));
            }
            for b in 0..world.batches {
                v.bytes(&format!("{name} bytes of holder {j} for batch {b}"), &seeds.get::<64>("salt", j, b));
            }
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    let (p, seeds, mut m) = (all[0], Seeds::Fixed("vectors/sealed"), Meter::new(3).with_transcript());
    let mut world = World::dealt(&p, Long::Aes, seeds);
    v.bytes("import: seed of the key", &seeds.get::<32>("key", 0, 0));
    v.bytes("import: fresh bytes of the deal", &seeds.get::<64>("set-up", 0, 0));
    v.bytes("import: fresh bytes of the split", &seeds.get::<64>("split", 0, 0));
    v.digest("import: signature", &world.sign(&mut m, b"ctx", b"m", 3).unwrap());
    for (j, b) in (0..3).flat_map(|j| (0..world.batches).map(move |b| (j, b))) {
        v.bytes(&format!("import: bytes of holder {j} for batch {b}"), &seeds.get::<64>("salt", j, b));
    }
    v.bytes("import: transcript", &m.transcript());
    v.finish();
}
