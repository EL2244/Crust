//! Keys, transcripts and signatures on fixed seeds.
mod common;

use common::World;
use common::keys::Record;
use harness::meter::Phase;
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::keys::Long;
use yedoma::import::{handed, keep};
use yedoma::party::START;
use yedoma::profile::Profile;

fn path(name: &str) -> String {
    format!("{}/vectors/{name}", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn keys() {
    let head = "Imported and generated keys on set-ups that ran, with AES and the key 09...09 (32 bytes) of the owner: inputs, groups, and\n\
                digests of stored shares and of all messages. The digest of the holders is that of their ML-KEM keys.";
    let mut v = Vectors::open(path("keys.txt"), head);
    for p in [Profile::least(1), Profile::packed(1), Profile::least(4)] {
        let (seeds, name) = (Seeds::Fixed("vectors/keys"), harness::hex(&p.encode()));
        let (terms, mut m) = (common::terms(&p, Long::Aes), Meter::new(p.n).with_transcript());
        v.bytes(&format!("{name} seed of the imported key"), &seeds.get::<32>("key", 0, 0));
        v.bytes(&format!("{name} fresh bytes of the split"), &seeds.get::<64>("split", 0, 0));
        for (what, j) in ["kem", "set-up", "keygen"].iter().flat_map(|w| (0..p.n).map(move |j| (w, j))) {
            v.bytes(&format!("{name} {what} bytes of holder {j}"), &seeds.get::<64>(what, j, 0));
        }
        let keys = common::keys::set_up(&mut m, &terms, seeds).unwrap();
        let kept = keep(&common::stock_key(&seeds.get("key", 0, 0)).1);
        v.bytes(&format!("{name} digest of the owner's key"), &kept[kept.len() - 64..]);
        let own = (&keys[..], &Record::run(p.n, seeds));
        let dealt = common::deal(&p, own, &seeds.get("key", 0, 0), &seeds.get("split", 0, 0)).unwrap();
        dealt
            .iter()
            .for_each(|s| v.bytes(&format!("{name} digest beside report {}", s.me()), &handed(s)[..]));
        let made = common::keys::generate(&mut m, &p, own, seeds, 0).unwrap();
        for (how, shares) in [("imported", dealt), ("generated", made)] {
            v.bytes(&format!("{name} {how} group"), &shares[0].group().encode());
            shares.iter().for_each(|s| v.digest(&format!("{name} {how} share {}", s.me()), &s.encode()));
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
fn runs() {
    let head = "Runs on imported keys and dealt set-ups, under the keys 05...05 of the dealer and 09...09 of the owner (32 bytes each) and the context ctx. The seeds, the\n\
                coordinator's choices in turn (lists of dropped names, requests with their salts, and Starts), and digests of pk, signatures and all messages.";
    let mut v = Vectors::open(path("runs.txt"), head);
    let named = Profile { n: 5, m: 4, t: 3, approval: true, ..Profile::least(1) };
    let free = Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) };
    for (p, at_once, ahead, long) in [
        (Profile::least(1), 1, false, Long::Aes),
        (Profile::least(2), 3, false, Long::Keccak),
        (Profile::least(3), 1, true, Long::Aes),
        (Profile::least(4), 1, false, Long::Aes),
        (Profile::least(7), 1, false, Long::Aes),
        (named, 1, false, Long::Keccak),
        (free, 2, false, Long::Aes),
        (Profile::packed(2), 1, false, Long::Aes),
        (Profile::packed(4), 2, true, Long::Aes),
    ] {
        let name = format!("{} at once {at_once} ahead {ahead} {long:?}", harness::hex(&p.encode()));
        let (mut world, mut m) =
            (World::dealt(&p, long, Seeds::Fixed("vectors")), Meter::new(p.n).with_transcript());
        (world.coordinator.at_once, world.coordinator.ahead) = (at_once, ahead);
        let (seeds, (choices, chosen)) = (Seeds::Fixed("vectors"), std::sync::mpsc::channel());
        v.bytes(&format!("{name} seed of the key"), &seeds.get::<32>("key", 0, 0));
        v.bytes(&format!("{name} fresh bytes of the split"), &seeds.get::<64>("split", 0, 0));
        v.bytes(&format!("{name} seed of the set-up"), &seeds.get::<64>("set-up", 0, 0));
        (0..p.n)
            .for_each(|j| v.bytes(&format!("{name} kem bytes of holder {j}"), &seeds.get::<64>("kem", j, 0)));
        v.digest(&format!("{name} pk"), &world.pk());
        m.tamper(move |hop, b| {
            let what = match (hop.phase, hop.step) {
                (Phase::Offline, 0) if !b.is_empty() => "names to drop",
                (Phase::Offline, 1) if hop.party == 0 => "request",
                (Phase::Online, _) if hop.party == 0 && b.first() == Some(&START) => "Start",
                _ => "",
            };
            if !hop.from_party && !what.is_empty() {
                choices.send((format!("{what}, to {}", hop.party), b.clone())).unwrap();
            }
            Some(b)
        });
        for i in 0..if p.f < 7 { 2 } else { 1 } {
            let signature = world.sign(&mut m, b"ctx", &[i], 3).unwrap();
            for (k, (what, b)) in chosen.try_iter().enumerate() {
                v.bytes(&format!("{name} message {i}, choice {k}, {what}"), &b);
            }
            v.digest(&format!("{name} signature {i}"), &signature);
        }
        v.text(&format!("{name} batches"), &world.batches.to_string());
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}
