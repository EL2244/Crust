//! Keys, transcripts and signatures on fixed seeds.
#[allow(dead_code)]
mod common;

use common::World;
use harness::{Meter, Vectors, seed::Seeds};
use nunatak_cores::import;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

fn path(name: &str) -> String {
    format!("{}/vectors/{name}", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn keys() {
    let mut v =
        Vectors::open(path("keys.txt"), "A dealt key and a generated key at 2 of 3. Shares are digests.");
    let (p, seeds) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), Seeds::Fixed("vectors/keys"));
    let (terms, mut m) = (common::terms(&p, Long::Aes), Meter::new(3).with_transcript());
    let (keys, record) = common::keys::set_up(&mut m, &terms, seeds).unwrap();
    let dealt =
        common::deal::deal(&p, (&keys, &record), &seeds.get("key", 0, 0), &seeds.get("split", 0, 0)).unwrap();
    let made = common::keys::generate(&mut m, &p, (&keys, &record), seeds, 0).unwrap();
    dealt.iter().for_each(|s| v.bytes(&format!("handed {}", s.me()), &import::handed(s)[..]));
    v.bytes("owner's key 01...01", &import::keep(&[1; 32]));
    v.bytes("key of links 01...01", &import::keep_link(&[1; 32]));
    for (name, shares) in [("dealt", dealt), ("generated", made)] {
        v.bytes(&format!("{name} group"), &shares[0].group().encode());
        shares.iter().for_each(|s| v.digest(&format!("{name} share {}", s.me()), &s.encode()));
    }
    v.bytes("transcript", &m.transcript());
    v.finish();
}

#[test]
fn rows() {
    let mut v =
        Vectors::open(path("rows.txt"), "Each row: digits and masks, then ranges and centres by line.");
    let mut rows = Vec::new();
    for form in [Form::Exact, Form::Coarse] {
        rows.extend(
            [1, 2, 3, 4, 6, 8].map(|f| (String::new(), Profile::row(form, f, 2 * f + 1, 3).unwrap())),
        );
    }
    for (form, f) in [Form::Exact, Form::Coarse].map(|form| [2, 3, 4, 8].map(|f| (form, f))).concat() {
        let p = Profile::packed(form, f, 3).unwrap();
        rows.extend([0, f].map(|a| (format!(" on slots, {a} approve"), p.approved_by(a).unwrap())));
    }
    for (more, p) in rows {
        let (form, f) = (p.form, format!("{}{more}", p.f));
        let digits = [p.nonce_digits, p.block_digits, p.middle, p.cell_bits];
        v.text(&format!("{form:?} f {f}"), &format!("{digits:?} {:?} {:?}", p.masks, p.release_bits()));
        if p.slots > 1 {
            v.text(&format!("{form:?} f {f} slots"), &format!("{:?} {}", p.words(), p.first_dealer(0)));
        }
        let (matrix, complements) = p.chain().matrix();
        for (i, r) in p.ranges().iter().enumerate() {
            let centres = if form == Form::Exact { r.centres } else { (0, 0) };
            let line = format!("{:?} {} {:?} {:?} {centres:?}", matrix[i], complements[i], r.nonce, r.block);
            v.text(&format!("{form:?} f {f} line {i}"), &line);
        }
    }
    v.finish();
}

#[test]
fn runs() {
    let head = "Runs in batches of three attempts: the public key, signatures and all messages. Keys are dealt, and on slots\nmade inside the transcript.";
    let mut v = Vectors::open(path("runs.txt"), head);
    let rows = [
        (Form::Exact, 1, 3, 3, Long::Aes),
        (Form::Coarse, 1, 4, 6, Long::Keccak),
        (Form::Exact, 2, 5, 1, Long::Keccak),
        (Form::Coarse, 4, 9, 3, Long::Aes),
        (Form::Exact, 6, 13, 3, Long::Aes),
    ];
    for (form, f, n, stages, long) in rows {
        let name = format!("{form:?} f {f} n {n} stages {stages} {long:?}");
        let mut world =
            World::dealt(&Profile::row(form, f, n, stages).unwrap(), long, Seeds::Fixed("vectors"));
        let mut m = Meter::new(n).with_transcript();
        v.digest(&format!("{name} pk"), &world.pk());
        for i in 0..if f < 4 { 2 } else { 1 } {
            v.digest(&format!("{name} signature {i}"), &world.sign(&mut m, b"ctx", &[i], 3).unwrap());
        }
        v.text(&format!("{name} batches"), &world.batches.to_string());
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    for (form, f, approvers) in [(Form::Exact, 3, 0), (Form::Coarse, 4, 0), (Form::Coarse, 3, 3)] {
        let p = Profile::packed(form, f, 3).unwrap().approved_by(approvers).unwrap();
        let (name, mut m) =
            (format!("{form:?} f {f} on slots, {approvers} approve"), Meter::new(p.n).with_transcript());
        let mut world = World::generated(&mut m, &p, Long::Aes, Seeds::Fixed("vectors")).unwrap();
        world.take_turn(1);
        v.digest(&format!("{name} pk"), &world.pk());
        v.digest(&format!("{name} signature"), &world.sign(&mut m, b"ctx", b"m", 3).unwrap());
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[cfg(feature = "sealed")]
#[test]
fn sealed() {
    use common::sealed::BUILD;
    use nunatak_cores::key::Share;
    use seed_engine::sealed::load;
    let row = |form, f| Profile::row(form, f, 2 * f + 1, 3).unwrap().with_seals();
    let head = "The sealed form on keys from a set-up and a key generation inside the transcript, under the build 08...08,\nin batches of three attempts. All values but the transcripts are digests.";
    let mut v = Vectors::open(format!("{}/vectors/sealed.txt", env!("CARGO_MANIFEST_DIR")), head);
    let slots = Profile::packed(Form::Coarse, 2, 3).unwrap().with_seals();
    for p in [row(Form::Exact, 1), row(Form::Coarse, 2), slots] {
        let (name, seeds) = (format!("{:?} f {} n {}", p.form, p.f, p.n), Seeds::Fixed("vectors"));
        let mut m = Meter::new(p.n).with_transcript();
        let (keys, record) =
            common::keys::set_up_as(&mut m, &common::terms(&p, Long::Aes), seeds, true).unwrap();
        let (shares, keys) = common::sealed::generate(&mut m, &p, (keys, &record), seeds).unwrap();
        v.digest(&format!("{name} keys 0"), &keys[0].encode());
        v.digest(&format!("{name} share 0"), &shares[0].encode());
        let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
        let mut w = World::of(
            stored,
            keys.iter()
                .map(|k| load(&k.encode(), &mut seed_engine::sealed::Process::new(&BUILD)).unwrap())
                .collect(),
            seeds,
        );
        v.digest(&format!("{name} signature"), &w.sign(&mut m, b"ctx", b"m", 3).unwrap());
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}
