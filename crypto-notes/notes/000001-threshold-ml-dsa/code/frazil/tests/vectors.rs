//! Keys, signatures and the hashes of all messages on fixed seeds.
mod common;

use common::World;
use frazil::profile::{Form, Profile};
use harness::{Meter, Vectors, seed::Seeds};
use seed_engine::keys::Long;

#[test]
fn signatures() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"),
        "Runs. Long values are digests.",
    );
    for (form, t, n, f, long, short) in [
        (Form::Three, 3, 4, 1, Long::Aes, false),
        (Form::Three, 3, 3, 1, Long::Keccak, true),
        (Form::Two, 5, 7, 2, Long::Keccak, false),
        (Form::Two, 3, 3, 1, Long::Aes, true),
    ] {
        let (p, mut m) = (Profile::row(form, t, n, f).unwrap(), Meter::new(n).with_transcript());
        let mut w = World::made(&mut m, &p, long, Seeds::Fixed("vectors")).small(5);
        w.short = short;
        let name = format!("{form:?} {t} of {n}");
        v.bytes(&format!("{name} kid"), &w.parties[0].group().kid);
        for i in 0..2 {
            let sig = w.sign(&mut m, w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
fn signatures_on_coverings() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/coverings.txt"),
        "Runs on coverings. Long values are digests.",
    );
    for (form, t, n, d) in
        [(Form::Two, 5, 6, 2), (Form::Three, 7, 9, 3), (Form::Three, 5, 9, 3), (Form::Two, 5, 9, 3)]
    {
        let (p, mut m) = (Profile::row(form, t, n, d).unwrap(), Meter::new(n).with_transcript());
        let mut w = World::with_no_dealer(&mut m, &p, Long::Aes, Seeds::Fixed("vectors")).small(4);
        w.short = true;
        let name = format!("{form:?} {t} of {n}");
        v.digest(
            &format!("{name} signature"),
            &w.sign(&mut m, w.signers(1), b"context", b"message").unwrap(),
        );
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
#[cfg(feature = "sealed")]
fn sealed_keys() {
    use frazil::sealed::Guards::{All, Signers};
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/sealed.txt"),
        "Runs of the sealed form. Long values are digests.",
    );
    for (form, t, n, f, long, short, guards) in [
        (Form::Three, 3, 4, 1, Long::Aes, false, All),
        (Form::Three, 3, 3, 1, Long::Keccak, true, All),
        (Form::Two, 5, 7, 2, Long::Keccak, true, Signers(0)),
        (Form::Two, 3, 3, 1, Long::Aes, true, All),
        (Form::Three, 3, 4, 1, Long::Aes, true, Signers(0)),
    ] {
        let (p, mut m) = (Profile::row(form, t, n, f).unwrap(), Meter::new(n).with_transcript());
        // The last run takes its approvals late.
        let p = p.with_late_approval(n == 4 && short);
        let mut w =
            World::with_no_dealer(&mut m, &p.with_guards(guards), long, Seeds::Fixed("vectors")).small(5);
        w.short = short;
        let name = format!("{form:?} {t} of {n} {}", if guards == All { "all" } else { "named" });
        v.bytes(&format!("{name} kid"), &w.parties[0].group().kid);
        for i in 0..2 {
            let sig = w.sign(&mut m, w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
#[cfg(feature = "levers")]
fn levers() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/levers.txt"),
        "Runs with levers. The second signature sends the index first if it may. Long values are digests.",
    );
    for (form, t, n, f, long, short, levers) in [
        (Form::Three, 3, 4, 1, Long::Aes, false, 31),
        (Form::Two, 3, 3, 1, Long::Keccak, false, 31),
        (Form::Three, 3, 3, 1, Long::Aes, false, 5),
        (Form::Two, 3, 4, 1, Long::Aes, false, 4),
        (Form::Three, 5, 7, 2, Long::Keccak, false, 27),
        (Form::Two, 5, 7, 2, Long::Aes, false, 1),
        (Form::Three, 5, 5, 2, Long::Aes, true, 27),
        (Form::Two, 3, 4, 1, Long::Aes, true, 9),
    ] {
        let p = Profile::row(form, t, n, f).unwrap().with_levers(levers);
        let mut m = Meter::new(n).with_transcript();
        let mut w = World::made(&mut m, &p, long, Seeds::Fixed("vectors")).small(3);
        (w.short, w.last) = (short, 24);
        let name = format!("{form:?} {t} of {n} levers {levers}");
        for i in 0..2 {
            assert_eq!(w.coordinator.index_first(i == 1).is_ok(), levers >= 16);
            let sig = w.sign(&mut m, w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
#[cfg(feature = "whitened")]
fn whitened_streams() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/whitened.txt"),
        "Runs on whitened streams. Long values are digests.",
    );
    for (form, t, n, f) in
        [(Form::Three, 3, 4, 1), (Form::Two, 5, 7, 2), (Form::Two, 3, 3, 1), (Form::Three, 5, 9, 3)]
    {
        let (p, mut m) = (Profile::row(form, t, n, f).unwrap(), Meter::new(n).with_transcript());
        let mut w = World::with_no_dealer(&mut m, &p, Long::Whitened, Seeds::Fixed("vectors")).small(5);
        w.short = n > 4;
        let name = format!("{form:?} {t} of {n}");
        for i in 0..2 {
            let sig = w.sign(&mut m, w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
fn late_approval() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/late.txt"),
        "Runs with late approval. Long values are digests.",
    );
    for (form, t, n, f, long) in [(Form::Three, 3, 4, 1, Long::Aes), (Form::Two, 3, 3, 1, Long::Keccak)] {
        let (p, mut m) = (Profile::row(form, t, n, f).unwrap(), Meter::new(n).with_transcript());
        let mut w = World::made(&mut m, &p.with_late_approval(true), long, Seeds::Fixed("vectors")).small(5);
        w.short = true;
        let name = format!("{form:?} {t} of {n}");
        v.bytes(&format!("{name} kid"), &w.parties[0].group().kid);
        for i in 0..2 {
            let sig = w.sign(&mut m, w.signers(i), b"context", b"message").unwrap();
            v.digest(&format!("{name} signature {i}"), &sig);
        }
        v.bytes(&format!("{name} transcript"), &m.transcript());
    }
    v.finish();
}
