//! Names, digests and transcripts of batches on fixed seeds.
mod common;
mod steps;

use common::dots::{Dots, SHAPES, WIDE};
use common::programs::{Adder, Exact, Products, Spread, all, spare};
use common::rings::{Primes, Rings, flat};
use common::short::Short;
use common::signer::{Attempt, SETTINGS, metered};
use common::ties::Ties;
use common::{Play, dealt, generated, honest, parties, terms};
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use seed_engine::draw::outside;
use seed_engine::keys::{Long, Origin, Terms};
use seed_engine::program::{Family, Parties, Program, Ring};
use seed_engine::wire;

#[test]
fn batches() {
    let head = "Batches of the programs in tests/common on dealt keys, two set-ups and draws outside a batch. The rows on three slots run the\nsecond set-up and a batch on its keys. A transcript is the harness's digest of all messages.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/batches.txt"), head);
    let unfolded = Parties { folds: false, ..parties(1, 4, 5) };
    let cells = [
        (3, 1, Long::Aes, parties(1, 3, 3)),
        (5, 1, Long::Keccak, unfolded),
        (7, 2, Long::Keccak, parties(2, 6, 7)),
        (17, 2, Long::Aes, parties(2, 5, 5)),
    ];
    for (n, f, long, parties) in cells {
        let (terms, seeds) = (Terms { long, ..terms(n, f) }, Seeds::Fixed("vectors"));
        let keys = dealt(&terms, seeds);
        v.bytes(&format!("{n} holders, set-up"), &keys[0].name);
        let programs: [(&str, Box<dyn Play>); 3] = [
            ("products", Box::new(Products::new(&terms, parties, 70_000, 2).unwrap())),
            ("adder", Box::new(Adder::new(&terms, parties, 300).unwrap())),
            ("sums", Box::new(Exact::new(&terms, parties, 1100).unwrap())),
        ];
        for (number, (name, program)) in programs.iter().enumerate() {
            let mut m = Meter::new(n).with_transcript();
            let end = honest(&mut m, &keys, &**program, seeds, number as u64).unwrap();
            v.bytes(&format!("{n} holders, {name}, rid"), &end.run(0).rid());
            v.text(&format!("{n} holders, {name}, rounds"), &program.plan().rounds().to_string());
            v.bytes(&format!("{n} holders, {name}, last digest"), &end.relay.digest());
            v.bytes(&format!("{n} holders, {name}, transcript"), &m.transcript());
        }
    }
    let mut m = Meter::new(5).with_transcript();
    let keys = generated(&mut m, &terms(5, 2), Seeds::Fixed("vectors"));
    v.bytes("set-up of 5 holders, transcript", &m.transcript());
    v.digest("set-up of 5 holders, store of holder 2", &keys[2].encode());
    let (mut m, p, seeds) =
        (Meter::new(7).with_transcript(), Spread::new(&spare(2), 300), Seeds::Fixed("vectors"));
    v.digest("three slots, dealt store of holder 2", &dealt(&p.terms, seeds)[2].encode());
    v.bytes("three slots, receipt of holder 2", &dealt(&p.terms, seeds)[2].receipt().unwrap()[..]);
    v.bytes("origin of the key 1, 2, 3", &Origin::of(&[1, 2, 3]).encode());
    let keys = generated(&mut m, &p.terms, seeds);
    let p = Spread::new(&keys[0].terms, 300);
    v.digest("three slots, store of holder 2", &keys[2].encode());
    v.bytes("three slots, last digest", &honest(&mut m, &keys, &p, seeds, 0).unwrap().relay.digest());
    v.bytes("three slots, transcript", &m.transcript());
    let folded =
        [(terms(3, 1), parties(1, 3, 3)), (terms(5, 2), parties(2, 5, 5)), (terms(16, 1), parties(1, 3, 4))];
    for (terms, parties) in folded.into_iter().chain([flat(4, 1, 1), flat(7, 2, 3), flat(15, 1, 2)]) {
        for (wide, long) in [(17, Long::Aes), (41, Long::Keccak)] {
            let (terms, mut m) = (Terms { long, ..terms }, Meter::new(terms.n).with_transcript());
            let p = Rings::new(&terms, parties, wide == 41);
            let end = honest(&mut m, &dealt(&terms, seeds), &p, seeds, 0).unwrap();
            let name = format!("{} holders, {} slots, rings of {wide} bits", terms.n, terms.slots);
            v.text(&format!("{name}, rounds"), &p.plan.rounds().to_string());
            v.bytes(&format!("{name}, last digest"), &end.relay.digest());
            v.bytes(&format!("{name}, transcript"), &m.transcript());
        }
    }
    for (long, count) in [(Long::Aes, 2), (Long::Keccak, 2), (Long::Aes, 70_000), (Long::Keccak, 70_000)] {
        let terms = Terms { long, ..spare(2) };
        let (mut p, mut bytes) = (Program::new(&terms, all(&terms)), Vec::new());
        let (blinds, key) = (p.source_in_all_slots(2), p.source(Family::Known(1, 0), Ring::P, count));
        let (f, up, down) = (p.source(Family::All, Ring::F, 2), p.source_up(count), p.source_down(count));
        let drawn = outside(&dealt(&terms, seeds)[1], &p.outside().unwrap(), &[5; 64]);
        blinds.iter().flat_map(|&w| drawn.k(w)).for_each(|x| x.encode(&mut bytes));
        drawn.f(f).iter().for_each(|x| wire::put_f(&mut bytes, x));
        for part in
            [drawn.known_p(key), drawn.p(key), drawn.p(up.0), drawn.p(up.1), drawn.p(down.0), drawn.p(down.1)]
        {
            wire::put_wide(&mut bytes, part, 49);
        }
        v.digest(&format!("sources outside a batch, {long:?}, {count} values, holder 1"), &bytes);
    }
    for (terms, parties) in [folded[0], (terms(6, 2), parties(2, 5, 6)), flat(7, 2, 3)] {
        let mut m = Meter::new(terms.n).with_transcript();
        let end = honest(&mut m, &dealt(&terms, seeds), &Primes::new(&terms, parties), seeds, 0).unwrap();
        v.bytes(&format!("{} holders, modulo P, last digest", terms.n), &end.relay.digest());
        v.bytes(&format!("{} holders, modulo P, transcript", terms.n), &m.transcript());
    }
    v.finish();
}

#[test]
fn later_calls() {
    let head = "Batches on the calls of section 10, by the programs in tests/common/short.rs, dots.rs and ties.rs, on dealt keys.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/later.txt"), head);
    for (slots, long) in [(1, Long::Aes), (1, Long::Keccak), (2, Long::Aes)] {
        let (n, folds, seeds) = (2 + slots, slots == 1, Seeds::Fixed("vectors"));
        let t = Terms { long, slots, ..terms(n, 1) };
        let among = common::dots::parties(&t, folds);
        let programs: [(&str, Box<dyn Play>); 4] = [
            ("residues modulo p", Box::new(Short::new(&t, among, 700).unwrap())),
            (
                "dots on bits",
                Box::new(Dots::new(&t, Ring::Bit, folds, &[&SHAPES[..], &WIDE[..]].concat(), 300)),
            ),
            ("dots modulo p", Box::new(Dots::new(&t, Ring::Short, folds, &SHAPES, 30))),
            ("ties", Box::new(Ties::new((t, among), 100))),
        ];
        for (number, (name, program)) in programs.iter().enumerate() {
            let mut m = Meter::new(n).with_transcript();
            let end = honest(&mut m, &dealt(&t, seeds), &**program, seeds, number as u64).unwrap();
            v.bytes(&format!("{n} holders, {long:?}, {name}, last digest"), &end.relay.digest());
            v.bytes(&format!("{n} holders, {long:?}, {name}, transcript"), &m.transcript());
        }
    }
    v.finish();
}

#[test]
fn runs() {
    let head = "Runs of section 11, by the program in tests/common/signer.rs, on dealt keys.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    for (n, f, slots, online, flat) in SETTINGS {
        let (t, mut m) = (common::signer::terms(n, f, slots), Meter::new(n).with_transcript());
        let keys = dealt(&t, Seeds::Fixed("vectors"));
        let name = format!("{n} holders, f {f}, {slots} slots, online {online:b}, flat {flat}");
        v.bytes(
            &format!("{name}, last digest"),
            &metered(&mut m, &keys, &Attempt::new(&t, 1), online, flat).unwrap(),
        );
        v.bytes(&format!("{name}, transcript"), &m.transcript());
    }
    v.finish();
}

#[test]
fn steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps.txt"));
}

#[test]
fn edge_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-edges.txt"));
}

#[test]
fn refused_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-refused.txt"));
}

#[cfg(feature = "sealed")]
#[test]
fn sealed_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-sealed.txt"));
}

#[cfg(feature = "whitened")]
#[test]
fn whitened_steps() {
    steps::judge(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/steps-whitened.txt"));
}
