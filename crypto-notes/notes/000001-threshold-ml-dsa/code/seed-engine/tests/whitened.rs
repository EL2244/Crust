//! Streams from AES with whitening.
mod common;

use common::large::Large;
use common::programs::{Adder, Exact, Products, Spread, all, spare};
use common::rings::{Primes, Rings, flat};
use common::short::Short;
use common::signer::{self, Attempt, SETTINGS, metered};
use common::{dealt, generated, honest, parties, terms};
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::{Family, Form, Program, Ring};

const SEEDS: Seeds = Seeds::Fixed("vectors");

fn white(t: Terms) -> Terms {
    Terms { long: Long::Whitened, ..t }
}

#[test]
fn batches_and_runs_give_their_values() {
    let head = "Programs of tests/common on whitened streams, as in batches.txt: last digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/whitened.txt"), head);
    for (n, f) in [(3, 1), (7, 2), (17, 2)] {
        let (t, among, mut m) = (white(terms(n, f)), parties(f, 2 * f + 1, n), Meter::new(n));
        let keys = dealt(&t, SEEDS);
        let mut run = |p: &dyn common::Play, number: u64| {
            let end = honest(&mut m, &keys, p, SEEDS, number).unwrap();
            v.bytes(&format!("{n} holders, program {number}"), &end.relay.digest());
            end
        };
        let products = Products::new(&t, among, 70_000, 2).unwrap();
        assert_eq!(products.wrong(&run(&products, 0)), 0);
        let (adder, sums) = (Adder::new(&t, among, 300).unwrap(), Exact::new(&t, among, 1100).unwrap());
        adder.check(&run(&adder, 1));
        sums.check(&run(&sums, 2));
        let short = Short::new(&t, among, 3000).unwrap();
        assert_eq!(short.wrong(&run(&short, 3)), (0, 0));
    }
    let (t, among) = flat(7, 2, 3);
    let (t, mut m) = (white(t), Meter::new(7));
    let keys = generated(&mut m, &t, SEEDS);
    let t = keys[0].terms;
    v.digest("three slots, store of holder 2", &keys[2].encode());
    let (rings, primes) = (Rings::new(&t, among, true), Primes::new(&t, among));
    assert_eq!(rings.wrong(&honest(&mut m, &keys, &rings, SEEDS, 0).unwrap()), 0);
    assert_eq!(primes.wrong(&honest(&mut m, &keys, &primes, SEEDS, 1).unwrap()), [0; 4]);
    let (large, spread) = (Large::new(&t, among), Spread::new(&t, 300));
    large.check(&honest(&mut m, &keys, &large, SEEDS, 2).unwrap());
    let end = honest(&mut m, &keys, &spread, SEEDS, 3).unwrap();
    assert_eq!(spread.wrong(&end), (0, 0));
    v.bytes("three slots, last digest", &end.relay.digest());
    for (n, f, slots, online, flat) in SETTINGS {
        let t = white(signer::terms(n, f, slots));
        let last = metered(&mut Meter::new(n), &dealt(&t, SEEDS), &Attempt::new(&t, 1), online, flat);
        v.bytes(&format!("run among {n} on {slots} slots, online {online}"), &last.unwrap());
    }
    v.finish();
}

#[test]
fn the_terms_name_the_form() {
    let (plain, t) = (spare(2), white(spare(2)));
    assert_eq!([plain.encode()[2], t.encode()[2]], [4, 132]);
    let stored = dealt(&t, SEEDS)[1].encode();
    assert_eq!(Keys::decode(&stored).unwrap().terms, t);
    assert!(dealt(&plain, SEEDS)[1].name != Keys::decode(&stored).unwrap().name);
    // Both flags name no form.
    let mut both = stored.to_vec();
    both[2] |= 1;
    assert!(std::panic::catch_unwind(|| Keys::forged(&both)).is_err());
}

#[test]
fn a_stream_reads_few_numbers() {
    for long in [Long::Whitened, Long::Aes] {
        let t = Terms { long, ..spare(1) };
        let batch = |count: usize, outside: bool| {
            let mut p = Program::new(&t, all(&t));
            let x = p.source(Family::All, Ring::Residue, count);
            if outside {
                return p.outside().is_ok();
            }
            let y = p.source(Family::All, Ring::Bit, 8);
            p.open(Form::product(y, y, None), 15, 0);
            signer::made(x);
            p.finish().is_ok()
        };
        let run = |position: usize, count: usize| {
            let mut p = Program::run(&t, 15, true, false);
            let w = p.given(Ring::Residue, count, 0, 0);
            p.named(0, position);
            p.keep(Form::linear(w), 15, 1);
            p.grow().is_ok()
        };
        assert!(batch(1 << 25, true) && batch((1 << 25) - 99, false) && run(127, 1 << 16));
        let past =
            [batch((1 << 25) + 1, true), batch((1 << 25) + 1, false), run(128, 8), run(0, (1 << 16) + 1)];
        assert_eq!(past, [long == Long::Aes; 4]);
    }
}

#[cfg(feature = "firm")]
#[test]
fn a_firm_run_opens_few_values() {
    for long in [Long::Whitened, Long::Aes] {
        let t = Terms { long, ..common::firm::terms(1) };
        // One place, or a plain and a packed one in the same round.
        let grows = |ring: Ring, count: usize, packed: usize| {
            let mut p = Program::firm_run(&t, 15);
            let w = p.given(ring, count, 0, 0);
            p.open(Form::linear(w), 15, 0);
            if packed > 0 {
                let x = p.given(ring, packed, 0, 0);
                p.pack(true);
                p.open(Form::linear(x), 15, 0);
            }
            p.grow().is_ok()
        };
        for (ring, most) in [(Ring::Short, 1 << 20), (Ring::Residue, 1 << 20), (Ring::Bit, 1 << 23)] {
            assert!(grows(ring, most, 0) && grows(ring, most / 2, 64));
            assert_eq!([grows(ring, most + 1, 0), grows(ring, most, 64)], [long == Long::Aes; 2]);
        }
        let batch = |count: usize| {
            let mut p = Program::firm(&t, 15);
            let (x, y) = (p.source(Family::All, Ring::Residue, count), p.source(Family::All, Ring::Bit, 8));
            signer::made(x);
            p.open(Form::linear(y), 15, 0);
            p.finish().is_ok()
        };
        assert!(batch(1 << 24) && batch((1 << 25) + 1) == (long == Long::Aes));
    }
}

/// No call makes or reads sealed keys on whitened streams.
#[cfg(feature = "sealed")]
#[test]
fn sealed_keys_take_no_whitened_streams() {
    use seed_engine::{Abort, hash, sealed};
    for long in [Long::Whitened, Long::Aes] {
        let (t, end) = (Terms { long, ..terms(3, 1) }, (long == Long::Whitened).then_some(Abort::Order));
        assert_eq!(common::sealed::start(&t, 0, SEEDS, &[0; 64]).err(), end);
        let (keys, key) = (dealt(&t, SEEDS).remove(1), [3; 32]);
        // The sealed form by the text of section 12, with zeros as marks.
        let (mut form, plain) = (keys.encode().to_vec(), keys.digest());
        let mark = hash::short(&key, "seed-engine/print-mark", &[&[1], &keys.name]);
        let last = hash::digest("seed-engine/sealed-form", &[&plain[..], &mark, &[0; 128]]);
        form.iter_mut().rev().take(64).for_each(|b| *b = !*b);
        let form = [&form[..], &key, &[0; 128], &last].concat();
        assert_eq!(sealed::load(&form, &mut sealed::Process::new(&[1; 64])).err(), end);
        assert_eq!(sealed::attach(keys, &key, &mut sealed::Process::new(&[1; 64])).err(), end);
    }
}
