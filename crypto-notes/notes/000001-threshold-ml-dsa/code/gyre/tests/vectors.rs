//! Fixed values of the circuit in the clear and of whole runs, and the rate of accepted attempts.
mod common;
#[path = "../examples/support/net.rs"]
mod net;
use common::{ATTEMPT_VALUES, WIDE_VALUES, keygen, prepare, sign, sign_wide, tape};
use gyre::circuit::{CENTRE, KEY_VALUES, Ready, SHIFT, apply};
use gyre::field::Shares;
use gyre::message::{ANSWERED, COMPLAINT, OBJECT, TEST};
use gyre::task::Kind;
use gyre::wire::packed;
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use mldsa::ring::{Q, add, mul, sub};
use net::Net;

const HEAD: &str = "Tapes are read by RejNTTPoly's rule from SHAKE128(label || number as 8 bytes, low end first).
Vectors of values are packed in 23 bits each, low end first, and long values but keys and signatures are given by SHAKE256, 32 bytes.";

#[test]
fn vectors_of_the_circuit() {
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/circuit.txt"), HEAD);
    let mut opened = Vec::new();
    let (key, s1, s2) = keygen(tape("key", 0, KEY_VALUES), &mut opened).unwrap();
    for (round, values) in opened.iter().enumerate() {
        file.digest(&format!("keygen round {}", round + 1), &packed(values));
    }
    file.bytes("rho", key.rho());
    file.digest("s1", &packed(&s1));
    file.digest("s2", &packed(&s2));
    file.digest("t", &packed(key.t()));
    file.bytes("public key", key.encoded());
    for number in 0.. {
        let mut opened = Vec::new();
        let ready = prepare(&key, tape("attempt", number, ATTEMPT_VALUES), &mut opened).unwrap();
        let signature = sign(&key, &s1, &ready, b"message", &mut opened);
        for (round, values) in opened.iter().enumerate() {
            file.digest(&format!("attempt {number} opening {}", round + 1), &packed(values));
        }
        for (name, values) in [("xi", &ready.xi), ("m", &ready.m), ("x", &ready.x), ("e", &ready.e)] {
            file.digest(&format!("attempt {number} {name}"), &packed(&values.0));
        }
        if let Some(signature) = signature {
            harness::stock::assert_verifies(key.encoded(), b"", b"message", &signature);
            file.bytes("signature", &signature);
            break;
        }
    }
    file.finish();
}

#[test]
fn vectors_of_the_wide_circuit() {
    let head = HEAD.replace("keys and signatures", "signatures");
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/wide.txt"), &head);
    let (key, s1, _) = keygen(tape("key", 0, KEY_VALUES), &mut Vec::new()).unwrap();
    file.digest("public key", key.encoded());
    for number in 0.. {
        let mut opened = Vec::new();
        let ready = prepare(&key, tape("wide", number, WIDE_VALUES), &mut opened).unwrap();
        let signature = sign_wide(&key, &s1, &ready, b"message", &mut opened);
        for (round, values) in opened.iter().enumerate() {
            file.digest(&format!("attempt {number} opening {}", round + 1), &packed(values));
        }
        if let Some(signature) = signature {
            harness::stock::assert_verifies(key.encoded(), b"", b"message", &signature);
            file.bytes("signature", &signature);
            break;
        }
    }
    file.finish();
}

#[test]
fn vectors_of_a_run() {
    let head = "A run at 3 of 4 on the fixed seeds of the label vectors: the digest of all messages after each phase.";
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/run.txt"), head);
    let (mut meter, mut net) = (Meter::new(5).with_transcript(), Net::new(5, Seeds::Fixed("vectors")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    file.digest("public key", sharing.key.encoded());
    file.bytes("after key generation", &meter.transcript());
    let stored = net.parties[0].share.as_ref().unwrap().to_bytes();
    file.digest("stored share of party 1", &stored);
    file.bytes("its last 64 bytes", &stored[stored.len() - 64..]);
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 4, 2);
    let made = net.sign_many(&mut meter, &mut group, &task, 1).unwrap();
    file.text("batches and signatures", &format!("{} {made}", net.batches - 1));
    file.bytes("after signing", &meter.transcript());
    let mut next = net.group(&[1, 2, 3, 4], 3, 1);
    let (moved, _) = net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    file.bytes("name of the new sharing", &moved.name);
    file.bytes("after resharing", &meter.transcript());
    file.finish();
}

#[test]
fn vectors_of_side_paths() {
    let head =
        "Key generation at 3 of 4 beside party 4, which objects to party 1 and complains after the answer.
The batch is disclosed, and the other three make the key.";
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/sides.txt"), head);
    let (mut meter, mut net) = (Meter::new(4).with_transcript(), Net::new(4, Seeds::Fixed("sides")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    net.parties[3].cheat = Some(|p, delivery, answer| {
        let (mut objection, who) = (vec![OBJECT], &p.joined.as_ref()?.0.committee);
        gyre::transport::put_objection(&mut objection, &p.identity, who, 4, 1, &[0; 64]);
        Some(match delivery[8] {
            TEST => objection,
            ANSWERED => vec![COMPLAINT],
            _ => answer,
        })
    });
    let task = Net::task(&group, Kind::Keygen, None, 0, 0);
    net.until(&mut meter, &mut group, &task).unwrap();
    assert!(net.failed == 1 && group.book.lied == [false, false, false, true]);
    file.bytes("all messages", &meter.transcript());
    file.finish();
}

/// The values that ten rounds leave, drawn directly: xi, the masks, u and D, with E from the lift of x.
fn drawn(key: &gyre::finish::Key, number: u64) -> Ready {
    let coins = tape("drawn", number, 3 * 1280 + 5 * 1536);
    // A remainder of a uniform value mod q is within 2^-13 of uniform, which this count cannot see.
    let small = |at: usize, len: usize, values: u32, low: u32| -> Vec<u32> {
        coins[at..at + len].iter().map(|&c| sub(c % values, low)).collect()
    };
    let (xi, m, d) = (coins[..1280].to_vec(), small(1280, 1280, 576, 288), coins[2560..4096].to_vec());
    let (m2, u) = (small(4096, 1536, 18, 9), small(5632, 1536, 16, 0));
    let y: Vec<_> = (0..1280).map(|c| sub(sub(xi[c] / 8, CENTRE), m[c])).collect();
    let w = apply(&key.stock().a, &y);
    let x: Vec<_> = (0..1536).map(|c| add(mul(16, add(add(w.0[c], m2[c]), SHIFT)), u[c])).collect();
    let digit = |c: usize| {
        let (d, q) = (d[c] as i64, Q as i64);
        let o = d + 256 * ((q - d) / 256) - q;
        (u[c] as i64 - o - (x[c] as i64 - o).rem_euclid(q) + d - 1).rem_euclid(16) as u32 + 1
    };
    let e = (0..1536).map(digit).collect();
    Ready { xi: Shares(xi), m: Shares(m), m2: Shares::zeros(0), x: Shares(x), e: Shares(e), d }
}

#[test]
fn vectors_of_the_rate() {
    let head = "Accepted attempts out of 5,000 under each of eight keys, on values drawn directly. Each one verifies.";
    let mut file = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/rate.txt"), head);
    let count = |k: u64| {
        let (key, s1, _) = keygen(tape("key", 100 + k, KEY_VALUES), &mut Vec::new()).unwrap();
        let attempt = |i: u64| sign(&key, &s1, &drawn(&key, 5000 * k + i), &i.to_le_bytes(), &mut Vec::new());
        let verified = |i: &u64| attempt(*i).map(|sig| key.stock().verify(b"", &i.to_le_bytes(), &sig));
        (0..5000).filter(|i| verified(i).inspect(|&ok| assert!(ok)).is_some()).count()
    };
    let counts: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..8).map(|k| scope.spawn(move || count(k))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    });
    file.text("accepted", &format!("{counts:?}"));
    // The computed rate is 0.185, so 40,000 attempts give 7,400 with deviation 78.
    let all: usize = counts.iter().sum();
    assert!((7100..7700).contains(&all), "{all}");
    file.finish();
}
