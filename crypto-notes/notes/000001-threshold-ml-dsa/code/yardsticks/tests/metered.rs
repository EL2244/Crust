//! Whole runs: the rounds, bytes and stored bytes of each scheme, and a message altered on its way.

mod common;

use harness::bench::{self, Setting};
use harness::seed::Seeds;
use harness::{Hop, Meter, Phase};
use yardsticks::Error;
use yardsticks::bls::MinSig;

const SEEDS: Seeds = Seeds::Fixed("yardsticks");

/// The rows of one run at 3 of 5, with their values by name.
fn rows(design: &str, meter: Meter) -> Vec<(String, f64)> {
    bench::rows(design, &Setting::default(), &[meter]).into_iter().map(|row| (row.what, row.value)).collect()
}

/// Checks the named counts, and that the coordinator's time was counted.
fn check(rows: &[(String, f64)], expected: &[(&str, f64)]) {
    let get = |what: &str| rows.iter().find(|row| row.0 == what).map(|row| row.1);
    for (what, value) in expected {
        assert_eq!(get(what), Some(*value), "{what}");
    }
    assert!(get("cpu-coordinator").is_some_and(|time| time > 0.0));
}

#[test]
fn each_scheme_has_the_counts_of_its_messages() {
    let (t, n) = (3.0, 5.0);
    let mut meter = Meter::new(5);
    common::frost(&mut meter, 3, 5, 2, SEEDS).unwrap();
    let keygen_in = 32.0 * n + (160.0 * n + 32.0 * (t - 1.0)) + 64.0 * n;
    check(
        &rows("frost", meter),
        &[
            ("rounds-keygen", 2.0),
            ("bytes-keygen", 32.0 * t + 96.0 + 32.0 * n + 64.0),
            ("in-bytes-keygen", keygen_in),
            ("rounds-offline", 1.0),
            ("bytes-offline", 64.0),
            ("in-bytes-offline", 66.0 * t),
            ("rounds-online", 1.0),
            ("bytes-online", 32.0),
            ("in-bytes-online", 32.0),
            ("store", 70.0 + 64.0 + 66.0 * t),
        ],
    );
    let mut meter = Meter::new(5);
    common::frost(&mut meter, 3, 5, 2, SEEDS).unwrap();
    assert!(meter.of(Phase::Offline).coordinator_cpu > 0.0, "the coordinator checks the list offline");

    let mut meter = Meter::new(5);
    common::bls_threshold::<MinSig>(&mut meter, 3, 5, 2, SEEDS).unwrap();
    let online = [("rounds-online", 1.0), ("bytes-online", 48.0), ("in-bytes-online", 32.0)];
    let commitment = 1.0 + 96.0 * t;
    let log = 32.0 + commitment + 3.0 + 97.0 * n + 64.0;
    let keygen = [
        ("rounds-keygen", 3.0),
        ("bytes-keygen", commitment + 32.0 * (n - 1.0) + 64.0 * (t - 1.0) + log),
        ("in-bytes-keygen", 64.0 * n + (commitment + 32.0) * t + log * t),
        ("store", 34.0),
    ];
    check(&rows("bls-threshold", meter), &[&online[..], &keygen[..]].concat());

    let mut meter = Meter::new(5);
    common::bls_aggregate::<MinSig>(&mut meter, 3, 5, 2, SEEDS).unwrap();
    let keygen = [("rounds-keygen", 1.0), ("bytes-keygen", 96.0 + 48.0), ("store", 32.0)];
    check(&rows("bls-aggregate", meter), &[&online[..], &keygen[..]].concat());
    let mut meter = Meter::new(5);
    common::bls_each::<MinSig>(&mut meter, 3, 5, 2, SEEDS).unwrap();
    check(&rows("bls-aggregate", meter), &[&online[..], &keygen[..]].concat());

    let mut meter = Meter::new(5);
    common::list(&mut meter, 3, 5, 2, SEEDS).unwrap();
    let counts = [
        ("rounds-keygen", 1.0),
        ("bytes-keygen", 1952.0),
        ("rounds-online", 1.0),
        ("bytes-online", 3309.0),
        ("in-bytes-online", 32.0),
        ("store", 4032.0),
    ];
    check(&rows("list-certificate", meter), &counts);
}

/// A meter that changes the second party's reply in one phase.
fn altered(phase: Phase, change: fn(&mut Vec<u8>)) -> Meter {
    let mut meter = Meter::new(5);
    meter.tamper(move |hop: Hop, mut message| {
        if hop.phase == phase && hop.from_party && hop.party == 1 {
            change(&mut message);
        }
        Some(message)
    });
    meter
}

#[test]
fn an_altered_reply_is_named() {
    let online = |_| altered(Phase::Online, |message| message[5] ^= 1);
    for (meter, expected) in [(Meter::new as fn(usize) -> Meter, Ok(())), (online, Err(Error::Cheater(2)))] {
        assert_eq!(common::frost(&mut meter(5), 3, 5, 1, SEEDS).map(|_| ()), expected);
        assert_eq!(common::bls_threshold::<MinSig>(&mut meter(5), 3, 5, 1, SEEDS).map(|_| ()), expected);
        assert_eq!(common::bls_aggregate::<MinSig>(&mut meter(5), 3, 5, 1, SEEDS).map(|_| ()), expected);
        assert_eq!(common::bls_each::<MinSig>(&mut meter(5), 3, 5, 1, SEEDS).map(|_| ()), expected);
        assert_eq!(common::list(&mut meter(5), 3, 5, 1, SEEDS).map(|_| ()), expected);
    }
}

#[test]
fn a_false_commitment_is_named_before_the_message() {
    // The identity, and the point of order two, in either half of party 2's commitment.
    let changes: [fn(&mut Vec<u8>); 4] = [
        |m| m[..32].copy_from_slice(&[&[1u8][..], &[0; 31]].concat()),
        |m| m[32..].copy_from_slice(&[&[1u8][..], &[0; 31]].concat()),
        |m| m[..32].copy_from_slice(&[&[0xec][..], &[0xff; 30], &[0x7f]].concat()),
        |m| m[32..].copy_from_slice(&[&[0xec][..], &[0xff; 30], &[0x7f]].concat()),
    ];
    for change in changes {
        let mut meter = altered(Phase::Offline, change);
        assert_eq!(common::frost(&mut meter, 3, 5, 1, SEEDS).map(|_| ()), Err(Error::Cheater(2)));
        assert_eq!(meter.of(Phase::Online).rounds, 0);
    }
}

#[test]
fn a_task_with_other_host_keys_is_refused() {
    // The coordinator names the keys in another order, or adds a byte, for party 2 alone.
    let changes: [fn(&mut Vec<u8>); 2] = [|m| m.rotate_left(64), |m| m.push(0)];
    for change in changes {
        let meter = || {
            let mut meter = Meter::new(5);
            meter.tamper(move |hop: Hop, mut message| {
                if hop.phase == Phase::Keygen && hop.step == 0 && !hop.from_party && hop.party == 1 {
                    change(&mut message);
                }
                Some(message)
            });
            meter
        };
        let (mut frost, mut bls) = (meter(), meter());
        assert_eq!(common::frost(&mut frost, 3, 5, 1, SEEDS).err(), Some(Error::Malformed));
        assert_eq!(common::bls_threshold::<MinSig>(&mut bls, 3, 5, 1, SEEDS).err(), Some(Error::Malformed));
        assert_eq!((frost.of(Phase::Keygen).sent[1], bls.of(Phase::Keygen).sent[1]), (0, 0));
    }
}
