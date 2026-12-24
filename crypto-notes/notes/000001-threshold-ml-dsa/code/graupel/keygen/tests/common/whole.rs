//! One key generation of honest parties against a file of known answers.
use crate::common;
use graupel::dealer::Dealt;
use graupel_keygen::claims::groups;
use graupel_keygen::draws::places::{DIGITS, GROUPS, LONG_GROUPS, PROJECTION, SECRETS};
use graupel_keygen::engine::{Engine, Plain};
use graupel_keygen::projection::width;
use graupel_keygen::rounds::{DIGIT_SUMS, MASK, PROJECT, first, of_uploaders};
use graupel_keygen::upload::rows_in_order;
use harness::seed::Seeds;
use harness::vectors::{Vectors, digest};
use harness::{Meter, Phase};
use moulin_core::field::Fp;
use std::sync::{Arc, Mutex};

pub const SEEDS: Seeds = Seeds::Fixed("vectors");

/// The mean square of values over the variance that is due.
fn spread(values: impl Iterator<Item = i128>, due: f64) -> f64 {
    let squares = Vec::from_iter(values.map(|x| (x as f64).powi(2)));
    squares.iter().sum::<f64>() / squares.len() as f64 / due
}

/// The first values mod P of these bytes, centred.
fn centred(bytes: &[u8], count: usize) -> Vec<i128> {
    let mut values = Vec::<Fp>::new();
    moulin_mpc::wire::read_into(&bytes[..count / 2 * 11], &mut values);
    Vec::from_iter(values.iter().map(|x| x.centred() as i128))
}

/// Each sum of round 26 is as wide as the errors and masks of T uploaders make it. An estimate on 512 values is within
/// 6% of its mean, and a group without its errors or its masks is about half as wide.
fn projections_are_masked(reply: &[u8], t: usize) {
    let (forms, mut filled, mut at) = (of_uploaders(PROJECT).unwrap().common_in(&first(t)), [0.0; GROUPS], 0);
    rows_in_order().iter().zip(groups()).for_each(|(row, group)| filled[group[0]] += row.count as f64);
    for (b, form) in forms.iter().enumerate() {
        let due = match b {
            ..LONG_GROUPS => 965.86f64.powi(2) + 25.92 * filled[b] / 2.0,
            LONG_GROUPS..GROUPS => 61_322f64.powi(2) + 319.27f64.powi(2) * filled[b] / 2.0,
            _ => (92_694.0 * 65_536f64).powi(2),
        };
        let (sums, raise) = (form.read_words(&reply[at..at + form.len()]), (t as i128) << (width(b) - 1));
        let ratio = spread(sums.iter().map(|&x| x as i128 - raise), t as f64 * due);
        assert!((ratio - 1.0).abs() < 0.28, "group {b}: {ratio}");
        at += form.len();
    }
    let opened = centred(&reply[at..], 2 * PROJECTION);
    for (values, due) in opened.chunks(PROJECTION).zip([2f64.powi(53), 2f64.powi(59)]) {
        assert!((spread(values.iter().copied(), t as f64 * due) - 1.0).abs() < 0.28);
    }
}

pub fn generate<E: Engine + Send>(file: &str, head: &str, (t, n): (u8, usize), trial: Option<u64>) -> Dealt {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors").join(file);
    let mut v = Vectors::open(path, head);
    let (mut meter, sent) = (Meter::new(n).with_threaded_parties(), Arc::new(Mutex::new(Vec::new())));
    let log = sent.clone();
    meter.tamper(move |hop, message| {
        if hop.from_party {
            log.lock().unwrap().push((hop.step, hop.party, digest(&message)));
        } else if hop.step == MASK + 1 {
            // The secrets open under masks of deviation 2^36 from each uploader.
            let ratio = spread(centred(&message, SECRETS).into_iter(), 2f64.powi(72) * t as f64);
            assert!((ratio - 1.0).abs() < 0.02);
        } else if hop.step == PROJECT + 1 {
            projections_are_masked(&message, t as usize);
        } else if hop.step == DIGIT_SUMS + 1 {
            // So do the digit sums, in four quarters of 1,091 that each span many claims.
            for sums in centred(&message, DIGITS).chunks(DIGITS / 4) {
                assert!((spread(sums.iter().copied(), 2f64.powi(72) * t as f64) - 1.0).abs() < 0.2);
            }
        }
        Some(message)
    });
    let key = common::run_part::<E>(&mut meter, 0..usize::MAX, (t, n), SEEDS, trial, &mut |_, _, _| ());
    let key = key.unwrap().unwrap();
    assert_eq!(meter.of(Phase::Keygen).rounds, 33);
    v.bytes("committee", &common::committee(SEEDS, t, n).hash());
    for (round, party, message) in sent.lock().unwrap().iter() {
        v.bytes(&format!("round {round}, party {}", party + 1), message);
    }
    v.digest("group key", &key.group.encode());
    for share in &key.shares {
        v.digest(&format!("stored share of party {}", share.party()), &share.encode());
    }
    v.finish();
    key
}

/// The run of plain.txt.
pub fn on_the_plain_engine() -> Dealt {
    let head = "One key generation of 3 of 4 on the plain engine. See README.md.";
    generate::<Plain>("plain.txt", head, (3, 4), None)
}
