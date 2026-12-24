//! Key generation and recovery: honest runs, refusals beside twins that pass, and altered messages.
#[path = "common/keys.rs"]
mod keys;

use harness::hostile::{Watch, campaign};
use harness::meter::Hop;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use keys::{described, keygen, run};
use ogive::Form::{Pairs, Slots, Three};
use ogive::{Abort, Form, KeyGen, Relay, Row, Signer, describe, description_id, group, identity_key};

#[global_allocator]
static WATCH: Watch = Watch;

const SEEDS: Seeds = Seeds::Fixed("keygen");

#[test]
fn each_row_makes_a_key_that_all_parties_recover() {
    for row in 1..17u8 {
        let (form, n, team) = if row < 13 { (Three, 3 + usize::from(row - 1) % 3, 0) } else { (Pairs, 4, 5) };
        let mut meter = Meter::new(n);
        let w = keygen(&mut meter, form, row, 2, n, team, SEEDS).unwrap();
        assert_eq!(w.group.description_id(), &description_id(&w.description));
        for (i, s) in w.signers.iter().enumerate() {
            assert!(usize::from(s.party()) == i + 1 && s.group().gid() == w.group.gid());
            assert!(s.group().public_key() == w.group.public_key() && s.group().row().number() == row);
        }
        let tally = meter.of(Phase::Keygen);
        let most = tally.sent.iter().max().unwrap() / tally.begun;
        println!("row {row}: {} runs, {most} B sent in a run, {} B of data", tally.begun, w.data.len());
    }
}

#[test]
fn teams_of_unequal_size_make_a_key() {
    let w = keygen(&mut Meter::new(5), Slots, 13, 4, 5, 0b10101, SEEDS).unwrap();
    assert!(w.group.serves(0b01111) && w.group.serves(0b11011) && w.group.serves(0b11110));
    assert!(!w.group.serves(0b10111) && !w.group.serves(0b11111) && !w.group.serves(0b101011));
}

/// Whether key generation starts on these terms with n keys.
fn starts(form: Form, row: u8, t: u8, n: usize, team: u16) -> bool {
    let (own, description) = described(form, row, t, n, team, SEEDS);
    let started = KeyGen::start(&own[0], &description, &[1; 32]).is_ok();
    assert_eq!(started, Relay::new(&description).is_ok());
    started
}

#[test]
fn a_description_must_fit_its_row() {
    assert!(starts(Three, 1, 2, 3, 0) && starts(Three, 1, 3, 3, 0) && starts(Three, 9, 3, 5, 0));
    assert!(!starts(Three, 1, 1, 3, 0) && !starts(Three, 2, 4, 4, 0) && !starts(Three, 1, 2, 4, 0));
    assert!(!starts(Three, 1, 2, 3, 1) && !starts(Three, 13, 2, 3, 0) && !starts(Pairs, 2, 3, 4, 3));
    assert!(starts(Pairs, 13, 2, 4, 3) && starts(Slots, 16, 4, 4, 9) && starts(Pairs, 14, 3, 16, 0xff));
    assert!(!starts(Pairs, 13, 1, 4, 3) && !starts(Pairs, 13, 5, 6, 7) && !starts(Pairs, 13, 2, 3, 3));
    assert!(!starts(Pairs, 13, 3, 4, 1) && !starts(Pairs, 13, 3, 4, 7) && !starts(Pairs, 13, 3, 4, 6));
    assert!(!starts(Pairs, 13, 3, 4, 0b10011) && !starts(Pairs, 13, 3, 17, 0xff));
    let (own, description) = described(Three, 1, 2, 3, 0, SEEDS);
    for (at, value) in [(0, 1), (0, 2), (1, 3), (2, 0), (2, 17), (5, 5)] {
        let mut changed = description.clone();
        changed[at] = value;
        assert_eq!(KeyGen::start(&own[0], &changed, &[1; 32]).err(), Some(Abort::Malformed));
    }
    assert_eq!(Relay::new(&description[..description.len() - 1]).err(), Some(Abort::Malformed));
    assert_eq!(Relay::new(&description[..3]).err(), Some(Abort::Malformed));
    assert_eq!(Relay::new(&[&description[..], &[0]].concat()).err(), Some(Abort::Malformed));
}

#[test]
fn keys_must_be_whole_distinct_and_own() {
    let (own, _) = described(Three, 1, 2, 3, 0, SEEDS);
    let (row, k): (_, Vec<_>) =
        (Row::find(1).unwrap(), own.iter().map(|x| identity_key(x).unwrap()).collect());
    let on = |keys: &[Vec<u8>]| describe(Three, &row, 2, 0, b"", keys);
    assert!(KeyGen::start(&own[2], &on(&k), &[1; 32]).is_ok());
    // A double key beside an empty one would move party 2 by one place.
    assert!(on(&[Vec::new(), k[1].clone(), [&k[0][..], &k[2]].concat()]).is_empty());
    assert!(describe(Three, &row, 2, 0, &[0; 256], &k).is_empty());
    let twice = on(&[k[0].clone(), k[1].clone(), k[0].clone()]);
    assert_eq!(KeyGen::start(&own[1], &twice, &[1; 32]).err(), Some(Abort::Malformed));
    assert_eq!(KeyGen::start(&[9; 32], &on(&k), &[1; 32]).err(), Some(Abort::Nobody));
}

#[test]
fn zeros_serve_neither_as_seed_nor_as_fresh_bytes_and_the_seed_is_not_fresh() {
    let w = keygen(&mut Meter::new(3), Three, 1, 2, 3, 0, SEEDS).unwrap();
    assert!(
        identity_key(&w.seeds[0]).is_ok() && KeyGen::start(&w.seeds[0], &w.description, &[1; 32]).is_ok()
    );
    assert_eq!(identity_key(&[0; 32]).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&[0; 32], &w.description, &[1; 32]).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&w.seeds[0], &w.description, &[0; 32]).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&w.seeds[0], &w.description, &w.seeds[0]).err(), Some(Abort::Refused));
    assert!(KeyGen::start(&w.seeds[0], &w.description, &w.seeds[1]).is_ok());
    assert_eq!(Signer::recover(&[0; 32], &w.description, &w.data).err(), Some(Abort::Refused));
}

/// The end of a run in which one bit of one message is flipped.
fn flipped(form: Form, step: usize, party: usize, from_party: bool, at: i64) -> String {
    all_flipped(form, step, party, from_party, vec![at])
}
fn all_flipped(form: Form, step: usize, party: usize, from_party: bool, places: Vec<i64>) -> String {
    let (row, n, team) = if form == Three { (1, 3, 0) } else { (13, 4, 3) };
    let (own, description) = described(form, row, 2, n, team, SEEDS);
    let mut meter = Meter::new(n);
    meter.tamper(move |hop: Hop, mut m: Vec<u8>| {
        if (hop.step, hop.party, hop.from_party) == (step, party, from_party) {
            let len = m.len() as i64;
            places.iter().for_each(|at| m[at.rem_euclid(len) as usize] ^= 1);
        }
        Some(m)
    });
    run(&mut meter, &own, &description, SEEDS, 0).map_or_else(|e| e, |_| "a key".into())
}

#[test]
fn a_changed_message_ends_the_run() {
    for form in [Three, Pairs] {
        assert_eq!(flipped(form, 9, 0, true, 0), "a key");
        // The own entry comes back changed, in each round.
        for step in 0..4 {
            let end = flipped(form, step + 1, 0, false, 0);
            assert_eq!(end, "(0, Aborted(Coordinator))");
        }
        // Another view at one party, a changed key, coin or signature, a changed tag or private message, an opening.
        assert_eq!(flipped(form, 1, 1, false, 0), "coordinator: Nobody");
        for at in [0, 1570, -1] {
            assert_eq!(flipped(form, 1, 1, true, at), "coordinator: Nobody");
        }
        assert_eq!(flipped(form, 3, 1, false, 0), "(1, Aborted(Nobody))");
        assert_eq!(flipped(form, 3, 1, false, -1), "(1, Aborted(Nobody))");
        assert_eq!(flipped(form, 3, 1, false, -100), "(1, Aborted(Nobody))");
        assert_eq!(flipped(form, 4, 1, false, 0), "(1, Aborted(Nobody))");
        // An identifier that one party sees changed gives it another gid, or fails its Load.
        assert_ne!(flipped(form, 3, 2, false, 64 * 3 + 5), "a key");
        assert_eq!(flipped(form, 4, 2, true, 0), "coordinator: Nobody");
    }
}

/// The values 0 and 8 of the first image start 23 bytes apart.
#[test]
fn two_changes_of_an_image_do_not_cancel() {
    for (form, holder, image) in [(Three, 2, 320), (Pairs, 1, 512)] {
        let end = all_flipped(form, 3, holder, false, vec![image, image + 23]);
        assert_eq!(end, format!("({holder}, Aborted(Nobody))"));
    }
}

#[test]
fn recovery_takes_whole_data_on_the_trusted_description() {
    let w = keygen(&mut Meter::new(4), Pairs, 13, 3, 4, 3, SEEDS).unwrap();
    let recover = |d: &[u8], data: &[u8]| Signer::recover(&w.seeds[1], d, data).map(|s| *s.group().gid());
    assert_eq!(recover(&w.description, &w.data), Ok(*w.group.gid()));
    let (_, other) = described(Slots, 13, 3, 4, 3, SEEDS);
    assert_eq!(recover(&other, &w.data), Err(Abort::Refused));
    assert_eq!(recover(&w.description, &w.data[..w.data.len() - 1]), Err(Abort::Malformed));
    assert_eq!(recover(&w.description, &[&w.data[..], &[0]].concat()), Err(Abort::Malformed));
    let head = 4 + w.description.len();
    for at in (head..w.data.len()).step_by(997) {
        let mut data = w.data.clone();
        data[at] ^= 4;
        assert!(recover(&w.description, &data).is_err() && group(&w.description, &data).is_err());
    }
    let mut zeros = w.data.clone();
    zeros[head + 1000..head + 5096].fill(0);
    assert!(recover(&w.description, &zeros).is_err());
    // A second run on the description gives a second key, which only gid tells apart.
    let again =
        (1..9).find_map(|c| run(&mut Meter::new(4), &w.seeds, &w.description, SEEDS, 100 + c).unwrap());
    assert_ne!(recover(&w.description, &again.unwrap()).unwrap(), *w.group.gid());
}

#[test]
fn altered_messages_cause_no_panic_and_no_split_key() {
    for (form, row, n, team) in [(Three, 4, 3, 0), (Slots, 14, 4, 9)] {
        let run = |meter: &mut Meter, seeds| {
            let w = keygen(meter, form, row, 2, n, team, seeds)?;
            assert!(w.signers.iter().all(|s| s.group().gid() == w.group.gid()));
            Ok::<_, String>(())
        };
        campaign(|| Meter::new(n), run).assert_clean();
    }
}
