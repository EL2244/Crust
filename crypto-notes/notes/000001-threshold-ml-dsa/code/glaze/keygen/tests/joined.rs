//! Keys of version 2, for the joined form: signatures, shares modulo its prime, refusals beside twins that pass, and
//! altered messages.
#[allow(dead_code)]
mod common;
#[path = "common/joined.rs"]
mod joined;

use glaze_joined::form::Form;
use glaze_joined::keys::List;
use glaze_joined::rows::RESPONSE_PRIME;
use glaze_joined::wire::prime;
use glaze_keygen::run::{KeyGen, Relay};
use glaze_keygen::{Abort, Alone, store};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[global_allocator]
static WATCH: Watch = Watch;

const SEEDS: Seeds = Seeds::Fixed("joined");
const SET: [usize; 7] = [0, 1, 2, 3, 7, 8, 9];
const TWO: [u32; 2] = [0b0001111111, 0b1110001111];

#[test]
fn seven_of_ten_signs_in_both_formats_on_all_sets_and_on_listed_sets() {
    for (row, sets) in [(201, &[][..]), (201, &TWO), (211, &[]), (211, &TWO), (223, &[])] {
        let made = common::passing_joined(&mut Meter::new(10), &[row], sets, SEEDS, &Alone);
        let (group, keys) = (joined::group(&made, row), joined::keys(&made, row, &SET));
        assert!(keys.iter().all(|k| k.serves(&group) && k.set == SET));
        // Shares are centred residues modulo the prime, and they add up to D times the key.
        assert!(keys.iter().all(|k| k.share.iter().flatten().all(|x| 2 * x.abs() < RESPONSE_PRIME)));
        let sum = |j: usize, c: usize| {
            prime::centre(prime::reduce_signed(keys.iter().map(|k| k.share[j][c]).sum()))
        };
        let sum: Vec<[i64; 256]> =
            (0..keys[0].share.len()).map(|j| core::array::from_fn(|c| sum(j, c))).collect();
        let public = &group.public;
        let t =
            |r: usize| core::array::from_fn(|c| 12 * (((public.t1[r][c] as i64) << 13) + public.t0[r][c]));
        assert!((0..public.t1.len()).all(|r| public.image(&sum)[r] == glaze::fips::reduce(&t(r))));
        joined::sign(&made, row, &SET, 12, SEEDS).expect("signed");
    }
}

/// The values that shape the nonce are those that a load of a dealt entry gives.
#[test]
fn the_check_and_the_widening_are_those_of_the_row() {
    let made = common::passing_joined(&mut Meter::new(10), &[211], &TWO, SEEDS, &Alone);
    let (key, row) = (&joined::keys(&made, 211, &SET)[1], glaze_joined::rows::row(211).unwrap());
    let rest = || glaze::key::Rest { x: key.tested.rest.x.clone(), scale: 12 };
    let again = glaze_joined::keys::tested(&row, rest()).unwrap();
    assert!(
        again.kappa == key.tested.kappa && again.inverse == key.tested.inverse && again.phi == key.tested.phi
    );
    let plain = glaze::key::test(&row.core, &glaze_joined::rows::follows(&row).check, rest()).unwrap();
    assert!(plain.kappa == key.tested.kappa && plain.inverse != key.tested.inverse);
    assert!(key.row == 211 && key.pairs[1] != [0; 32] && key.pairs[1] != key.pairs[0]);
}

#[test]
fn keys_of_the_tossed_form_sign_in_that_form_alone() {
    for row in [211, 223] {
        let made = common::passing_tossed(&mut Meter::new(10), &[row], &TWO, SEEDS, &Alone);
        let (group, keys) = (joined::group(&made, row), joined::keys(&made, row, &SET));
        assert!(group.row.form == Form::TOSSED && keys.iter().all(|k| k.serves(&group)));
        joined::sign(&made, row, &SET, 12, SEEDS).expect("signed");
        // Tables for the plain list give no group of this key.
        let (public, list) = (made.record.public(), List::new(&[row], &TWO).unwrap());
        let mut file = vec![0; glaze::centred::FILE_BYTES];
        file[618_304] = 1;
        let kept =
            glaze::centred::Passed { row, bd: glaze::centred::digest(&public.rho, &file), pd: [0; 64] };
        let tables = glaze_joined::install::install(&public, &list, row, &file, Some(kept)).unwrap();
        assert_eq!(made.record.joined_group(tables).err(), Some(Abort::Refused));
        // The plain description of these keys differs in cd alone, and takes neither record nor string.
        let (plain, kid, [record, certificate]) =
            (common::enrolled_joined(&[row], &TWO, SEEDS).1, made.record.kid(), &made.strings);
        assert!(plain[..16] == made.description[..16] && plain[80..] == made.description[80..]);
        let taken = |d: &[u8]| {
            let loads = store::load(d, (kid, 1), &made.disk, certificate).is_ok();
            [store::verify(d, kid, record, certificate).is_ok(), loads, store::name(d, record).is_ok()]
        };
        assert_eq!((taken(&made.description), taken(&plain)), ([true; 3], [false; 3]));
    }
}

#[test]
fn a_description_has_one_version() {
    let (own, good) = common::enrolled_joined(&[202, 204], &[], SEEDS);
    let changed = |at: usize, to: u8| {
        let mut d = good.clone();
        d[at] = to;
        (KeyGen::start(&own[2], 2, &d, 1, &[1; 64]).err(), Relay::new(&d).err())
    };
    assert_eq!((&good[..5], changed(0, 2)), (&[2, 192, 2, 202, 204][..], (None, None)));
    // Other versions, the other level, rows of version 1 alone or beside one of version 2, another class, another
    // order, and the digest of the numbers.
    let bad =
        [(0, 0), (0, 1), (0, 3), (1, 228), (3, 25), (4, 25), (4, 205), (4, 212), (4, 202), (9, good[9] ^ 1)];
    for (at, to) in bad.into_iter().chain([(72, good[72] ^ 1)]) {
        assert_eq!(changed(at, to), (Some(Abort::Refused), Some(Abort::Refused)), "byte {at}");
    }
    // A list of version 1 under the version 2, with the digest of its own numbers.
    let (_, mut old) = common::enrolled(&common::list(&[25], &[]), SEEDS);
    assert!(Relay::new(&old).is_ok());
    old[0] = 2;
    assert_eq!(Relay::new(&old).err(), Some(Abort::Refused));
    // The digest reads each row of the list, and a class with N = T has none.
    let (_, one) = common::enrolled_joined(&[202], &[], SEEDS);
    assert_ne!(one[8..72], good[9..73]);
    let keys: Vec<_> = (1..6).map(|i| store::enrol(&[i; 64])).collect();
    let list = glaze_joined::keys::List::new(&[207], &[]).unwrap();
    assert_eq!(store::describe_joined(&list, &keys).err(), Some(Abort::Refused));
    // The narrower key is a class of its own.
    let keys: Vec<_> = (1..11).map(|i| store::enrol(&[i; 64])).collect();
    // The digest cd names the plain or the tossed form, and no other.
    let formed = |kind| List::formed(Form { kind, level: 192 }, &[201], &[]).unwrap();
    let named = [1, 2, 3, 4].map(|kind| store::describe_joined(&formed(kind), &keys).ok());
    assert!(named[1].is_none() && named[2].is_none() && named[0] != named[3] && named[3].is_some());
    let on = |row| store::describe_joined(&glaze_joined::keys::List::new(&[row], &[]).unwrap(), &keys);
    let (mut mixed, wide) = (on(223).unwrap(), on(201).unwrap());
    assert_ne!(mixed[8..72], wide[8..72]);
    mixed[3] = 201;
    assert_eq!(Relay::new(&mixed).err(), Some(Abort::Refused));
    // Two keys that are cut at another place.
    let mut keys = keys;
    let last = keys[0].pop().unwrap();
    keys[1].insert(0, last);
    let list = glaze_joined::keys::List::new(&[201], &[]).unwrap();
    assert_eq!(store::describe_joined(&list, &keys).err(), Some(Abort::Malformed));
}

#[test]
fn a_store_serves_its_own_version_rows_and_sets() {
    let new = common::passing_joined(&mut Meter::new(10), &[211], &TWO, SEEDS, &Alone);
    let old = common::passing(&mut Meter::new(10), &common::list(&[3], &TWO), SEEDS, &Alone);
    let (a, b) = (&new.stores[1], &old.stores[1]);
    assert!(a.joined_keys(&[(211, &SET)], &Alone).is_ok() && b.keys(&[(3, &SET)], &Alone).is_ok());
    for row in [3, 211] {
        assert_eq!(a.keys(&[(row, &SET)], &Alone).err(), Some(Abort::Refused));
        assert_eq!(b.joined_keys(&[(row, &SET)], &Alone).err(), Some(Abort::Refused));
    }
    let bad: [(u8, &[usize]); 4] =
        [(3, &SET), (201, &SET), (211, &[0, 1, 2, 3, 4, 5, 7]), (211, &[0, 1, 2, 3, 4, 5, 6, 7])];
    for (row, set) in bad {
        assert_eq!(a.joined_keys(&[(row, set)], &Alone).err(), Some(Abort::Refused), "{row} {set:?}");
    }
    assert!(new.record.list().centred().is_none() && old.record.list().joined().is_none());
    assert!(new.record.group(211, None).is_err() && new.record.group(3, None).is_err());
    let (public, file) = (old.record.public(), vec![0; glaze::centred::FILE_BYTES]);
    let kept =
        glaze::centred::Passed { row: 211, bd: glaze::centred::digest(&public.rho, &file), pd: [0; 64] };
    let own =
        glaze_joined::install::install(&public, new.record.list().joined().unwrap(), 211, &file, Some(kept));
    assert_eq!(old.record.joined_group(own.unwrap()).err(), Some(Abort::Refused));
    assert!(joined::blank(&new, 212).is_err());
    // Tables that were installed under another list, for a row that this key does not list.
    let (public, wider) = (new.record.public(), glaze_joined::keys::List::new(&[212], &[]).unwrap());
    let file = vec![0; glaze::centred::FILE_BYTES];
    let kept =
        glaze::centred::Passed { row: 212, bd: glaze::centred::digest(&public.rho, &file), pd: [0; 64] };
    let other = glaze_joined::install::install(&public, &wider, 212, &file, Some(kept)).unwrap();
    assert_eq!(new.record.joined_group(other).err(), Some(Abort::Refused));
    // A string loads under its own description only.
    let load = |d: &common::Made, s: &common::Made| {
        store::load(&d.description, (s.record.kid(), 1), &s.disk, &s.strings[1]).err()
    };
    assert_eq!((load(&new, &new), load(&old, &old)), (None, None));
    assert_eq!((load(&old, &new), load(&new, &old)), (Some(Abort::Refused), Some(Abort::Refused)));
    // Each key of a call is given once.
    let mut both = a.joined_keys(&[(211, &SET), (211, &[0, 1, 2, 3, 4, 5, 6])], &Alone).unwrap();
    assert!(both.take(0).unwrap().set == SET && both.take(1).unwrap().set == [0, 1, 2, 3, 4, 5, 6]);
    assert_eq!((both.take(0).err(), both.take(2).err()), (Some(Abort::Refused), Some(Abort::Refused)));
}

#[test]
fn each_change_is_refused_or_borne() {
    // On the seeds of a campaign, run 0 at row 211 fails its key check.
    for (row, sets, count) in [(201, &TWO[..], 0), (211, &[], 1)] {
        let run = |meter: &mut Meter, seeds| {
            let made = common::generate_joined(meter, &[row], sets, seeds, count, &Alone)?;
            joined::sign(&made, row, &SET, 12, seeds).expect("signed");
            Ok::<(), String>(())
        };
        campaign(|| Meter::new(10), run).assert_clean();
    }
}

/// A whole run on a description of version 2, with the keys of the set 0b1110001111.
fn second(v: &mut Vectors, name: &str, row: u8, sets: &[u32]) {
    let (mut meter, seeds) = (Meter::new(10).with_transcript(), Seeds::Fixed("vectors"));
    let made = common::passing_joined(&mut meter, &[row], sets, seeds, &glaze_keygen::Alone);
    v.digest(&format!("{name} description"), &made.description);
    v.bytes(&format!("{name} messages"), &meter.transcript());
    v.bytes(&format!("{name} kid"), made.record.kid());
    v.digest(&format!("{name} public key"), &made.record.public().pk);
    v.digest(&format!("{name} string of party 1"), &made.disk);
    let keys = joined::keys(&made, row, &common::members(0b1110001111));
    let bytes = |x: &[[i64; 256]]| x.iter().flatten().flat_map(|y| y.to_le_bytes()).collect::<Vec<_>>();
    v.digest(&format!("{name} share"), &bytes(&keys[1].share));
    v.digest(&format!("{name} rest"), &bytes(&keys[1].tested.rest.x));
    v.digest(&format!("{name} kappa"), &bytes(&[keys[1].tested.kappa]));
    v.digest(&format!("{name} pair keys"), keys[1].pairs.as_flattened());
}

#[test]
fn vectors_repeat() {
    let head = "Glaze's key generation, version 2, as in runs.txt.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/joined.txt"), head);
    let keys: Vec<_> = (1..26).map(|i| store::enrol(&[i; 64])).collect();
    for row in glaze_joined::rows::ROWS.iter().map(|r| r.core).filter(|r| r.n > r.t) {
        let list = glaze_joined::keys::List::new(&[row.number], &[]).unwrap();
        let description = store::describe_joined(&list, &keys[..row.n]).unwrap();
        v.bytes(&format!("cd of the list of row {} alone", row.number), &description[8..72]);
    }
    let list = glaze_joined::keys::List::new(&[212], &[]).unwrap();
    let both =
        glaze_keygen::lab::joined_share_and_rest(&list, &[7; 64], &[0x1fff], &common::Threads(4)).unwrap();
    let bytes: Vec<u8> = both.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("version 2, share and rest in one set on row 212", &bytes);
    for row in [221, 222] {
        let list = glaze_joined::keys::List::new(&[row], &[]).unwrap();
        let draws = glaze_keygen::lab::joined_draws(&list, &[7; 64]).unwrap();
        let bytes: Vec<u8> = draws.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
        v.digest(&format!("draws on row {row}"), &bytes);
    }
    second(&mut v, "version 2, 7 of 10 on 65, all sets", 211, &[]);
    second(&mut v, "version 2, 7 of 10 on 87, two sets", 201, &[0b1111111, 0b1110001111]);
    second(&mut v, "version 2, 7 of 10 on the narrower key, all sets", 223, &[]);
    let tossed =
        store::describe_joined(&List::formed(Form::TOSSED, &[221, 225], &[]).unwrap(), &keys).unwrap();
    v.bytes("cd of rows 221 and 225 in the tossed form", &tossed[9..73]);
    let made = common::passing_tossed(&mut Meter::new(10), &[223], &TWO, Seeds::Fixed("vectors"), &Alone);
    v.bytes("did of a run on row 223 in the tossed form", &made.strings[0][..64]);
    v.bytes("kid of this run", made.record.kid());
    v.finish();
}

#[test]
#[ignore = "three minutes on 12 cores"]
fn a_recentred_key_of_version_two_signs_at_both_sizes() {
    let (seeds, sets) = (Seeds::Fixed("joined"), [0b101_1011_0110_1101_1011, 0x7ffff]);
    let narrow = common::passing_joined(&mut Meter::new(19), &[222], &sets[..1], seeds, &common::Threads(4));
    joined::sign(&narrow, 222, &common::members(sets[0]), 16, seeds).expect("signed");
    let made = common::passing_joined(&mut Meter::new(19), &[202, 204], &sets, seeds, &common::Threads(4));
    for (row, set) in [(202, sets[0]), (204, sets[1])] {
        joined::sign(&made, row, &common::members(set), 16, seeds).expect("signed");
    }
}

#[test]
#[ignore = "three minutes on 12 cores"]
fn a_share_of_version_two_past_half_of_q_repeats() {
    let head =
        "Glaze's key generation, version 2: one pass at 17 of 25 on ML-DSA-65, where shares pass q / 2.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/joined-long.txt"), head);
    let (list, set) =
        (glaze_joined::keys::List::new(&[213], &[]).unwrap(), 0b1_0110_1101_1011_0110_1101_1011);
    let both =
        glaze_keygen::lab::joined_share_and_rest(&list, &[7; 64], &[set], &common::Threads(12)).unwrap();
    let bytes: Vec<u8> = both.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("share and rest in one set on row 213", &bytes);
    v.finish();
}

/// The share of runs that fail the key check, with all sets at 7 of 10.
#[test]
#[ignore = "ten minutes on 12 cores"]
fn few_runs_fail_the_check() {
    for row in [201, 211, 223] {
        let run =
            |x| common::generate_joined(&mut Meter::new(10), &[row], &[], Seeds::Fixed("rates"), x, &Alone);
        let failed = (0..400).filter(|&x| run(x).is_err()).count();
        println!("row {row}: {failed} of 400 runs fail");
        assert!(failed < 20);
    }
}
