//! Keys of version 4: descriptions, signatures, altered messages and vectors.
#[allow(dead_code)]
mod common;
#[path = "common/joined.rs"]
mod joined;

use glaze_joined::form::Form;
use glaze_joined::keys::List;
use glaze_keygen::lab::formed as lab;
use glaze_keygen::run::formed::{KeyGen, Relay};
use glaze_keygen::store::formed;
use glaze_keygen::{Abort, Alone, run, store};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[global_allocator]
static WATCH: Watch = Watch;

const SEEDS: Seeds = Seeds::Fixed("formed");
const SET: [usize; 7] = [0, 1, 2, 3, 7, 8, 9];
const TWO: [u32; 2] = [0b0001111111, 0b1110001111];
const FORMS: [(u8, u8); 6] = [(1, 192), (1, 228), (2, 192), (2, 228), (3, 192), (3, 228)];

#[test]
fn a_key_takes_the_form_of_its_description_and_signs_in_it() {
    let mut names = Vec::new();
    for (form, row, sets) in FORMS.into_iter().flat_map(|f| [(f, 201, &TWO[..]), (f, 211, &[])]) {
        let made = common::passing_formed(&mut Meter::new(10), form, &[row], sets, SEEDS, &Alone);
        let (group, keys) = (joined::group(&made, row), joined::keys(&made, row, &SET));
        let want = Form { kind: form.0, level: form.1 };
        assert!(group.row.form == want && keys.iter().all(|k| k.form == want && k.serves(&group)));
        let sign = if form.0 == 1 { joined::sign } else { joined::sign_bound };
        sign(&made, row, &SET, 12, SEEDS).expect("signed");
        assert_eq!(made.stores[1].keys(&[(row, &SET)], &Alone).err(), Some(Abort::Refused));
        names.push(made.record.public().pk);
    }
    names.sort();
    names.dedup();
    assert_eq!(names.len(), 12);
}

#[test]
fn the_narrower_key_signs_on_the_grid() {
    let made = common::passing_formed(&mut Meter::new(10), (3, 192), &[223], &[], SEEDS, &Alone);
    joined::sign_bound(&made, 223, &SET, 6, SEEDS).expect("signed");
    // The other kinds refuse it.
    let keys: Vec<_> = (1..11).map(|i| store::enrol(&[i; 64])).collect();
    for kind in [1, 2] {
        let list = List::formed(Form { kind, level: 192 }, &[223], &[]).unwrap();
        assert_eq!(formed::describe(&list, &keys).err(), Some(Abort::Refused));
    }
}

#[test]
fn a_description_has_one_version_and_one_form() {
    let (own, good) = common::enrolled_formed((2, 228), &[202, 204], &[], SEEDS);
    let changed = |at: usize, to: u8| {
        let mut d = good.clone();
        d[at] = to;
        (KeyGen::start(&own[2], 2, &d, &[9; 32], 1, &[1; 64]).err(), Relay::new(&d).err())
    };
    assert_eq!((&good[..6], changed(0, 4)), (&[4, 228, 2, 2, 202, 204][..], (None, None)));
    // Other versions, levels and kinds, other rows, and the digest of the numbers.
    let bad = [
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 5),
        (1, 192),
        (1, 128),
        (2, 0),
        (2, 1),
        (2, 3),
        (2, 4),
        (4, 25),
        (5, 205),
    ];
    for (at, to) in bad.into_iter().chain([(10, good[10] ^ 1), (73, good[73] ^ 1)]) {
        assert_eq!(changed(at, to), (Some(Abort::Refused), Some(Abort::Refused)), "byte {at}");
    }
    for cut in [0, 3, 9, good.len() - 1] {
        assert_eq!(Relay::new(&good[..cut]).err(), Some(Abort::Malformed));
    }
    assert_eq!(Relay::new(&[&good[..], &[0]].concat()).err(), Some(Abort::Malformed));
    // Equal keys, keys that are cut at another place, a class with N = T, and a form under version 2.
    let (form, keys) =
        (Form { kind: 2, level: 192 }, (1..11).map(|i| store::enrol(&[i; 64])).collect::<Vec<_>>());
    let list = List::formed(form, &[201], &[]).unwrap();
    let (mut equal, mut cut) = (keys.clone(), keys.clone());
    equal[9] = keys[0].clone();
    let last = cut[0].pop().unwrap();
    cut[1].insert(0, last);
    let on = |keys: &[Vec<u8>]| formed::describe(&list, keys).err();
    assert_eq!((on(&keys), on(&equal), on(&cut)), (None, Some(Abort::Refused), Some(Abort::Malformed)));
    let all = List::formed(form, &[207], &[]).unwrap();
    assert_eq!(formed::describe(&all, &keys[..5]).err(), Some(Abort::Refused));
    let tossed = List::formed(Form::TOSSED, &[201], &[]).unwrap();
    assert!(store::formed::describe(&tossed, &keys).is_err());
    for (kind, level) in FORMS {
        let list = List::formed(Form { kind, level }, &[201], &[]).unwrap();
        assert_eq!(store::describe_joined(&list, &keys).is_ok(), (kind, level) == (1, 192));
    }
}

#[test]
fn the_calls_of_a_version_refuse_the_other() {
    let new = common::passing_formed(&mut Meter::new(10), (1, 192), &[211], &TWO, SEEDS, &Alone);
    let old = common::passing_joined(&mut Meter::new(10), &[211], &TWO, SEEDS, &Alone);
    let own = SEEDS.get("party", 0, 0);
    assert!(run::KeyGen::start(&own, 0, &new.description, 1, &[1; 64]).is_err());
    assert!(KeyGen::start(&own, 0, &old.description, &[9; 32], 1, &[1; 64]).is_err());
    assert!(run::Relay::new(&new.description).is_err() && Relay::new(&old.description).is_err());
    for (d, s) in [(&new, &new), (&new, &old), (&old, &new), (&old, &old)] {
        let (kid, [record, certificate]) = (s.record.kid(), &s.strings);
        let four = [
            formed::load(&d.description, (kid, 1), &s.disk, certificate).is_ok(),
            formed::verify(&d.description, kid, record, certificate).is_ok(),
            formed::name(&d.description, record).is_ok(),
        ];
        let two = [
            store::load(&d.description, (kid, 1), &s.disk, certificate).is_ok(),
            store::verify(&d.description, kid, record, certificate).is_ok(),
            store::name(&d.description, record).is_ok(),
        ];
        let (same, fresh) = (d.record.kid() == kid, d.description[0] == 4);
        assert_eq!((four, two), ([same && fresh; 3], [same && !fresh; 3]));
    }
    // Tables that were installed in another form give no group.
    let (public, file) = (new.record.public(), vec![0; glaze::centred::FILE_BYTES]);
    for (kind, serves) in [(1, true), (2, false)] {
        let list = List::formed(Form { kind, level: 192 }, &[211], &[]).unwrap();
        let bd = glaze::centred::digest(&public.rho, &file);
        let bd = glaze_joined::install::kept_digest(&list.row(211).unwrap(), &bd);
        let kept = glaze::centred::Passed { row: 211, bd, pd: [0; 64] };
        let tables = glaze_joined::install::install(&public, &list, 211, &file, Some(kept)).unwrap();
        assert_eq!(new.record.joined_group(tables).is_ok(), serves);
    }
}

#[test]
fn each_change_is_refused_or_borne() {
    for kind in [2, 3] {
        let run = |meter: &mut Meter, seeds| {
            let enrolled = common::enrolled_formed((kind, 192), &[201], &TWO, seeds);
            let made = common::generate_formed(meter, &enrolled, seeds, 0, &Alone)?;
            joined::sign_bound(&made, 201, &SET, 6, seeds).expect("signed");
            Ok::<(), String>(())
        };
        campaign(|| Meter::new(10), run).assert_clean();
    }
}

/// A whole run, with the keys of the set 0b1110001111.
fn whole(v: &mut Vectors, name: &str, form: (u8, u8), row: u8, sets: &[u32]) {
    let (mut meter, seeds) = (Meter::new(10).with_transcript(), Seeds::Fixed("vectors"));
    let made = common::passing_formed(&mut meter, form, &[row], sets, seeds, &Alone);
    v.digest(&format!("{name} description"), &made.description);
    v.bytes(&format!("{name} messages"), &meter.transcript());
    v.bytes(&format!("{name} kid"), made.record.kid());
    v.digest(&format!("{name} public key"), &made.record.public().pk);
    v.digest(&format!("{name} string of party 1"), &made.disk);
    let keys = joined::keys(&made, row, &SET);
    let bytes = |x: &[[i64; 256]]| x.iter().flatten().flat_map(|y| y.to_le_bytes()).collect::<Vec<_>>();
    v.digest(&format!("{name} share"), &bytes(&keys[1].share));
    v.digest(&format!("{name} rest"), &bytes(&keys[1].tested.rest.x));
    v.digest(&format!("{name} kappa"), &bytes(&[keys[1].tested.kappa]));
    v.digest(&format!("{name} pair keys"), keys[1].pairs.as_flattened());
}

#[test]
fn vectors_repeat() {
    let head =
        "Glaze's key generation, version 4, as in runs.txt. The digest of the build is 32 bytes of value 4.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/formed.txt"), head);
    for (form, row) in FORMS.into_iter().flat_map(|f| [(f, 203), (f, 213)]).chain([((3, 192), 221)]) {
        let description = common::enrolled_formed(form, &[row], &[], SEEDS).1;
        v.bytes(&format!("cd of row {row} alone, kind {}, level {}", form.0, form.1), &description[9..73]);
    }
    let list = List::formed(Form { kind: 3, level: 192 }, &[212], &[]).unwrap();
    let both =
        glaze_keygen::lab::joined_share_and_rest(&list, &[7; 64], &[0x1fff], &common::Threads(4)).unwrap();
    let bytes: Vec<u8> = both.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("kind 3, share and rest in one set on row 212", &bytes);
    let (own, description) = common::enrolled_formed((3, 192), &[212], &[], SEEDS);
    let [psi, op] = lab::pinned(&description, &own[0], &[7; 64], &common::Threads(4)).unwrap();
    v.digest("kind 3, psi on row 212", &psi);
    v.digest("kind 3, contribution on row 212", &op);
    let (own, other) = common::enrolled_formed((3, 192), &[202], &[], SEEDS);
    let [psi, op] = lab::pinned(&other, &own[0], &[7; 64], &common::Threads(4)).unwrap();
    v.digest("kind 3, psi on row 202", &psi);
    v.digest("kind 3, contribution on row 202", &op);
    let picked = |l: u64| {
        let (mut op, x) = (Vec::new(), |c: u64| c + 4096 * l);
        let low: Vec<u32> = (0..2816).map(|c| (7 * x(c) + l) as u32 % 64).collect();
        let image: Vec<u32> = (0..1536).map(|c| (104_729 * x(c) % 8_380_417) as u32).collect();
        pingo::wire::pack(&low, 6, &mut op);
        op.extend((0..2816).flat_map(|c| ((7919 * x(c) % (1 << 20)) as i32 - (1 << 19)).to_le_bytes()));
        pingo::wire::pack(&image, 23, &mut op);
        op
    };
    let sums = lab::summed(&description, &(0..19).map(picked).collect::<Vec<_>>()).unwrap();
    v.digest("kind 3, step 11 on row 212", &sums);
    let list = List::formed(Form { kind: 3, level: 192 }, &[211], &[]).unwrap();
    let all = glaze_keygen::lab::formed::rests(&list, &[7; 64]).unwrap();
    let bytes: Vec<u8> = all.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("kind 3, all rests on row 211", &bytes);
    let record = common::formed_on_large_paths(Seeds::Fixed("vectors"));
    v.digest("kind 3, record of the key for tests", &record);
    whole(&mut v, "kind 2, level 228, 7 of 10 on 65, all sets", (2, 228), 211, &[]);
    whole(&mut v, "kind 3, level 192, 7 of 10 on 65, all sets", (3, 192), 211, &[]);
    whole(&mut v, "kind 3, level 228, 7 of 10 on 87, two sets", (3, 228), 201, &TWO);
    v.finish();
}

#[test]
#[ignore = "some minutes on 12 cores"]
fn vector_a_recentred_key_on_the_grid_signs_at_both_sizes() {
    let head =
        "Glaze's key generation, version 4: a run of kind 3 at 13 of 19 on ML-DSA-87, as in formed.txt.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/formed-long.txt"), head);
    let (sets, seeds) = ([0b101_1011_0110_1101_1011, 0x7ffff], Seeds::Fixed("vectors"));
    let mut meter = Meter::new(19).with_transcript();
    let made = common::passing_formed(&mut meter, (3, 192), &[202, 204], &sets, seeds, &common::Threads(4));
    v.digest("description", &made.description);
    v.bytes("messages", &meter.transcript());
    v.bytes("kid", made.record.kid());
    v.digest("public key", &made.record.public().pk);
    v.digest("string of party 1", &made.disk);
    v.finish();
    for (row, set) in [(202, sets[0]), (204, sets[1])] {
        joined::sign_bound(&made, row, &common::members(set), 16, seeds).expect("signed");
    }
}
