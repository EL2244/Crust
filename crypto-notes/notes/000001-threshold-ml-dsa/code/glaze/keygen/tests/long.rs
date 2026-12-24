//! Runs of some minutes: cargo test -p glaze-keygen --test long -- --ignored
#[allow(dead_code)]
mod common;
#[path = "common/pinned.rs"]
mod pinned;

use common::glaze_run;
use glaze_keygen::Alone;
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;

#[test]
#[ignore = "eight minutes on 12 cores, and about 2.4 GB"]
fn a_recentred_key_on_ml_dsa_87_repeats() {
    let head = "Glaze's key generation at 13 of 19, as in runs.txt, and two passes at 17 of 25.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/long.txt"), head);
    pinned::run(&mut v, "13 of 19 on 87, two sets", &[25, 118, 119], &[0x1fff, 0x7ffff], 0x7ffff);
    let rests = glaze_keygen::lab::rests(&common::list(&[9, 10], &[]), &[7; 64]).unwrap();
    let bytes: Vec<u8> = rests.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("all rests on rows 9 and 10", &bytes);
    // The first program gives the same rests: the sets with three idle parties in order, and then all parties.
    let all = (1u32 << 19) - 1;
    let idle = (1..19)
        .flat_map(|a| (a + 1..19).flat_map(move |b| (b + 1..19).map(move |c| 1 << a | 1 << b | 1 << c)));
    let sets: Vec<u32> = idle.map(|x: u32| all ^ x).chain([all]).collect();
    let list = common::list(&[9, 10], &[]);
    let both = glaze_keygen::lab::share_and_rest(&list, &[7; 64], &sets, &common::Threads(12)).unwrap();
    assert!(both.chunks(22).flat_map(|x| &x[11..]).eq(rests.iter()));
    let (list, set) = (common::list(&[26], &[]), 0b1_0110_1101_1011_0110_1101_1011);
    let both = glaze_keygen::lab::share_and_rest(&list, &[7; 64], &[set], &common::Threads(12)).unwrap();
    let bytes: Vec<u8> = both.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("share and rest in one set on row 26", &bytes);
    // On row 12 values of a share pass 3 q / 2, and Keys returns their centred residues.
    let list = common::list(&[12], &[]);
    let both = glaze_keygen::lab::share_and_rest(&list, &[7; 64], &[set], &common::Threads(12)).unwrap();
    let (q, kept) = (glaze::params::Q, glaze_keygen::lab::as_kept(&both[..11]));
    let pairs = || both.iter().flatten().zip(kept.iter().flatten());
    assert!(pairs().any(|(x, _)| 2 * x > 3 * q) && pairs().any(|(x, _)| 2 * x < -3 * q));
    assert!(pairs().all(|(x, y)| (x - y) % q == 0 && 2 * y.abs() < q));
    let bytes: Vec<u8> = kept.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
    v.digest("share modulo q in this set on row 12", &bytes);
    v.finish();
}

#[test]
#[ignore = "three minutes, for the file and its test"]
fn two_sets_of_five_of_seven_sign_under_a_new_file() {
    let (mut meter, seeds) = (Meter::new(7), Seeds::Fixed("centred"));
    let made = common::passing(&mut meter, &common::list(&[1], &[]), seeds, &Alone);
    let group = made.centred(1, 8);
    for (pool, set) in [(0, [0, 1, 2, 3, 4]), (1, [0, 2, 4, 5, 6])] {
        let mut signers = common::signers(&group, made.keys(1, &set, &Alone).unwrap());
        let pre = common::pool(&mut meter, &group, &mut signers, &set, 12, seeds, pool).unwrap();
        let sig = glaze_run::sign(&mut meter, &group, &mut signers, &set, &pre, &mut 0, b"m", seeds, pool);
        harness::stock::assert_verifies(&group.public().pk, &[], b"m", &sig.unwrap());
    }
}
