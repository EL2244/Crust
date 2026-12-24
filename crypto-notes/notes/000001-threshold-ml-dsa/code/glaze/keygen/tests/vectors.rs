//! The digest of the numbers of each class, and whole runs on fixed seeds: the digest of each public string, of all
//! messages and of one party's keys, and a signature. WRITE_VECTORS=1 writes the file again.
#[allow(dead_code)]
mod common;
#[path = "common/pinned.rs"]
mod pinned;

use glaze_keygen::store;
use harness::vectors::Vectors;

#[test]
fn runs_repeat() {
    let head =
        "Glaze's key generation on the harness's fixed seeds. The second member of the set gives the keys.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    let keys: Vec<_> = (1..26).map(|i| store::enrol(&[i; 64])).collect();
    for row in glaze::list::ROWS.iter().filter(|r| r.centred() && r.n > r.t) {
        let description = store::describe(&common::list(&[row.number], &[]), 192, &keys[..row.n]).unwrap();
        v.bytes(&format!("cd of the list of row {} alone", row.number), &description[8..72]);
    }
    pinned::run(&mut v, "5 of 7, all sets", &[1, 101], &[], 0b1101101);
    pinned::run(&mut v, "5 of 7, two sets", &[1, 101], &[0b11111, 0b1101101], 0b1101101);
    pinned::run(&mut v, "7 of 10, all sets", &[3, 103], &[], 0b1110001111);
    pinned::run(&mut v, "8 of 12, all sets", &[4, 104], &[], 0b111011010110);
    for row in [7, 25] {
        let draws = glaze_keygen::lab::draws(&common::list(&[row], &[]), &[7; 64]).unwrap();
        let bytes: Vec<u8> = draws.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
        v.digest(&format!("draws on row {row}"), &bytes);
    }
    for row in [1, 4] {
        let rests = glaze_keygen::lab::rests(&common::list(&[row], &[]), &[7; 64]).unwrap();
        let bytes: Vec<u8> = rests.iter().flatten().flat_map(|x| x.to_le_bytes()).collect();
        v.digest(&format!("all rests on row {row}"), &bytes);
        // The direct sums give the same rests, in the order of the idle sets.
        let (n, idle) = if row == 1 { (7, 2) } else { (12, 4) };
        let mut sets: Vec<u32> =
            (0..1 << n).filter(|s: &u32| s & 1 == 1 && s.count_ones() == n - idle).collect();
        sets.sort_by_key(|s| common::members(!s & ((1 << n) - 1)));
        let both = glaze_keygen::lab::share_and_rest(
            &common::list(&[row], &[]),
            &[7; 64],
            &sets,
            &glaze_keygen::Alone,
        );
        assert!(both.unwrap().chunks(22).flat_map(|x| &x[11..]).eq(rests.iter()));
    }
    let record = common::on_large_paths(harness::seed::Seeds::Fixed("vectors")).0;
    v.digest("5 of 7, recentred for tests (feature lab), record", &record);
    v.finish();
}
