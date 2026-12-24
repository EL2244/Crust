//! Rime's descriptions and recovery data in each form, and confirmed data. Only honest bytes give a group or a signer.
#![no_main]
#[allow(dead_code)]
#[path = "../../rime/tests/common/mod.rs"]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::shaped::ShapedSigner;
use rime::{ClearGroup, ClearSigner, KeyGen, OpenSigner, Relay, Signer, Suite::*};

/// The seed of party 1.
type State = [u8; 32];

fn valid() -> (State, Vec<Vec<u8>>) {
    let (seeds, mut all) = (Seeds::Fixed("fuzz"), Vec::new());
    for suite in [Masked65, Flags65, Open65, Clear65, Seeded65, Estimates65, Shaped65, Stamped87, Plain87] {
        let (t, n) = if suite == Estimates65 { (3, 5) } else { (2, 3) };
        let (data, parties) =
            common::keygen(&mut Meter::new(n), suite, suite == Shaped65, t, n, seeds).unwrap();
        all.extend([parties[0].description.clone(), data]);
    }
    let signer = |i| Signer::recover(&seeds.get("seed", i, 0), &all[0], &all[1]).unwrap();
    let acks = [0, 1, 2].map(|i| signer(i).acknowledge(&[2; 32]).unwrap());
    all.push(rime::confirm(&all[0], &all[1], &acks).unwrap());
    (seeds.get("seed", 0, 0), all)
}

fn test(seed: &State, all: &[Vec<u8>], k: usize, bytes: Vec<u8>) {
    if k == 18 {
        return assert_eq!(rime::check_confirmed(&all[0], &bytes).is_ok(), bytes == all[k]);
    }
    let (d, data) = if k % 2 == 0 { (&bytes, &all[k + 1]) } else { (&all[k - 1], &bytes) };
    if k % 2 == 0 {
        let read = rime::description_row(d).is_ok();
        assert!(read || Relay::new(d).is_err() && KeyGen::start(seed, d, &[1; 32]).is_err());
    }
    let taken = [
        rime::group(d, data).is_ok(),
        ClearGroup::new(d, data).is_ok(),
        Signer::recover(seed, d, data).is_ok(),
        ShapedSigner::recover(seed, d, data).is_ok(),
        OpenSigner::recover(seed, d, data).is_ok(),
        ClearSigner::recover(seed, d, data).is_ok(),
    ];
    assert_eq!(taken.contains(&true), bytes == all[k], "{taken:?}");
}

crates_fuzz::target!(valid, test);
