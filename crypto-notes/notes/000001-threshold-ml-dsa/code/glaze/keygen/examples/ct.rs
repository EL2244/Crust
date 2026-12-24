//! One run for the check of secrets (code/ct.sh): key generation at 5 of 7 for two listed sets and, with jobs on
//! threads, for all sets, a signer on the keys of each form, two runs of version 2 and four of version 4 at 7 of 10 under the feature joined, a run on the paths of large keys, with recentring and sums
//! over subsets, and draws on ML-DSA-87. The harness marks each seed secret, and it opens each message of a party.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;
#[cfg(feature = "groups")]
#[allow(dead_code)]
#[path = "../tests/common/groups.rs"]
mod groups;

use glaze_keygen::{Alone, Workers, lab};
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let seeds = Seeds::Fixed("ct");
    for (sets, workers) in [(&[0b11111, 0b1101101][..], &Alone as &dyn Workers), (&[], &common::Threads(2))] {
        let made = common::passing(&mut Meter::new(7), &common::list(&[1, 101], sets), seeds, workers);
        let mut keys = made.stores[3].keys(&[(101, &[0, 2, 3, 5, 6])], workers).expect("a listed set");
        let group = made.record.group(101, None).expect("a plain row");
        glaze::session::Signer::new(group, keys.take(0).expect("a key"));
    }
    #[cfg(feature = "joined")]
    for sets in [&[0b1111111][..], &[]] {
        let made = common::passing_joined(&mut Meter::new(10), &[201], sets, seeds, &Alone);
        let mut keys =
            made.stores[3].joined_keys(&[(201, &[0, 1, 2, 3, 4, 5, 6])], &Alone).expect("a listed set");
        keys.take(0).expect("a key");
    }
    #[cfg(feature = "joined")]
    for (kind, row, sets) in [(2, 201, &[0b1111111][..]), (3, 201, &[0b1111111]), (3, 211, &[])] {
        let made = common::passing_formed(&mut Meter::new(10), (kind, 192), &[row], sets, seeds, &Alone);
        let mut keys =
            made.stores[3].joined_keys(&[(row, &[0, 1, 2, 3, 4, 5, 6])], &Alone).expect("a listed set");
        keys.take(0).expect("a key");
    }
    #[cfg(feature = "joined")]
    common::formed_on_large_paths(seeds);
    #[cfg(feature = "groups")]
    groups::passing(&mut Meter::new(10), &groups::steps::class(&[148], &[0b1111111]), seeds, &Alone);
    common::on_large_paths(seeds);
    lab::draws(&common::list(&[25], &[]), &seeds.get("draws", 0, 0)).expect("draws");
    println!("keys certified, and draws on ML-DSA-87");
}
