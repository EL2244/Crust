//! Bytes of the run of pair keys and of the set-up of keys of three, and of what a holder stores, at three sizes.
//! Sent and received are the most over all holders. The lists of ML-KEM keys come from the callers and are not counted.
//! cargo run --release -p frazil-large --example setup
#[path = "../tests/common/mod.rs"]
mod common;

use common::{dealt, recorded};
use frazil_large::key::{GROUP_BYTES, VECTOR_BYTES};
use frazil_large::profile::Profile;
use harness::meter::Phase::Keygen;
use harness::{Meter, seed::Seeds};

fn main() {
    println!(
        "T of N: pair keys sent, received, stored | keys of three add | a share, its points and its group"
    );
    for (t, n, f) in [(17, 25, 8), (34, 50, 16), (67, 100, 33)] {
        let (p, seeds) = (Profile::row(t, n, f).expect("a row"), Seeds::Run(0));
        let (mut two, mut three) = (Meter::new(n), Meter::new(n));
        let (keys, holders) = recorded(&mut two, &p, seeds);
        let groups = recorded(&mut three, &p.on_groups(), seeds).0;
        let (a, b) = (two.of(Keygen), three.of(Keygen));
        let most = |x: &[u64]| *x.iter().max().unwrap();
        let more = |x: &[u64], y: &[u64]| x.iter().zip(y).map(|(u, v)| u - v).max().unwrap();
        let stored = [keys[0].encode().len(), groups[0].encode().len()];
        let share = dealt(&p, &holders, &keys, seeds)[0].encode().len();
        println!(
            "{t} of {n}: {}, {}, {} | {}, {}, {} | {share}, {VECTOR_BYTES}, {GROUP_BYTES}",
            most(&a.sent),
            most(&a.received),
            stored[0],
            more(&b.sent, &a.sent),
            more(&b.received, &a.received),
            stored[1] - stored[0],
        );
    }
}
