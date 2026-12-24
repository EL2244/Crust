//! Threads for the maker, and Glaze's coordinator and dealers.
use glaze::session::Signer;
use glaze_centred::{Basis, Job, Workers};
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

#[allow(dead_code)]
#[path = "../../../core/tests/common/mod.rs"]
pub mod glaze_run;

/// Runs each job on a thread of its own.
pub struct Threads(pub usize);

impl Workers for Threads {
    fn count(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
    }
}

/// Deals a key at 8 of 8, makes and installs a file for it, and signs once. It gives the key, the basis and the
/// signature.
pub fn make_and_sign(seeds: Seeds) -> (glaze_run::Listed, Basis, Vec<u8>) {
    let deal = |s| glaze_run::Listed::deal_from(&[17], &seeds.get("deal", 0, s), &[], 1).ok();
    let key = (0..8).find_map(deal).expect("a key");
    let mut basis = Basis::make(&key.public(), &Threads(8)).expect("a basis");
    let mut group = None;
    let made = basis.file(&ct::open(seeds.get("maker", 0, 0)), &Threads(8), |bytes| {
        group = key.group(17, Some((bytes, None))).ok();
        group.is_some()
    });
    made.expect("a file passes");
    let g = Arc::new(group.expect("a group"));
    let mut signers: Vec<Signer> = key.keys(17).into_iter().map(|k| Signer::new(g.clone(), k)).collect();
    let (mut meter, set): (Meter, Vec<usize>) = (Meter::new(8), (0..8).collect());
    let pre = glaze_run::prepare(&mut meter, &g, &mut signers, &set, 16, seeds, 0).expect("a pool");
    let sig =
        glaze_run::sign(&mut meter, &g, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0).expect("signed");
    harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig);
    (key, basis, sig)
}
