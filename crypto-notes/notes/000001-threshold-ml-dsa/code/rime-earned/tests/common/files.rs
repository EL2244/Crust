//! Files: the stored one, which fits the keys of the rows from 96 to 206, and new ones from Glaze's maker.
use glaze::fips::Public;
use glaze::params::Format;
use glaze_centred::{Basis, Job, Workers};

/// Runs each job on a thread of its own, or all in turn.
struct Threads(usize);
impl Workers for Threads {
    fn count(&self) -> usize {
        self.0
    }
    fn run(&self, jobs: Vec<Job<'_>>) {
        if self.0 == 1 {
            return jobs.into_iter().for_each(|job| job());
        }
        std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
    }
}

/// Glaze's file for the seed of 32 bytes of value 1.
pub fn stored() -> Vec<u8> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/reference/glaze-centred-reduced.bin");
    std::fs::read(path).expect("the stored file")
}
/// A new file for a public key that the test accepts. The maker reads one entry of the matrix, which both formats share.
pub fn make(pk: &[u8], threads: usize, passes: impl FnMut(&[u8]) -> bool) -> Vec<u8> {
    let zero = [[0; 256]; 6];
    let public = Public::from_parts(Format::MlDsa65, pk[..32].try_into().expect("rho"), &zero, &zero);
    let mut basis = Basis::make(&public, &Threads(threads)).expect("a basis");
    basis.file(&[0; 32], &Threads(threads), passes).expect("a file")
}
/// The file of zeros with the short vector 1, which centres nothing.
pub fn unit() -> Vec<u8> {
    let mut out = vec![0; 619_072];
    out[618_304] = 1;
    out
}
