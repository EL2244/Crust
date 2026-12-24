//! What the plays against the aggregates share: their report, a pool of threads, and linear algebra over GF(2).
#![forbid(unsafe_code)]
use rayon::prelude::*;

/// Prints an outcome for tools/variants.py. Outside that script, the outcome must be the one given for the crates as
/// they are built.
pub fn report(play: &str, outcome: &str, as_built: &str) {
    println!("play: {play}: {outcome}");
    if std::env::var_os("PLAY_REPORT").is_none() {
        assert_eq!(outcome, as_built, "{play}")
    }
}

/// Runs the jobs of a registration on all threads.
pub struct Pool;
impl aggregate_verify::Runner for Pool {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        (0..jobs).into_par_iter().for_each(f)
    }
}

/// A set of the vectors whose sum over GF(2) is the target, by rising number. A zero target asks for a set that is not
/// empty.
pub fn sum_to(target: &[u64], vectors: impl IntoIterator<Item = Vec<u64>>) -> Option<Vec<usize>> {
    let add = |a: &mut Vec<u64>, b: &[u64]| {
        a.resize(a.len().max(b.len()), 0);
        a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y)
    };
    let lowest = |v: &[u64]| v.iter().position(|w| *w != 0).map(|i| (i, v[i].trailing_zeros()));
    let members = |set: &[u64]| (0..64 * set.len()).filter(|i| set[i / 64] >> (i % 64) & 1 == 1).collect();
    // Each entry holds a vector, and the set of given vectors that sums to it.
    let mut basis: Vec<(Vec<u64>, Vec<u64>)> = Vec::new();
    let reduce = |basis: &[(Vec<u64>, Vec<u64>)], v: &mut Vec<u64>, set: &mut Vec<u64>| {
        for (b, from) in basis {
            let (i, bit) = lowest(b).unwrap();
            if v[i] >> bit & 1 == 1 {
                add(v, b);
                add(set, from)
            }
        }
    };
    for (i, mut v) in vectors.into_iter().enumerate() {
        let mut set = vec![0; i / 64 + 1];
        set[i / 64] = 1 << (i % 64);
        reduce(&basis, &mut v, &mut set);
        match (lowest(&v), lowest(target)) {
            (Some(_), _) => basis.push((v, set)),
            (None, None) => return Some(members(&set)),
            (None, Some(_)) => (),
        }
    }
    let (mut rest, mut set) = (target.to_vec(), Vec::new());
    reduce(&basis, &mut rest, &mut set);
    (lowest(target).is_some() && lowest(&rest).is_none()).then(|| members(&set))
}
