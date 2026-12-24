//! The copies that jobs of the check draw, by count. The example check prints it, and tests/draws.rs holds it to the walk.
use crate::class::Class;
use crate::rests::Job;
use crate::sets::{all, choose};

/// The copies of large sets that hold a party, these many further parties and any subset of so many more.
pub fn copies(class: &Class, with: usize, among: usize) -> usize {
    let sizes = (0..among + 1).map(|part| (with + part + 1, choose(among, part)));
    sizes.filter(|x| x.0 > class.small()).map(|(z, count)| count * class.kappa(z) as usize).sum()
}

/// The copies that these jobs of party i draw if they pass.
pub fn drawn(class: &Class, i: usize, jobs: &[Job]) -> usize {
    let each = |job: &Job| match *job {
        Job::Set(set) => copies(class, 0, class.n() - set.count_ones() as usize),
        Job::From(first) => {
            let above = all(class.n()) & !all(32 - first.leading_zeros() as usize) & !(1 << i);
            let (free, fixed) = (above.count_ones() as usize, first.count_ones() as usize);
            (0..class.m() - fixed).map(|s| choose(free, s) * copies(class, s, fixed)).sum()
        }
    };
    jobs.iter().map(each).sum()
}
