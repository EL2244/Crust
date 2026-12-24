//! Shares of Frazil that are read: the points of f + 1 holders give the key, and the same reading of f points does not.
#[path = "../../../frazil/tests/common/mod.rs"]
mod common;

use attacks_frazil::{each, forges, inverse, outcome};
use common::World;
use frazil::profile::{Form, Profile};
use harness::{Meter, seed::Seeds};
use mldsa::{Q, ring};
use seed_engine::keys::Long;

/// Whether the values at lane 0 of the polynomials through the points of these holders sign.
fn read(w: &World, holders: &[usize]) -> bool {
    let weight = |j: usize| {
        let factor = |&l: &usize| {
            let at = l as u32 + 1;
            ring::mul(ring::sub(Q - 1, at), inverse(ring::sub(j as u32 + 1, at)))
        };
        holders.iter().filter(|&&l| l != j).map(factor).fold(1, ring::mul)
    };
    let mut s = vec![0; 1280];
    for &j in holders {
        let (by, points) = (weight(j), &w.parties[j].secrets().0.points().0[0]);
        s.iter_mut().zip(points.iter()).for_each(|(x, y)| *x = ring::add(*x, ring::mul(by, *y)));
    }
    let g = w.parties[0].group();
    forges(g.pk(), g.t(), &s)
}

#[test]
fn any_f_plus_one_shares_give_the_key() {
    let play = |&(t, n, f): &(usize, usize, usize)| {
        let p = Profile::row(Form::Three, t, n, f).unwrap();
        let w = World::with_no_dealer(&mut Meter::new(n), &p, Long::Aes, Seeds::Fixed("stores"));
        let sets = |size: u32| (0u32..1 << n).filter(move |s| s.count_ones() == size);
        let count = |size: usize| {
            let works = |s: &u32| read(&w, &seed_engine::program::members(*s));
            format!(
                "{} of {} sets of {size}",
                sets(size as u32).filter(works).count(),
                sets(size as u32).count()
            )
        };
        format!("{t} of {n}, f = {f}: the key from {}, and from {}", count(f + 1), count(f))
    };
    outcome("stores-shares", &each(&[(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2)], play));
}
