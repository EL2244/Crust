//! The plain module beside a second form, not an independent one, on random and hostile inputs. The test also
//! runs with a planted change, and must see it.

use crate::rules::{self, Role, Verdicts};
use rand::{RngExt as _, SeedableRng, rngs::StdRng};
use std::collections::BTreeSet;

/// Runs `agree` on many seeds, on the true twin and on the planted one.
fn compare(agree: impl Fn(&mut StdRng, bool) -> bool) {
    let run = |plant| (0..400).all(|seed| agree(&mut StdRng::seed_from_u64(seed), plant));
    assert!(run(false), "the forms differ");
    assert!(!run(true), "the planted change was not seen");
}

#[test]
fn roles_and_verdicts() {
    compare(|rng, plant| {
        let mut role = || match (rng.random_range(0..3), rng.random_range(0..3u32)) {
            (0, _) => None,
            (kind, index) => Some((kind == 1, index)),
        };
        let (main, side) = (role(), role());
        let keeps = rng.random();
        let alt = match (main, side) {
            (Some((true, index)), Some((true, _))) => Some((true, index)),
            (Some(known), Some(_)) if keeps => Some((true, known.1)),
            (Some(known), _) | (None, Some(known)) => Some((false, known.1)),
            (None, None) => None,
        };
        let plain = |role: Option<(bool, u32)>| {
            role.map(|(signs, index)| if signs { Role::Signer(index) } else { Role::Member(index) })
        };
        let lib = rules::role(plain(main), plain(side), keeps).map(|role| match role {
            Role::Signer(index) => (true, index),
            Role::Member(index) => (false, index),
        });
        let apart = matches!((main, side), (Some(a), Some(b)) if a.1 != b.1);

        let mut list =
            |most| (0..rng.random_range(0..most)).map(|_| rng.random_range(0..8u32)).collect::<Vec<_>>();
        let (votes, malformed) = (list(9), list(2));
        let a = Verdicts { passed: list(9), failed: list(3) };
        let b = Verdicts { passed: list(9), failed: list(3) };
        let main_ok: BTreeSet<_> = a.passed.iter().collect();
        let side_ok: BTreeSet<_> = b.passed.iter().collect();
        let invalid: BTreeSet<_> = a.failed.iter().chain(&b.failed).chain(&malformed).collect();
        let passes = |i| main_ok.contains(i) && (plant || side_ok.contains(i)) && !invalid.contains(i);
        let verdicts = (votes.iter().map(passes).collect(), invalid.iter().map(|i| **i).collect());
        lib == alt
            && rules::one_place(plain(main), plain(side)) != apart
            && rules::judge(&votes, &a, &b, &malformed) == verdicts
    });
}
