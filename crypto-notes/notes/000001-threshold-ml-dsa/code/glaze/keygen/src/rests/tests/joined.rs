//! Version 2: the check on its rows, and the share modulo its prime.
use super::*;
use crate::joined::centre;
use glaze_joined::rows::RESPONSE_PRIME;
use glaze_joined::wire::prime;
use glaze_joined::{keys, rows};

#[allow(dead_code, clippy::duplicate_mod)]
#[path = "../../../../joined/tests/common/mod.rs"]
mod steps;

fn made(c: &Class, name: u8, asked: &[u32]) -> Direct {
    direct(&Source::new(c, &[1; 64], &[2; 64], 3), &seeds(c, name), asked, &Three).unwrap()
}

fn scaled(rest: &[Int], by: i64) -> Vec<Int> {
    rest.iter().map(|p| p.map(|v| (v * by + 5000).div_euclid(10_000))).collect()
}

/// The check is the one that a load runs: both change their verdict at one length of the rest, where the numbers of
/// the score would still pass, and both refuse half of a rest.
#[test]
fn the_check_is_that_of_the_row() {
    let (c, row) = (class(&[211]), rows::row(211).unwrap());
    let made = made(&c, 1, &[0b1111111, 0b1110001111]);
    for x in 0..2 {
        let rest = |by| key::Rest { x: scaled(made.rest(x), by), scale: 12 };
        let (mut fits, mut fails) = (10_000, 14_000);
        while fails - fits > 1 {
            let by = (fits + fails) / 2;
            let verdict = passes(&c, 7, &rest(by).x);
            assert_eq!(verdict, keys::tested(&row, rest(by)).is_ok());
            *(if verdict { &mut fits } else { &mut fails }) = by;
        }
        assert!(key::design(&row.core, &rows::follows(&row).score, &rest(fails)).is_ok());
        assert!(fits_alone(&c, 0, &rest(5000)) && !passes(&c, 7, &rest(5000).x));
        assert!(keys::tested(&row, rest(5000)).is_err());
    }
}

fn fits_alone(c: &Class, x: usize, rest: &key::Rest) -> bool {
    fits(&c.rows[x], rest)
}

/// Each row of a list reads its own numbers: the rest for all signers passes, and fails when it is longer by three
/// tenths, which the bound of the row for 13 signers would pass. Half of the rest for 13 signers is too short for its
/// row, and not for the other.
#[test]
fn each_row_reads_its_own_numbers() {
    let (c, asked) = (class(&[202, 204]), [0x1fff, 0x7ffff]);
    let made = made(&c, 2, &asked);
    assert!(check(&c, &asked, &made, &Three).is_ok());
    let long = key::Rest { x: scaled(made.rest(1), 13_000), scale: 420 };
    assert!(!passes(&c, 19, &long.x) && fits_alone(&c, 0, &long));
    let half = key::Rest { x: scaled(made.rest(0), 5000), scale: 420 };
    assert!(!passes(&c, 13, &half.x) && fits_alone(&c, 0, &half));
    assert!(!crate::joined::thin(&c.rows[1], &half));
}

/// At 13 of 19 on ML-DSA-65 a share passes half of the prime, and version 2 gives the centred residue of the integers
/// of version 1. Three shares that move past q / 2 sign modulo the prime, and not modulo q, where unmoved ones sign.
#[test]
fn a_long_share_is_centred_modulo_the_prime() {
    let (whole, kept) = (made(&class(&[7]), 3, &[0x1fff]), made(&class(&[212]), 3, &[0x1fff]));
    let residue = |x: i64| prime::centre(x.rem_euclid(RESPONSE_PRIME) as u32);
    assert!(whole.share(0).iter().zip(kept.share(0)).all(|(a, b)| a.map(residue) == *b));
    assert!(whole.share(0) != kept.share(0) && whole.rest(0) == kept.rest(0));
    let edges = [524_286, 524_287, -524_287, 1 << 22, -(1 << 40), (1 << 41) - 1];
    let mut edge = [core::array::from_fn(|c| edges[c % 6])];
    centre(&mut edge);
    assert_eq!(edge[0], core::array::from_fn(|c| residue(edges[c % 6])));
    for (moved, modulo_q, signs) in [(1, false, true), (1, true, false), (0, true, true)] {
        let (group, mut keys) = steps::run::small(5, 2, 0);
        let (q, half) = (ring::Q as i64, ring::Q as i64 / 2);
        for (x, by) in [(0, 2 * q + half), (1, -q - half), (2, -q)] {
            keys[x].share.iter_mut().flatten().for_each(|v| *v += moved * by);
            if modulo_q {
                settle(&mut keys[x].share);
                keys[x].share.iter_mut().flatten().for_each(|v| *v = ring::centre(*v as u32) as i64);
            }
            centre(&mut keys[x].share);
        }
        let seeds = harness::seed::Seeds::Fixed("long share");
        assert_eq!(steps::run::short(&mut harness::Meter::new(5), &group, keys, seeds).is_ok(), signs);
    }
}
