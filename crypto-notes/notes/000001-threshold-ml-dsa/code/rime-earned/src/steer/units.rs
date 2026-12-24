//! Tests of the search.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, below};

/// The named index meets the bound under Off, and no other turn under the same centre scores less.
fn the_search_finds_the_least_score(g: &mut Group, stored: &[u8]) {
    let file = File::install(g, stored).unwrap();
    let (steering, mut named) = (Steering::new(g, &file), 0);
    for n in 0..6 {
        let base = below(&[n], g.row.places(), |p| 16 * g.row.steps(p));
        let score = |e| view::score(&g.row, &view::gains(&g.row, &base, &file.off(g, e, &base).o));
        if let Some(e) = steering.steer(g, &file, &base) {
            named += 1;
            for from in [e / 512 * 512, 512 * (3 + 20 * u16::from(n)), 512 * 127] {
                assert!(score(e) <= g.row.s0 && (from..=from + 511).all(|x| score(x) >= score(e)));
            }
        }
    }
    assert!(named >= 4);
    // Under a wider bound more indices pass, and the search still names one of least score.
    let base = below(&[0], g.row.places(), |p| 16 * g.row.steps(p));
    let first = steering.steer(g, &file, &base);
    g.row.s0 += g.row.s0 / 20;
    assert!(first.is_some() && Steering::new(g, &file).steer(g, &file, &base) == first);
    g.row.s0 /= 2;
    let base = below(b"x", g.row.places(), |p| 16 * g.row.steps(p));
    assert_eq!(Steering::new(g, &file).steer(g, &file, &base), None);
}

pub const KEYED: &[(&str, Keyed)] = &[("the_search_finds_the_least_score", the_search_finds_the_least_score)];
