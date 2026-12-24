//! Tests of nonces.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, places};

fn parts(x: &Nonce) -> (Vec<SignedPoly>, Vec<SignedPoly>) {
    (x.y.0.to_vec(), x.n.0.to_vec())
}

fn a_nonce_lies_on_its_grids_and_reads_its_own_streams(g: &mut Group, _stored: &[u8]) {
    let (x, other) = (draw(g, &[1; 64], 0).unwrap(), draw(g, &[1; 64], 1).unwrap());
    let u = image(g, &x.y.0);
    for p in 0..g.row.places() {
        let (s, i, l) = (p / 256, p % 256, g.row.steps(p));
        assert_eq!(u.0[s][i] as i32 + x.n.0[s][i], point(x.k.0[s][i].into(), CELL / l, 16 * l));
    }
    assert!(x.y.0[..] != other.y.0[..] && parts(&x) != parts(&draw(g, &[2; 64], 0).unwrap()));
    // Each row of a kept draw rounds on the stream that names it.
    let kept = (0..DRAWS).find(|&r| attempt(g, &[1; 64], 0, r, &mut draw(g, &[1; 64], 0).unwrap())).unwrap();
    for s in 0..g.row.k2() {
        let (b, grid) =
            (bytes(&[1; 64], COARSE, 0, kept, s as u8, 3072), if s == 0 { &g.wide } else { &g.coarse });
        assert!(
            (0..256).all(|i| grid.round(u.0[s][i].into(), coin(&b.0, 12 * i)) == (x.k.0[s][i].into(), 0))
        );
    }
    let set = places(&g.row, 2);
    let refine = |j: u16| {
        let mut y = draw(g, &[1; 64], 0).unwrap();
        (finer(g, &[1; 64], j, &mut y, &set).0.0.to_vec(), parts(&y).1)
    };
    let (r, n) = refine(0);
    assert!(refine(1).0 != r);
    for p in 0..g.row.places() {
        let (s, i) = (p / 256, p % 256);
        match (0..set.at.len()).find(|&a| set.place(a) == p) {
            None => assert_eq!(n[s][i], x.n.0[s][i]),
            Some(a) => {
                let at = r[a] + g.row.ratio as i32 * i32::from(x.k.0[s][i]);
                assert_eq!(
                    u.0[s][i] as i32 + n[s][i],
                    point(at, g.row.fine_step(), 16 * g.row.l * g.row.ratio)
                );
            }
        }
    }
}

fn a_centre_beyond_either_end_of_the_turn_comes_back(g: &mut Group, _stored: &[u8]) {
    let (step, turn) = (g.row.coarse_step() as i32, 16 * g.row.l as i32);
    for (k, n) in [(-3, -3 * step - 6), (turn + 3, 3 * step + 6), (40, 5)] {
        let (noise, r, fail) = finer_place(g, k, n, 1 << 90);
        let centre = n as i64 * g.row.ba as i64 / g.row.bb as i64;
        assert!(fail == 0 && (i64::from(noise) - centre).abs() <= i64::from(g.row.fine_step()) + 1);
        assert!(r.unsigned_abs() < g.row.fine);
    }
}

fn failed_draws_on_each_grid_are_not_used(g: &mut Group, _stored: &[u8]) {
    let set = places(&g.row, 2);
    assert!(finer(g, &[1; 64], 0, &mut draw(g, &[1; 64], 0).unwrap(), &set).1);
    let (row, mut poor) = (g.row.clone(), g.row.clone());
    (poor.cw, poor.ca, poor.cb) = (row.cw / 2, row.ca / 2, row.cb / 2);
    g.fine = Grid::fine(&poor);
    assert!(!finer(g, &[1; 64], 0, &mut draw(g, &[1; 64], 0).unwrap(), &set).1);
    g.wide = Grid::coarse(&poor.wide());
    assert!(draw(g, &[1; 64], 0).is_none());
    (g.wide, g.coarse) = (Grid::coarse(&row.wide()), Grid::coarse(&poor));
    assert!(draw(g, &[1; 64], 0).is_none());
}

pub const KEYED: &[(&str, Keyed)] = &[
    (
        "a_nonce_lies_on_its_grids_and_reads_its_own_streams",
        a_nonce_lies_on_its_grids_and_reads_its_own_streams,
    ),
    ("a_centre_beyond_either_end_of_the_turn_comes_back", a_centre_beyond_either_end_of_the_turn_comes_back),
    ("failed_draws_on_each_grid_are_not_used", failed_draws_on_each_grid_are_not_used),
];
