//! Tests of pads, sums, scores and sets.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, OnRow, below};

fn a_set_takes_the_largest_gains_and_a_tie_at_its_edge_shows(_row: Row) {
    let gains: Vec<u8> = (0..256).map(|i| (i % 8) as u8).collect();
    let keys: Vec<u8> = (0..256u32).flat_map(|i| (1000 - i).to_le_bytes()).collect();
    let (r, mut at) = (ranks(&gains, &keys), Vec::new());
    put_reached(&r, edge(&r, 34), &mut at);
    assert!(at.len() == 34 && at.iter().all(|&i| i % 8 == 7 || i == 246 || i == 254));
    let tied = ranks(&gains, &[7; 1024]);
    assert_eq!(reach(&tied, edge(&tied, 34)), 64);
    assert_eq!(reach(&tied, edge(&tied, 32)), 32);
}

fn an_offset_may_score_up_to_the_bound(mut row: Row) {
    let all = row.places();
    let (base, o) = (below(b"1", all, |p| 16 * row.steps(p)), vec![0; all]);
    row.s0 = score(&row, &gains(&row, &base, &o));
    assert!(places(&row, &[0; 64], &[], 0, &base, &o).is_some());
    // A row that does not give m places, as at a tie, gives no set.
    assert!(places(&Row { m: 257, ..row.clone() }, &[0; 64], &[], 0, &base, &o).is_none());
    row.s0 -= 1;
    assert!(places(&row, &[0; 64], &[], 0, &base, &o).is_none());
}

fn row_0_is_neither_scored_nor_refined(mut row: Row) {
    let all = row.places();
    row.s0 = u32::MAX;
    let (base, o) = (below(b"1", all, |p| 16 * row.steps(p)), vec![0; all]);
    let set = places(&row, &[0; 64], &[], 0, &base, &o).unwrap();
    assert!(
        set.at.len() == row.refined()
            && (0..set.at.len()).all(|i| set.place(i) == 256 * (1 + i / row.m) + set.at[i] as usize)
    );
    let (mut moved, mut far) = (base.clone(), o.clone());
    moved[..256].fill(5);
    far[..256].fill(200_000);
    assert!(gains(&row, &moved, &far) == gains(&row, &base, &o));
    assert!(places(&row, &[0; 64], &[], 0, &moved, &far) == Some(set.clone()));
    // Each scored row is read at its own places.
    for r in 1..row.k2() {
        let mut one = vec![0; all];
        one[256 * r + 200] = row.l as u16 / 2;
        let found = places(&row, &[0; 64], &[], 0, &one, &o).unwrap();
        assert!((0..found.at.len()).any(|i| found.place(i) == 256 * r + 200));
        assert_eq!(gains(&row, &one, &o)[256 * (r - 1) + 200], row.l as u8 / 2);
    }
    for (vw, seeds, j) in [([1; 64], &[][..], 0), ([0; 64], &[1][..], 0), ([0; 64], &[][..], 1)] {
        assert!(places(&row, &vw, seeds, j, &base, &o) != Some(set.clone()));
    }
}

fn pads_cover_their_moduli_and_come_off_the_sums(g: &mut Group, _stored: &[u8]) {
    let all = g.row.places();
    let seeds: Vec<u8> = (0..2 * SEED as u8).collect();
    let both = [low(g, 1, &seeds[..SEED]).unwrap(), low(g, 4, &seeds[SEED..]).unwrap()];
    let steps = |p: usize| g.row.steps(p % all);
    for j in 0..g.row.k {
        let pads = &both[0].pads.0[all * j..all * (j + 1)];
        assert_eq!(pads[..256].iter().max(), Some(&(g.row.l0 as u8 - 1)));
        assert_eq!(pads[256..].iter().max(), Some(&(g.row.l as u8 - 1)));
    }
    assert!(both[0].pads.0[..256] != both[0].pads.0[all..all + 256]);
    let list = [&both[0].cm[..], &[0; 64], &both[1].cm, &[0; 64]].concat();
    let sums = below(b"s", all * g.row.k, |p| 16 * steps(p));
    let got = unpadded(g, &[1, 4], &list, &seeds, &sums).unwrap();
    let back = |p: usize| {
        (u32::from(got[p]) + u32::from(both[0].pads.0[p]) + u32::from(both[1].pads.0[p])) % (16 * steps(p))
    };
    assert!((0..sums.len()).all(|p| back(p) == u32::from(sums[p]) && u32::from(got[p]) < 16 * steps(p)));
    assert_eq!(unpadded(g, &[1, 3], &list, &seeds, &sums), Err(Abort::Party(3)));
    assert_eq!(high(g, 1, &seeds[..SEED]).unwrap().fine.0.len(), g.row.refined() * g.row.k);
}

fn high_pads_add_up_and_each_seed_is_tested(g: &mut Group, _stored: &[u8]) {
    let seeds: Vec<u8> = (0..2 * SEED as u8).collect();
    let both = [high(g, 0, &seeds[..SEED]).unwrap(), high(g, 2, &seeds[SEED..]).unwrap()];
    let list = [&[0; 64], &both[0].cm[..], &[0; 64], &both[1].cm].concat();
    let sum = highs(g, &[0, 2], &list, &seeds).unwrap();
    assert!(sum.top.len() == g.row.places() * g.row.k && sum.fine.len() == both[0].fine.0.len());
    let top = |p| (nibble(&both[0].top.0, p) + nibble(&both[1].top.0, p)) % 16;
    assert!((0..sum.top.len()).all(|p| sum.top[p] == top(p)));
    let fine = |p: usize| u16::from(both[0].fine.0[p]) + u16::from(both[1].fine.0[p]);
    assert!((0..sum.fine.len()).all(|p| sum.fine[p] == fine(p)));
    assert_eq!(both[0].fine.0.iter().max(), Some(&(g.row.fine as u8 - 1)));
    assert_eq!(highs(g, &[1, 2], &list, &seeds).err(), Some(Abort::Party(1)));
    assert_eq!(highs(g, &[0, 3], &list, &seeds).err(), Some(Abort::Party(3)));
}

fn views_read_each_part_and_a_fixed_set_keeps_the_first(g: &mut Group, _stored: &[u8]) {
    for kind in [Kind::Fixed, Kind::Pieces, Kind::Groups] {
        g.row.kind = kind;
        let (any, vw) = (kind != Kind::Fixed, first(g, &[0; 64], 7, &[1], &[2]));
        assert!(first(g, &[1; 64], 7, &[1], &[2]) != vw && first(g, &[0; 64], 7, &[3], &[2]) != vw);
        assert!(first(g, &[0; 64], 7, &[1], &[3]) != vw && (first(g, &[0; 64], 11, &[1], &[2]) != vw) == any);
        g.gid[0] ^= 1;
        assert!(first(g, &[0; 64], 7, &[1], &[2]) != vw);
        let two = |v: &Digest, a: u8, b: u8, c: u8| second(&g.row, v, &[a], &[b], &[c]);
        let three = |v: &Digest, a: u8, b: u8, c: u8| third(&g.row, v, &[a; 64], &[b], &[c]);
        for f in [&two as &dyn Fn(&Digest, u8, u8, u8) -> Digest, &three] {
            let base = f(&vw, 0, 0, 0);
            assert!((base != vw) == any && f(&[9; 64], 0, 0, 0) != base);
            assert!([(1, 0, 0), (0, 1, 0), (0, 0, 1)].iter().all(|x| (f(&vw, x.0, x.1, x.2) != base) == any));
        }
    }
}

fn sets_have_t_members_among_the_n_in_the_numbers_of_the_row(row: Row) {
    let (low, from) = ((1u64 << row.t) - 1, row.first_party());
    assert_eq!(from, Party::from(row.kind != Kind::Groups));
    assert_eq!(members(&row, 0b1001 | 1 << 63), [from, from + 3, from + 63]);
    assert!(quorum(&row, low) && quorum(&row, low << (row.n - row.t)));
    assert!(
        !quorum(&row, low << (row.n - row.t + 1)) && !quorum(&row, low >> 1) && !quorum(&row, 2 * low + 1)
    );
}

pub const ALL: &[(&str, OnRow)] = &[
    (
        "a_set_takes_the_largest_gains_and_a_tie_at_its_edge_shows",
        a_set_takes_the_largest_gains_and_a_tie_at_its_edge_shows,
    ),
    ("an_offset_may_score_up_to_the_bound", an_offset_may_score_up_to_the_bound),
    ("row_0_is_neither_scored_nor_refined", row_0_is_neither_scored_nor_refined),
    (
        "sets_have_t_members_among_the_n_in_the_numbers_of_the_row",
        sets_have_t_members_among_the_n_in_the_numbers_of_the_row,
    ),
];

pub const KEYED: &[(&str, Keyed)] = &[
    ("pads_cover_their_moduli_and_come_off_the_sums", pads_cover_their_moduli_and_come_off_the_sums),
    ("high_pads_add_up_and_each_seed_is_tested", high_pads_add_up_and_each_seed_is_tested),
    (
        "views_read_each_part_and_a_fixed_set_keeps_the_first",
        views_read_each_part_and_a_fixed_set_keeps_the_first,
    ),
];
