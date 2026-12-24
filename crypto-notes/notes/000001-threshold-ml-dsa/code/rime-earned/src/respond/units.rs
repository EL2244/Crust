//! Tests of masks, forms of responses, sums and the bound on one response.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, OnRow, values};

const KEY: Key = [5; 32];

fn stream(label: &Digest, count: usize) -> Vec<u32> {
    let mut blocks = vec![[0; 136]; count];
    hash::f(&KEY, MASKS, 0, label, &mut blocks);
    let b = blocks.concat();
    let bit = |at: usize| u32::from(b[at / 8] >> (at % 8) & 1);
    (0..b.len() * 8 / 20).map(|x| (0..20).map(|i| bit(20 * x + i) << i).sum()).collect()
}

/// The first values of the mask with another signer, as words and as the bytes of F.
pub(crate) fn mask(s: &Signer, other: Party, vw: &Digest, j: usize, x: &Ready) -> [Vec<u8>; 2] {
    let (label, mut block) = (mask_label(vw, j, x), [[0; 136]]);
    hash::f(&s.pair(other).0, MASKS, 0, &label, &mut block);
    let words =
        mask_values(&s.pair(other).0, &label, 1).0[..16].iter().flat_map(|v| v.to_ne_bytes()).collect();
    [words, block[0][..64].to_vec()]
}

fn masks_read_values_of_20_bits_and_cancel(row: Row) {
    let (label, l1) = ([row.number; 64], row.l1());
    let (mut z, count) = (vec![[0; 256]; l1], if l1 == 5 { 24 } else { 33 });
    add_mask(&KEY, &label, true, &mut z);
    assert!(z.concat() == stream(&label, count)[..256 * l1]);
    add_mask(&KEY, &label, false, &mut z);
    assert!(z.concat().iter().all(|&x| x == 0));
}

fn masks_below_the_prime_skip_other_values_and_a_short_stream_shows(row: Row) {
    assert_eq!(mask_blocks(&row), 34);
    let label = |x: u16| -> Digest { core::array::from_fn(|i| if i < 2 { x.to_le_bytes()[i] } else { 0 }) };
    let skips = |x: &u16| mask_values(&KEY, &label(*x), 34).0[..1700].iter().any(|&v| v >= PRIME);
    for x in [0, (0..).find(skips).unwrap()] {
        let (all, mut z) = (stream(&label(x), 34), vec![[0; 256]; 7]);
        assert!(all.len() == 1849 && mask_values(&KEY, &label(x), 34).0[..] == all);
        assert!(add_prime_mask(34, &KEY, &label(x), true, &mut z));
        assert!(all.into_iter().filter(|&v| v < PRIME).take(1792).eq(z.concat()));
        assert!(add_prime_mask(34, &KEY, &label(x), false, &mut z) && z.concat().iter().all(|&v| v == 0));
        // Eight polynomials ask for more values than the blocks hold.
        assert!(!add_prime_mask(34, &KEY, &label(x), true, &mut [[0; 256]; 8]));
    }
}

fn sums_are_reduced_in_the_ring_of_the_kind(_row: Row) {
    let v = [0, 1, -1, PRIME as i32, -(PRIME as i32), 1 << 20, (1 << 30) - 1, -(1 << 30)];
    for (kind, modulus) in [(Kind::Pieces, 1 << 20), (Kind::Groups, PRIME as i32)] {
        let mut z = [[0; 256]; 2];
        v.iter().enumerate().for_each(|(i, &x)| z[1][248 + i] = x as u32);
        reduce(kind, &mut z);
        assert_eq!(z[1][248..], v.map(|x| x.rem_euclid(modulus) as u32));
    }
}

fn labels_of_masks_and_tags_read_each_part(row: Row) {
    let ready =
        |a: u8, c: u32| Ready { y: Wiped::new(Vec::new()), c: [c; 256], ctilde: vec![a; row.tilde()] };
    let base = mask_label(&[0; 64], 0, &ready(0, 0));
    let others = [
        mask_label(&[1; 64], 0, &ready(0, 0)),
        mask_label(&[0; 64], 256, &ready(0, 0)),
        mask_label(&[0; 64], 0, &ready(1, 0)),
        mask_label(&[0; 64], 0, &ready(0, 1)),
        mask_label(&[0; 64], 0, &ready(0, Q - 1)),
    ];
    assert!(others.iter().all(|&x| x != base) && others[3] != others[4]);
    let of = |key: u8, from, to, vw: u8| *tag(&[key; 32], from, to, &[vw; 64]).0;
    let all =
        [of(0, 1, 2, 0), of(1, 1, 2, 0), of(0, 2, 1, 0), of(0, 1, 3, 0), of(0, 3, 2, 0), of(0, 1, 2, 1)];
    assert!((1..all.len()).all(|i| all[i] != all[0]));
}

fn a_reply_has_one_form_for_its_kind(row: Row) {
    let l1 = row.l1();
    let ok = |b: &[u8]| framed(&row, b);
    if row.kind == Kind::Fixed {
        let whole = [&[1][..], &vec![255; 608 * l1]].concat();
        assert!(ok(&whole) && ok(&[0]) && !ok(&[1]) && !ok(&[]) && !ok(&whole[..whole.len() - 1]));
        assert!(!ok(&[&whole[..], &[0]].concat()) && !ok(&[&[0], &whole[1..]].concat()) && !ok(&[2]));
        assert!(!ok(&[&[3], &whole[1..]].concat()) && room(&row, 2) == 1 + 2 * 608 * l1);
        return;
    }
    let with = |at: usize, v: u32| {
        let (mut z, mut b) = (vec![[0; 256]; l1], Vec::new());
        z[at / 256][at % 256] = v;
        put_values(&z, 20, &mut b);
        b
    };
    for at in [0, 256 * l1 - 1] {
        assert!(ok(&with(at, PRIME - 1)) && ok(&with(at, PRIME)) == (row.kind == Kind::Pieces));
    }
    let whole = with(0, 0);
    assert!(whole.len() == 640 * l1 && !ok(&whole[1..]) && !ok(&[&whole[..], &[0]].concat()) && !ok(&[0]));
}

fn a_response_in_the_clear_fits_up_to_19_bits(row: Row) {
    let (l1, mut one) = (row.l1(), [0; 256]);
    one[0] = 1;
    for (v, fits) in [((1 << 18) - 1, true), (1 << 18, false), (-(1 << 18), true), (-(1 << 18) - 1, false)] {
        let (mut y, mut share, mut out) = (vec![[0; 256]; l1], vec![[0; 256]; l1], vec![1]);
        (y[l1 - 1][255], share[l1 - 1][255]) = (v - 3, 3);
        assert_eq!(
            put_clear(&share, &Ready { y: Wiped::new(y), c: one, ctilde: Vec::new() }, &mut out),
            fits
        );
        assert_eq!(out.len(), if fits { 1 + 608 * l1 } else { 1 });
        if fits {
            assert_eq!(ring::centre(clear(&row, &out)[l1 - 1][255]), v);
        }
    }
    // Two values out of range do not cancel.
    let mut y = vec![[0; 256]; l1];
    (y[0][0], y[l1 - 1][9]) = (1 << 18, 1 << 18);
    let x = Ready { y: Wiped::new(y), c: one, ctilde: Vec::new() };
    assert!(!put_clear(&vec![[0; 256]; l1], &x, &mut vec![1]));
}

fn the_sum_adds_the_offset_and_centres_in_the_ring_of_the_kind(row: Row) {
    let (l1, mut u) = (row.l1(), Offset { u0: values(1, 3, 1 << 19)[0], b: 77, o: Vec::new() });
    (u.u0[0], u.u0[1]) = (-(1 << 23) - (1 << 19), (1 << 23) + (1 << 19));
    let modulus = match row.kind {
        Kind::Fixed => Q,
        Kind::Pieces => 1 << 20,
        Kind::Groups => PRIME,
    } as i32;
    let parts = [values(l1, 5, 1 << 19), values(l1, 11, 1 << 19)];
    let reply = |x: &Vec<SignedPoly>| {
        let (fixed, mut out) = (row.kind == Kind::Fixed, Vec::new());
        let lift = |v: i32| if fixed { v + (1 << 18) } else { v.rem_euclid(modulus) } as u32;
        out.extend(fixed.then_some(1));
        put_values(&x.iter().map(|p| p.map(lift)).collect::<Vec<_>>(), if fixed { 19 } else { 20 }, &mut out);
        out
    };
    let z = sum(&row, &[reply(&parts[0]), reply(&parts[1])], &u).unwrap();
    for p in 0..256 * l1 {
        let (l, i) = (p / 256, p % 256);
        let whole = parts[0][l][i] + parts[1][l][i] + if l == 0 { u.u0[i] } else { i32::from(p == 256 + 77) };
        let want = (whole + modulus / 2).rem_euclid(modulus) - modulus / 2;
        assert_eq!(ring::centre(z[l][i]), want);
    }
    if row.kind == Kind::Fixed {
        assert!(sum(&row, &[vec![0], reply(&parts[0])], &u).is_none());
        assert!(sum(&row, &[reply(&parts[0]), vec![0]], &u).is_none());
        return;
    }
    let zero = Offset { u0: [0; 256], b: 0, o: Vec::new() };
    for (v, want) in
        [((modulus - 1) / 2, (modulus - 1) / 2), ((modulus + 1) / 2, (modulus + 1) / 2 - modulus)]
    {
        let z = sum(&row, &[reply(&vec![[v; 256]; l1])], &zero).unwrap();
        assert_eq!(ring::centre(z[l1 - 1][9]), want);
    }
}

fn the_low_part_completes_the_public_key(g: &mut Group, _stored: &[u8]) {
    let (mut t1, t0) = (vec![[0; 256]; g.row.k2()], g.low.clone());
    mldsa::encode::pk_decode(g.row.set, &g.pk, &mut t1);
    for p in 0..g.row.places() {
        let (r, i) = (p / 256, p % 256);
        let t = g.images.iter().map(|x| u64::from(x[r][i])).sum::<u64>() % u64::from(Q);
        assert!(8192 * t1[r][i] as i32 + t0[r][i] == t as i32 && t0[r][i] > -4096 && t0[r][i] <= 4096);
    }
}

fn a_response_is_near_up_to_the_bound_of_its_row(g: &mut Group, _stored: &[u8]) {
    let (point, mut one) = (vec![1000; g.row.places()], [0; 256]);
    one[0] = 1;
    let key = 1 + ((g.row.set.params().tau as u32 - 1) << (g.row.nb2 - 10));
    let (wide, other) = (g.row.hw as u32 * (CELL / g.row.l0) + key, g.row.ha as u32 * (CELL / g.row.l) + key);
    for (at, bound) in [(0, wide), (255, wide), (256, other), (point.len() - 1, other)] {
        for (off, fine) in [(bound, true), (bound + 1, false), (Q - bound, true), (Q - bound - 1, false)] {
            // With z = 0 and c' = 1 the value that is tested is -t.
            for p in 0..g.row.places() {
                g.images[1][p / 256][p % 256] = (2 * Q - point[p] - if p == at { off } else { 0 }) % Q;
            }
            assert_eq!(near(g, &point, 1, &one, &vec![[0; 256]; g.row.l1()]), fine);
        }
    }
}

pub const ALL: &[(&str, OnRow)] = &[
    ("masks_read_values_of_20_bits_and_cancel", masks_read_values_of_20_bits_and_cancel),
    (
        "masks_below_the_prime_skip_other_values_and_a_short_stream_shows",
        masks_below_the_prime_skip_other_values_and_a_short_stream_shows,
    ),
    ("sums_are_reduced_in_the_ring_of_the_kind", sums_are_reduced_in_the_ring_of_the_kind),
    ("labels_of_masks_and_tags_read_each_part", labels_of_masks_and_tags_read_each_part),
    ("a_reply_has_one_form_for_its_kind", a_reply_has_one_form_for_its_kind),
    ("a_response_in_the_clear_fits_up_to_19_bits", a_response_in_the_clear_fits_up_to_19_bits),
    (
        "the_sum_adds_the_offset_and_centres_in_the_ring_of_the_kind",
        the_sum_adds_the_offset_and_centres_in_the_ring_of_the_kind,
    ),
];

pub const KEYED: &[(&str, Keyed)] = &[
    ("the_low_part_completes_the_public_key", the_low_part_completes_the_public_key),
    ("a_response_is_near_up_to_the_bound_of_its_row", a_response_is_near_up_to_the_bound_of_its_row),
];
