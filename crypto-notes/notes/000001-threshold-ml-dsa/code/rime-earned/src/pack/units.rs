//! Tests of the encodings.
#![allow(missing_docs)]
use super::*;
use crate::units::{OnRow, below};

fn groups_have_one_encoding(_row: Row) {
    for (modulus, n) in
        [(24, 1280), (31, 1280), (22, 256), (11, 256), (12, 256), (59, 170), (64, 7), (32, 7), (88, 287)]
    {
        let v: Vec<u16> = (0..n).map(|i| ((i * i + 3 * i) % modulus as usize) as u16).collect();
        let mut b = Vec::new();
        put_groups(&mut b, &v, modulus);
        assert_eq!(b.len(), grouped_len(modulus, n));
        assert_eq!(take_groups(&b, modulus, n), Ok(v));
        assert_eq!(take_groups(&vec![255; b.len()], modulus, n), Err(Abort::Malformed));
    }
    assert_eq!(take_bits(&[0b111], 3), Ok(vec![true; 3]));
    assert_eq!(take_bits(&[0b1111], 3), Err(Abort::Malformed));
    assert!(take_bits(&[255], 8).is_ok() && take_bits(&[0, 0], 8).is_err() && take_bits(&[], 8).is_err());
}

fn a_vector_reads_its_own_modulus_on_row_0(row: Row) {
    let places = row.places();
    {
        for v in [
            below(b"v", places, |p| 16 * row.steps(p)),
            (0..places).map(|p| 16 * row.steps(p) as u16 - 1).collect(),
        ] {
            let mut b = Vec::new();
            put_coarse(&mut b, &row, &v);
            assert!(b.len() == coarse_len(&row) && b[0] as u16 & 15 == v[0] / row.l0 as u16);
            assert_eq!(b[128] as u16 & 15, v[256] / row.l as u16);
            assert_eq!(take_coarse(&row, &b), Ok(v));
            // A group past its range is refused in each of the two parts.
            let at = places / 2 + grouped_len(row.l0, 256);
            for (from, to, modulus) in [(places / 2, at, row.l0), (at, b.len(), row.l)] {
                let mut bad = b.clone();
                bad[from..to].fill(255);
                assert_eq!(take_coarse(&row, &bad).is_ok(), modulus.is_power_of_two());
            }
        }
        let (v, mut b) = (below(b"w", row.refined(), |_| row.fine), Vec::new());
        put_fine(&mut b, &row, &v);
        assert!(b.len() == fine_len(&row) && take_fine(&row, &b) == Ok(v));
    }
}

fn digits_refuse_the_top_bytes_and_end_with_their_string(row: Row) {
    for m in [row.l0, row.l, row.fine] {
        let (top, all): (u32, Vec<u8>) = (256 / m * m, (0..=255).rev().collect());
        let got = digits(&all, m, top as usize).unwrap();
        assert!((0..top).rev().map(|x| (x % m) as u8).eq(got.0.iter().copied()));
        assert!(digits(&all, m, top as usize + 1).is_none());
        assert_eq!(room(m, 1000), 256_000 / top as usize + 8 * 31 + 64);
    }
    let b: Vec<u8> = (0..80).collect();
    assert!(number(&b, 2) == 0x0908_0706_0504_0302 && digest_at(&b, 16)[..] == b[16..]);
}

pub const ALL: &[(&str, OnRow)] = &[
    ("groups_have_one_encoding", groups_have_one_encoding),
    ("a_vector_reads_its_own_modulus_on_row_0", a_vector_reads_its_own_modulus_on_row_0),
    (
        "digits_refuse_the_top_bytes_and_end_with_their_string",
        digits_refuse_the_top_bytes_and_end_with_their_string,
    ),
];
