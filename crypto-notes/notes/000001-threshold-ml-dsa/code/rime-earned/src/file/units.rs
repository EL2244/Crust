//! Tests of the file, Centre, Off and Rate.
#![allow(missing_docs)]
use super::*;
use crate::units::{Keyed, below, rows, stream};

const SEED: Key = [9; 32];

/// The stored file and five others: a stream of SHAKE256 on "file", all bits set, the stream with the least or the
/// largest entries in Mu and in two of three entries of Y and v0, and zeros with the short vector 1.
pub fn named(stored: &[u8]) -> Vec<(&'static str, Vec<u8>)> {
    let random = stream(b"file", FILE_BYTES);
    let extreme = |mu: [u8; 2], y: [u8; 3]| {
        let mut b = random.clone();
        b[MU_AT..Y_AT].chunks_mut(2).for_each(|x| x.copy_from_slice(&mu));
        b[Y_AT..].chunks_mut(3).enumerate().filter(|x| x.0 % 3 != 2).for_each(|x| x.1.copy_from_slice(&y));
        b
    };
    let (least, most) = (extreme([0, 128], [0, 0, 128]), extreme([255, 127], [255, 255, 127]));
    let mut unit = vec![0; FILE_BYTES];
    unit[Y_AT + 768 * DIM] = 1;
    let all = [stored.to_vec(), random, vec![255; FILE_BYTES], least, most, unit];
    ["stored", "stream", "ones", "least", "most", "unit"].into_iter().zip(all).collect()
}
/// Centre on w under a file, for a comparison with Glaze's.
pub fn centre(g: &Group, file: &[u8], w: &Poly) -> SignedPoly {
    File::install(g, file).unwrap().centre(w)
}
/// One call of Off.
pub fn offset(g: &Group, file: &File) -> u32 {
    file.off(g, 40_000, &[3; 256]).o[0]
}

fn only_the_length_is_tested_and_the_name_reads_key_and_bytes(g: &mut Group, stored: &[u8]) {
    for len in [0, FILE_BYTES - 1, FILE_BYTES + 1] {
        assert_eq!(File::install(g, &vec![0; len]).err(), Some(Abort::Malformed));
    }
    let name = |g: &Group, b: &[u8]| *File::install(g, b).unwrap().name();
    let own = name(g, stored);
    for at in [0, MU_AT, Y_AT, FILE_BYTES - 1] {
        let mut other = stored.to_vec();
        other[at] ^= 1;
        assert!(name(g, &other) != own);
    }
    let file = File::install(g, stored).unwrap();
    assert!(file.gid() == &g.gid && file.rate(g, &SEED).is_ok());
    g.gid[63] ^= 1;
    assert!(name(g, stored) != own && file.rate(g, &SEED) == Err(Abort::Refused));
}

fn the_offset_is_the_image_of_u_less_the_high_part_of_the_key(g: &mut Group, stored: &[u8]) {
    let mut t1 = vec![[0; 256]; g.row.k2()];
    mldsa::encode::pk_decode(g.row.set, &g.pk, &mut t1);
    for (_, b) in named(stored) {
        let file = File::install(g, &b).unwrap();
        for e in [0, 255, 256, 511, 512, 65_535] {
            let x = file.off(g, e, &below(&e.to_le_bytes(), 256, |_| 16 * g.row.l0));
            let (mut u, mut image) = (vec![[0; 256]; g.row.l1()], vec![[0; 256]; g.row.k2()]);
            u[0] = x.u0.map(|v| i64::from(v).rem_euclid(i64::from(Q)) as u32);
            u[1][usize::from(e / 512)] = 1;
            g.a.times(&u, &mut image);
            let want = |p: usize| (image[p / 256][p % 256] + Q - 8192 * t1[p / 256][p % 256]) % Q;
            assert!(x.b == usize::from(e / 512) && (0..g.row.places()).all(|p| x.o[p] == want(p)));
            assert!(x.u0.iter().all(|v| v.unsigned_abs() <= (1 << 23) + (1 << 19)));
        }
    }
}

fn the_offset_reads_row_0_mod_l0_alone(g: &mut Group, stored: &[u8]) {
    let file = File::install(g, stored).unwrap();
    let base = below(b"base", g.row.places(), |p| 16 * g.row.steps(p));
    let (mut top, mut rest, mut low) = (base.clone(), base.clone(), base.clone());
    top[..256].iter_mut().for_each(|x| *x = (*x + 3 * g.row.l0 as u16) % (16 * g.row.l0 as u16));
    rest[256..].fill(0);
    low[..40].iter_mut().for_each(|x| *x = (*x + g.row.l0 as u16 / 2) % (16 * g.row.l0 as u16));
    let o = |b: &[u16]| file.off(g, 777, b).o;
    assert!(o(&top) == o(&base) && o(&rest) == o(&base) && o(&low) != o(&base));
    // At the edge of a sixteenth a shift by whole cells would show.
    let (mut file, step, l0) = (file, CELL / g.row.l0, g.row.l0 as u16);
    let edge = (0..Q).find(|&w| sixteenth(w) != sixteenth((w + 15 * CELL) % Q)).unwrap();
    for p in 0..256 {
        (low[p], top[p]) = (base[p] % l0, base[p] % l0 + 15 * l0);
        file.high[0][p] = (step * u32::from(low[p]) + turned(&g.a1[0], 1, p) + Q - edge) % Q;
    }
    assert_eq!(file.centre_for(g, 1, &low), file.centre_for(g, 1, &top));
}

fn a_true_file_centres_row_0_and_passes_and_others_fail(g: &mut Group, stored: &[u8]) {
    let set = g.row.set;
    for row in rows().filter(|r| r.set == set) {
        g.row = row;
        for (name, b) in named(stored) {
            let rate = File::install(g, &b).unwrap().rate(g, &SEED).unwrap();
            assert_eq!(rate.passes(), name == "stored", "{name} {rate:?}");
        }
    }
    // The unit file moves nothing, so it fails on hints alone. A long vector fails on squares alone.
    let unit = File::install(g, &named(stored)[5].1).unwrap().rate(g, &SEED).unwrap();
    assert!(unit.squares == 64 && unit.hints > 10 * (64 << 17));
    for (hints, squares, passes) in
        [(256 << 17, 1 << 46, true), (1 + (256 << 17), 0, false), (0, 1 + (1 << 46), false)]
    {
        assert_eq!(Rate { hints, squares, largest: 0, most: 0, turns: true }.passes(), passes);
    }
}

fn a_file_whose_short_vector_is_zero_fails(g: &mut Group, stored: &[u8]) {
    let mut b = stored.to_vec();
    b[Y_AT + 768 * DIM..].fill(0);
    let rate = File::install(g, &b).unwrap().rate(g, &SEED).unwrap();
    assert!(!rate.turns && !rate.passes() && Rate { turns: true, ..rate }.passes());
}

fn a_file_with_one_long_entry_fails(g: &mut Group, stored: &[u8]) {
    let true_rate = File::install(g, stored).unwrap().rate(g, &SEED).unwrap();
    assert!(true_rate.largest > 1 << 16 && true_rate.largest < 1 << 18);
    for (entry, turns) in [(1u32 << 17, true), ((1 << 17) + 1, false)] {
        let mut b = stored.to_vec();
        b[Y_AT + 768 * DIM..][..3].copy_from_slice(&entry.to_le_bytes()[..3]);
        assert_eq!(File::install(g, &b).unwrap().rate(g, &SEED).unwrap().turns, turns);
    }
    assert!(
        Rate { largest: (1 << 18) - 1, ..true_rate }.passes()
            && !Rate { largest: 1 << 18, ..true_rate }.passes()
    );
}

fn a_file_that_wastes_a_share_of_the_attempts_fails(g: &mut Group, stored: &[u8]) {
    // Row 0 of the file becomes a switch. At 3 offsets in 16 it adds a vector that moves 28 places to an edge.
    let mut w = [0; 256];
    (0..28).for_each(|p| w[7 * p + 1] = CELL / 2);
    let v = File::install(g, stored).unwrap().centre(&w);
    let mut b = stored.to_vec();
    b[..128].fill(0);
    b[MU_AT..][..2 * (DIM - 1)].fill(0);
    b[MU_AT + 2 * 299..][..2].copy_from_slice(&590i16.to_le_bytes());
    (0..256).for_each(|p| b[Y_AT + 3 * p..][..3].copy_from_slice(&v[p].to_le_bytes()[..3]));
    let set = g.row.set;
    for row in rows().filter(|r| r.set == set) {
        g.row = row;
        let file = File::install(g, &b).unwrap();
        for seed in 1..4 {
            let rate = file.rate(g, &[seed; 32]).unwrap();
            assert!(Rate { most: 0, ..rate }.passes() && !rate.passes(), "{rate:?}");
        }
    }
    let rate = File::install(g, stored).unwrap().rate(g, &SEED).unwrap();
    assert!(64 * rate.most > rate.hints && 16 * rate.most < rate.hints);
    assert!(Rate { most: 8 << 17, ..rate }.passes() && !Rate { most: (8 << 17) + 1, ..rate }.passes());
}

fn an_offset_serves_if_it_is_short_and_centres_row_0(g: &mut Group, stored: &[u8]) {
    let (file, base) = (File::install(g, stored).unwrap(), [3u16; 256]);
    let mut x = file.off(g, 777, &base);
    assert!(serves(g, &base, &x) && hints(g, &base, &x.o) < 4 << 17);
    for (entry, want) in [((1 << 18) - 1, true), (1 << 18, false), (-(1 << 18), false)] {
        x.u0[9] = entry;
        assert_eq!(serves(g, &base, &x), want);
    }
    // Each place at an edge predicts half a hint, and places at a centre none.
    x.u0[9] = 0;
    for (edges, want) in [(15, true), (17, false)] {
        for p in 0..256 {
            x.o[p] = Q - 1 - CELL / g.row.l0 * 3 + if p < edges { CELL / 2 } else { 0 } - CELL;
        }
        assert_eq!(serves(g, &base, &x), want);
    }
}

fn rate_draws_its_trials_from_the_name_and_the_seed(g: &mut Group, stored: &[u8]) {
    let file = File::install(g, stored).unwrap();
    let (mut want, b) = (Rate { hints: 0, squares: 0, largest: 0, most: 0, turns: true }, |r: u8| {
        h(b"rate").part(&file.fd).part(&SEED).part(&[r]).stream(2 + room(g.row.l0, 256))
    });
    for r in 0..64 {
        let (x, e) = (b(r), u16::from(b(r).0[0]) + 256 * u16::from(b(r).0[1]));
        file.trial(g, e, &digits(&x.0[2..], g.row.l0, 256).unwrap().0, &mut want);
    }
    assert_eq!(file.rate(g, &SEED).unwrap(), want);
    for at in [0, 31] {
        let mut other = SEED;
        other[at] ^= 1;
        assert_ne!(file.rate(g, &other).unwrap(), want);
        // A seed of zeros gets no verdict, and one other bit is enough.
        let mut seed = [0; 32];
        assert_eq!(file.rate(g, &seed), Err(Abort::Refused));
        seed[at] = 1;
        assert!(file.rate(g, &seed).is_ok());
    }
}

fn sixteenths_round_to_the_nearest_and_wrap() {
    let step = Q / 256;
    assert_eq!(
        [0, step / 2 - 70, step / 2 + 70, 15 * step, 16 * step, Q - 1].map(sixteenth),
        [0, 0, 1, 15, 0, 0]
    );
}

pub const ALL: &[(&str, fn())] =
    &[("sixteenths_round_to_the_nearest_and_wrap", sixteenths_round_to_the_nearest_and_wrap)];

pub const KEYED: &[(&str, Keyed)] = &[
    (
        "only_the_length_is_tested_and_the_name_reads_key_and_bytes",
        only_the_length_is_tested_and_the_name_reads_key_and_bytes,
    ),
    (
        "the_offset_is_the_image_of_u_less_the_high_part_of_the_key",
        the_offset_is_the_image_of_u_less_the_high_part_of_the_key,
    ),
    ("the_offset_reads_row_0_mod_l0_alone", the_offset_reads_row_0_mod_l0_alone),
    ("a_file_with_one_long_entry_fails", a_file_with_one_long_entry_fails),
    ("a_file_that_wastes_a_share_of_the_attempts_fails", a_file_that_wastes_a_share_of_the_attempts_fails),
    ("an_offset_serves_if_it_is_short_and_centres_row_0", an_offset_serves_if_it_is_short_and_centres_row_0),
    ("rate_draws_its_trials_from_the_name_and_the_seed", rate_draws_its_trials_from_the_name_and_the_seed),
    (
        "a_true_file_centres_row_0_and_passes_and_others_fail",
        a_true_file_centres_row_0_and_passes_and_others_fail,
    ),
    ("a_file_whose_short_vector_is_zero_fails", a_file_whose_short_vector_is_zero_fails),
];
