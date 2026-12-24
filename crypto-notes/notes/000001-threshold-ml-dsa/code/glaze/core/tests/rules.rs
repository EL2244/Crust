//! Three public rules, each on values formed again from the specifications' text: the redraw of a short vector in a
//! rotation, the first admissible challenge, and the edge of the box in a trial of Rate.
#[allow(dead_code)]
mod lines;
use glaze::centred::{self, FILE_BYTES, File};
use glaze::draw::Draw;
use glaze::fips::{self, Public};
use glaze::params::{self, Q, Row};
use glaze::rotation::{DIM, Rotation};
use glaze::steer::{self, Pick, Table};
use glaze::{list, quick};

#[test]
fn a_rotation_draws_a_short_vector_again() {
    let mut again = 0;
    for seed in 0..32 {
        let o = Rotation::expand(&[seed; 64], 1, 2);
        let mut d = Draw::new("glaze/rotation", &[&[seed; 64], &1u64.to_le_bytes(), &2u64.to_le_bytes()]);
        for t in 0..DIM {
            let m = DIM - t;
            let mut draw = || {
                let pairs = (0..m.div_ceil(2)).flat_map(|_| <[i128; 2]>::from(quick::pair(&mut d)));
                let x: Vec<i128> = pairs.map(|g| (g + (1 << 19)) >> 20).collect();
                (x[..m].iter().map(|v| v * v).sum::<i128>(), x)
            };
            let (mut square, mut x) = draw();
            while 4 * square < (m as i128) << 56 {
                again += 1;
                (square, x) = draw();
            }
            x[0] += if x[0] >= 0 { 1 } else { -1 } * (((4 * square).isqrt() + 1) / 2);
            assert!(o.reflection(t).iter().map(|v| *v as i128).eq(x[..m].iter().copied()), "{seed} {t}");
        }
    }
    assert!(again >= 16, "{again}");
}

/// Steps 4 to 6 of Steer on the offset of a pick: the first admissible choice and its commitment hash.
fn first(row: &Row, public: &Public, mu: &[u8; 64], x: &[[u16; 256]], pick: &Pick) -> (usize, [u8; 64]) {
    let u = [steer::offset(row.format, pick), vec![[0; 256]; x.len()]].concat();
    let (w, moved) = (steer::summed(params::derive(row).cell, x, row.signers), public.image(&u));
    let sum = |r: usize| std::array::from_fn(|i| (w[r][i] + moved[r][i]) % Q as u32);
    let (hi, lo): (Vec<_>, Vec<_>) = (0..x.len()).map(|r| fips::decompose(row.format, &sum(r))).unzip();
    let mut near: Vec<_> = (0..x.len()).flat_map(|r| (0..256).map(move |i| (r, i))).collect();
    near.sort_by_key(|&(r, i)| -lo[r][i].abs());
    let challenge = |choice: usize| {
        let mut w1 = hi.clone();
        for &(r, i) in (0..6).filter(|n| choice >> n & 1 == 1).map(|n| &near[n]) {
            w1[r][i] = (w1[r][i] + if lo[r][i] >= 0 { 1 } else { 15 }) % 16;
        }
        fips::challenge(row.format, mu, &w1)
    };
    let choice = (0..64).find(|&n| steer::admissible(row.format, &challenge(n).1)).expect("not void");
    (choice, challenge(choice).0)
}

#[test]
fn the_first_admissible_challenge_is_taken_at_four_zero_bits() {
    for row in [params::row(8, 8).unwrap(), list::row(120).unwrap()] {
        let public = lines::public(row.format);
        let table = Table::new(&public, row.dev2, params::derive(&row).cell);
        let mut d = Draw::new("glaze/test", &[b"first"]);
        for low in [0, 16, 1, 2, 4, 8] {
            let (mut taken, mut skipped) = (0, 0);
            for _ in 0..6 {
                let (mu, mut x) = lines::attempt(&mut d, &row);
                x[0][0] = x[0][0] & !31 | low;
                let pick = steer::steer(&table, &mu, &x, row.signers).expect("not void");
                let (choice, c_tilde) = first(&row, &public, &mu, &x, &pick);
                taken += (pick.c_tilde == c_tilde) as usize;
                skipped += choice;
            }
            assert!((taken == 6) == (low % 16 == 0) && skipped > 0, "{low} {taken} {skipped}");
        }
    }
}

/// Four trials for each format from a search, on a file of zeros (so U_0 = 0) and a row with wide noise on column 0
/// and other noise of deviation 1.
#[test]
fn a_trial_fails_at_the_edge_of_the_box() {
    let found = [
        (17, 196, [(24, 5068), (36, 19349), (24, 36424), (26, 27641)]),
        (26, 120, [(0, 48110), (1, 667), (14, 9163), (11, 8934)]),
    ];
    for (number, beta, trials) in found {
        let row = Row { dev1: 175_000, dev2: 1, dev0: 1, ..list::row(number).unwrap() };
        let (zero, cell) = (File::read(&vec![0; FILE_BYTES]).unwrap(), params::derive(&row).cell);
        let mut table = Table::centred(&lines::public(row.format), row.dev2, cell, zero);
        let edge = (1 << 19) - beta;
        for ((b, r), top) in trials.into_iter().zip([edge, -edge, edge - 1, 1 - edge]) {
            let mut d = Draw::new("glaze/rate", &[&[b; 64], &list::name(&row), &u16::to_le_bytes(r)]);
            d.fill(&mut vec![0; 64 + 2 * 512 * row.format.k()]);
            assert_eq!(centred::noise(&mut d, row.dev1).into_iter().max_by_key(|y| y.abs()), Some(top));
            assert_eq!(centred::trial(&mut table, &row, &[b; 64], r).0, top.abs() < edge, "{top}");
        }
    }
}
