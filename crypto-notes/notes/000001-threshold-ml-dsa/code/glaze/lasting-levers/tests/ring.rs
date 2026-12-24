//! Classes, vectors, products, the matrix and its test, against the proof's table and plain forms.
use glaze_lasting_levers::class::Class::{self, *};
use glaze_lasting_levers::draws;
use glaze_lasting_levers::matrix::{Matrix, SIZES, certificate};
use glaze_lasting_levers::params::Chain;
use glaze_lasting_levers::ring::{self, Vectors};
use glaze_lasting_levers::zq::{self, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use num_bigint::BigInt;

const ALL: [Class; 6] = [A, B, C, HashedA, HashedB, HashedC];

fn big(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

fn residues(label: &str, count: usize) -> Vec<Zq> {
    let mut s = Xof::labelled(label.as_bytes()).finish();
    (0..count).map(|_| Zq::draw(&mut s)).collect()
}

fn turned(x: &[Zq], there: bool) -> Vec<Zq> {
    let mut out = x.to_vec();
    if there {
        ring::forward(&mut out)
    } else {
        ring::backward(&mut out)
    }
    out
}

/// Entry u of all a_j, at the roots.
fn entry(v: &Vectors, rank: usize, u: usize) -> Vec<Zq> {
    let mut unit = vec![Zq::ZERO; 256 * rank];
    unit[256 * u..256 * u + 256].fill(Zq::ONE);
    v.inner(&unit).to_vec()
}

#[test]
fn the_classes_are_those_of_the_script() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../calc/variants/lasting_samples_levers.py");
    let text = std::fs::read_to_string(path).expect("the script");
    let table = text.split("FITTED = [").nth(1).and_then(|x| x.split(']').next()).expect("its table");
    let number = |x: &str| {
        let power = |p: &str| {
            p.split_once("**").map(|(_, e)| BigInt::from(1) << e.parse::<usize>().expect("a power"))
        };
        x.split(" * ").map(|p| power(p).unwrap_or_else(|| p.parse().expect("a number"))).product::<BigInt>()
    };
    for (class, line) in ALL.into_iter().zip(table.trim().lines()) {
        let fields = line.replace(['(', ')'], "");
        let mut due = Vec::from_iter(fields.trim().trim_end_matches(',').split(", ").map(number));
        // d_max and X_0 serve the proof alone. The cap on signers is MOST_PARTIES, and is not compared here.
        [16, 2, 1].into_iter().for_each(|x| drop(due.remove(x)));
        let (c, chain) = (class.constants(), |x: Chain| [x.draws.into(), big(x.extra)]);
        let mut own = Vec::from(
            [c.slots, class.hashed() as usize, c.rows, c.cut as usize, c.gram as usize].map(BigInt::from),
        );
        own.extend([c.noise, c.projection, c.product, c.lane].into_iter().flat_map(chain));
        own.extend([big(c.beta_z), big(c.lane_bound), c.z_bits.into()]);
        assert_eq!(own, due, "{class:?}");
        // A phase with its rest and the largest move stays below 2^60, as the product with G asks.
        assert!(big(draws::top(c.noise)) + (1u64 << (c.cut - 1)) + 31 * 10_239 < BigInt::from(1u64 << 60));
    }
    assert_eq!(ALL.map(Class::number), [1, 2, 3, 4, 5, 6]);
}

#[test]
fn vectors_read_store_class_sid_and_number() {
    for (class, j) in [(A, 0), (B, 1), (HashedC, 5)] {
        let (v, mut x) =
            (Vectors::new(&[1; 64], class, &[2; 64], 6, 3), Xof::labelled(b"glaze-levers/vector"));
        [&[1u8; 64][..], &[class.number()], &[2; 64], &[j as u8, 0]]
            .iter()
            .for_each(|part| x.absorb_string(part));
        let mut s = x.finish();
        let drawn = Vec::from_iter((0..768).map(|_| Zq::draw(&mut s)));
        assert!(
            (0..3)
                .all(|u| entry(&v, 3, u)[256 * j..256 * j + 256].iter().eq(drawn.iter().skip(u).step_by(3)))
        );
    }
}

#[test]
fn products_of_two_samples_meet_the_definition() {
    let (v, t) = (Vectors::new(&[1; 64], A, &[2; 64], 5, 3), residues("t", 256 * 6));
    let a = Vec::from_iter((0..3).map(|u| entry(&v, 3, u)));
    // Squares of samples that lead a cross and of others, and crosses in both orders.
    let products = [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [0, 1], [0, 4], [2, 3], [3, 2]];
    let got = v.bilinear(&t, &products);
    for (p, [j, k]) in products.into_iter().enumerate() {
        for i in [0, 3, 4, 255] {
            let term = |(x, (u, w)): (usize, (usize, usize))| {
                let both = a[u][256 * j + i] * a[w][256 * k + i];
                t[256 * x + i] * if u == w { both } else { both + a[w][256 * j + i] * a[u][256 * k + i] }
            };
            let pairs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)];
            assert_eq!(
                got[256 * p + i],
                pairs.into_iter().enumerate().map(term).fold(Zq::ZERO, |s, x| s + x)
            );
        }
    }
}

#[test]
fn the_maps_hold_at_the_caps() {
    let (v, top) = (Vectors::new(&[1; 64], C, &[2; 64], 256, 32), vec![-Zq::ONE; 256 * 528]);
    let (inner, products) = (v.inner(&top), [[255, 255], [0, 255], [64, 63], [0, 0]]);
    let got = v.bilinear(&top, &products);
    let due = |x: usize| {
        -(inner[256 * products[x / 256][0] + x % 256] * inner[256 * products[x / 256][1] + x % 256])
    };
    assert!((0..1_024).all(|x| got[x] == due(x)));
    for samples in [64, 65, 256] {
        let v = Vectors::new(&[1; 64], C, &[2; 64], samples, 2);
        let (g, x) = (turned(&vec![-Zq::ONE; 256 * samples], false), residues("x", 512));
        assert_eq!(zq::dot(&v.adjoint(&g), &x), zq::dot(&g, &turned(&v.inner(&turned(&x, true)), false)));
    }
}

#[test]
fn top_bits_and_carries_meet_big_integers() {
    let q = big(zq::Q);
    for bits in [1u32, 3, 5, 6, 52] {
        let edge = |k: u64| Zq::from_big(zq::Q.mul_u64(k).shr(bits));
        let near = [0, 1, (1 << bits) - 1]
            .into_iter()
            .flat_map(|k| [-Zq::ONE, Zq::ZERO, Zq::ONE].map(|d| edge(k) + d));
        for x in near.chain(residues("x", 50)) {
            assert_eq!(BigInt::from(ring::top(x, bits)), (big(x.value()) << bits) / &q);
        }
    }
    let (carries, step) =
        (Vec::from_iter((0..512).map(|i| i % 33)), i64::try_from(q % P).expect("a residue"));
    let due = ring::slots(&Vec::from_iter(carries.iter().map(|&c| c as i64 * step)));
    assert!(ring::carried(&carries)[..] == due[..] && due[300] != Fp::ZERO);
}

#[test]
fn the_matrix_reads_its_streams_word_by_word() {
    let n = 1_024;
    for class in ALL {
        let (g, rows) = (Matrix::read(class, &[3; 64], n), class.constants().rows);
        for r in [0, 5, rows - 1] {
            let kind = if class.hashed() { "hashed" } else { "tossed" };
            let mut x = Xof::labelled(format!("glaze-levers/{kind}-matrix").as_bytes());
            [&[3u8; 64][..], &[class.number(), r as u8]].iter().for_each(|part| x.absorb_string(part));
            let (mut s, mut row) = (moulin_core::hash::shake(136, &[&x.digest64()]), Vec::new());
            while row.len() < n {
                let word = u32::from_le_bytes(s.bytes());
                let size = SIZES.partition_point(|&x| x <= word >> 1);
                row.extend((size < 734).then_some(if word & 1 == 1 { -(size as i16) } else { size as i16 }));
            }
            assert_eq!(g.row(r), row);
        }
        let (v, chi) =
            (Vec::from_iter((0..n as i64).map(|c| (c * c * c - (1 << 29)) << 30 | c)), residues("chi", rows));
        let (product, back) = (g.times(&v), g.back(&chi));
        assert_eq!(product.len(), rows);
        assert!((0..rows).all(|r| product[r] == (0..n).map(|c| g.row(r)[c] as i128 * v[c] as i128).sum()));
        for c in [0, n - 1] {
            assert_eq!(
                back[c],
                (0..rows).fold(Zq::ZERO, |s, r| s + chi[r] * Zq::from_i64(g.row(r)[c] as i64))
            );
        }
    }
    let top = Matrix::of(HashedC, vec![-733; 99 * 65_536]);
    assert_eq!(top.times(&vec![-(1 << 60) + 1; 65_536])[98], 733 * 65_536 * ((1 << 60) - 1));
    assert_eq!(top.back(&[-Zq::ONE; 99])[5], Zq::from_u64(99 * 733));
    assert!(!top.short());
}

#[test]
fn k2_holds_up_to_its_bound_and_not_above() {
    for class in ALL {
        let c = class.constants();
        assert!(Matrix::read(class, &[4; 64], c.slots).short() && Matrix::read(class, &[5; 64], 256).short());
        // Two rows of count entries 256 share both columns, so the largest eigenvalue is 256^2 (count + both).
        let rows = |count: usize, both: usize, sign: i16| {
            let (n, last) = (c.slots, c.rows - 1);
            let mut g = vec![0i16; c.rows * n];
            g[..count].fill(256);
            g[last * n + count - both..last * n + 2 * count - both].fill(256 * sign);
            Matrix::of(class, g).short()
        };
        let most = (c.gram as usize * c.slots - 1) / 80;
        for (count, sign) in [(most, 1), (most * 2 / 3, 1), (most * 2 / 3, -1)] {
            assert!(rows(count, most - count, sign), "{class:?}");
            assert!(!rows(count + (count == most) as usize, most - count + (count < most) as usize, sign));
        }
    }
    // In class A the bound on a squared length is 90,596,966.4, and the test gives up less than 3.
    let edge = |last: [i16; 3]| {
        let mut g = vec![0i16; 47 * 2_048];
        g[..1_382].fill(256);
        g[1_382..1_385].copy_from_slice(&last);
        Matrix::of(A, g).short()
    };
    assert!(edge([161, 17, 1]) && !edge([161, 17, 2]) && !edge([157, 39, 7]));
    // A squared length just above 2^32.
    let mut g = vec![0i16; 57 * 8_192];
    g[..7_994].fill(733);
    assert!(!Matrix::of(B, g).short());
}

#[test]
fn a_certificate_needs_pivots_short_entries_and_a_dominant_rest() {
    // The identity times d, with x and y beside entry (0, 0).
    let near = |d: i128, x: i128, y: i128| {
        let mut a = vec![0; 25];
        (0..5).for_each(|i| a[6 * i] = d);
        (a[1], a[5], a[4], a[20]) = (x, x, y, y);
        a
    };
    let (mut l, room, largest) = (vec![0; 25], 1 << 45, 1 << 38);
    for (x, y) in [(4, 6), (-4, 6), (4, -6), (-4, -6)] {
        assert!(certificate(&near(10, x, y), &l, 5).1 && !certificate(&near(9, x, y), &l, 5).1);
    }
    l[24] = 3;
    assert!(certificate(&near(9, 0, 0), &l, 5).1 && !certificate(&near(8, 0, 0), &l, 5).1);
    assert!(certificate(&near(room + 1, 0, 0), &l, 5).0 && !certificate(&near(room, 0, 0), &l, 5).0);
    for sign in [1, -1] {
        let with = |x: i128| {
            let mut a = near(1 << 78, sign * x, 0);
            a[0] = room + 1;
            certificate(&a, &l, 5).0
        };
        assert!(with(largest) && !with(largest + 1));
    }
}

#[test]
fn words_at_the_ends_of_the_table() {
    use glaze_lasting_levers::matrix::{SIZES, value_of};
    let at = |high: u32, sign| value_of(high << 1 | sign);
    assert_eq!([at(0, 1), at(SIZES[0] - 1, 0), at(SIZES[0], 0), at(SIZES[0], 1)], [0, 0, 1, -1].map(Some));
    assert_eq!([at(SIZES[733] - 1, 1), at(SIZES[733], 0), at((1 << 31) - 1, 1)], [Some(-733), None, None]);
    assert!((0..733).all(|s| at(SIZES[s] - 1, 0) == Some(s as i16) && at(SIZES[s], 0) == Some(s as i16 + 1)));
}

#[test]
fn slots_take_all_words() {
    let x = Vec::from_iter((0..256).map(|i| [i64::MIN, i64::MAX, -1, 0][i % 4]));
    let again = ring::from_slots(&ring::slots(&x));
    assert!((0..256).all(|i| again[i] == Fp::from_i128(x[i] as i128)));
}
