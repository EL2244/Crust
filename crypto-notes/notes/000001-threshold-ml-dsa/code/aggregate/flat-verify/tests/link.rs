//! Tests of the plane maps, the link's bases and the sums of its leaves (moraine-flat.md, sections 4 and 5).
include!("kit/name.rs");
mod parts;

use flat_verify::Check;
use flat_verify::Form;
use flat_verify::Refusal;
use flat_verify::Serial;
use flat_verify::e::E;
use flat_verify::e::eq_at;
use flat_verify::e::eq_table;
use flat_verify::fp;
use flat_verify::fq;
#[cfg(feature = "vector")]
use flat_verify::lanes::{Best, Lanes, Plain};
use flat_verify::link::Generators;
use flat_verify::link::Point;
use flat_verify::link::ROW_WORDS;
use flat_verify::link::Shape;
use flat_verify::link::Share;
use flat_verify::link::Side;
use flat_verify::link::merge;
use flat_verify::planes;
use flat_verify::planes::Part;
use parts::*;
use std::array::from_fn;

/// A product by a fixed element gives the field's product, and plain and best lanes agree on it.
#[cfg(feature = "vector")]
#[test]
fn products_in_lanes() {
    use flat_verify::link::bases::{Prime, Times};
    use flat_verify::words::{self, Words};
    use flat_verify::{fp::Fp, fq::F};
    fn check<T: Prime<D> + std::fmt::Debug, const D: usize>(g: &mut Random) {
        for round in 0..300 {
            let mut word = |extreme: bool| {
                if extreme { T::MODULUS - 1 } else { g.word() % T::MODULUS }
            };
            let a = T::of(from_fn(|_| word(round % 3 == 0)));
            let x: [[u64; 8]; D] = from_fn(|_| from_fn(|k| word(k == 0) * u64::from(k != 1)));
            let lane = |v: &[[u64; 8]; D], k: usize| -> [u64; D] { from_fn(|t| v[t][k]) };
            let plain = Times::new(a).apply::<words::Plain>(&x).map(Words::words);
            let best = Times::new(a).apply::<<Best as Lanes>::Words>(&x);
            assert_eq!(plain, best.map(Words::words));
            for k in 0..8 {
                assert_eq!(lane(&plain, k), (a * T::of(lane(&x, k))).coordinates())
            }
            let other = a + T::of(from_fn(|t| (t == 0).into()));
            assert_ne!(plain, Times::new(other).apply::<words::Plain>(&x).map(Words::words))
        }
    }
    check::<F, { fq::DEGREE }>(&mut Random(40));
    check::<Fp, { fp::DEGREE }>(&mut Random(41))
}
/// The planes, weights and digest places match section 4, and their sums over 4,096 entries fit in a word.
#[test]
fn maps_follow_the_text() {
    let sum = |parts: &[Part]| (parts.len(), parts.iter().map(|p| u64::from(p.weight)).sum::<u64>());
    let (whole, half) = (planes::over_f(Form::Whole), planes::over_f(Form::Half));
    assert_eq!(sum(&whole), (246, 63_904_009));
    let fits = |total: u64, modulus: u64| u128::from(total) * 4096 * u128::from(modulus - 1) < 1 << 64;
    assert!(fits(sum(&whole).1, fq::Q.into()) && fits(15 * 127 + 7, fp::P) && !fits(2049, fp::P));
    assert_eq!(sum(&half), (220, 5 * 2 * 524_091 + 6 * 2 * 523_777));
    assert_eq!(sum(&planes::digits(Form::Whole, 7)), (108, 15 * 127 + 7));
    assert_eq!(sum(&planes::digits(Form::Half, 7)), (100, 14 * 127 + 3));
    let hints: Vec<usize> = planes::digits(Form::Whole, 7)[100..].iter().map(|p| p.plane).collect();
    assert_eq!(hints, [122, 146, 170, 194, 218, 242, 250, 251]);
    for (plane, p) in half.iter().enumerate() {
        let top = if plane < 100 { 523_895 } else { 523_267 };
        let weight = if plane % 20 == 19 { top } else { 1 << (plane % 20) };
        assert_eq!((p.plane, p.segment, p.weight), (plane, plane / 20, weight))
    }
    for form in [Form::Whole, Form::Half] {
        for (place, p) in planes::digits(form, 7).iter().enumerate() {
            assert!(place >= 100 || p.plane == place);
            assert_eq!((p.segment, p.weight), (place / 7, 1 << (place % 7)))
        }
    }
}
#[test]
fn roots_and_leaves_meet_their_sums() {
    let mut r = Random(31);
    let eta: [E; ROW_WORDS] = from_fn(|_| r.e());
    let mut rows: Vec<[u64; ROW_WORDS]> = (0..16).map(|_| from_fn(|_| r.word())).collect();
    (rows[0], rows[1]) = ([0; ROW_WORDS], [u64::MAX; ROW_WORDS]);
    let best = Generators::of(&eta, true, &Serial);
    let roots: Vec<E> =
        rows.iter().map(|row| eta.iter().zip(row).map(|(e, v)| e.pow(*v)).product()).collect();
    assert!(best.roots(&rows, &[], &Serial) == roots);
    #[cfg(feature = "vector")]
    let plain = Generators::new::<Plain>(&eta, &Serial);
    #[cfg(feature = "vector")]
    assert!(plain.roots_in::<Plain>(&rows, &[], &Serial) == roots);
    let (ring, digest) =
        (Point { slot: r.fs(6), coefficient: r.fs(8) }, Point { slot: r.fps(6), coefficient: r.fps(8) });
    let (ring_weights, digit_weights) = (r.fs(12), r.fps(16));
    for (form, slots) in [(Form::Whole, 1), (Form::Whole, 29), (Form::Half, 33), (Form::Whole, 64)] {
        let shape = Shape { n: 6, r: 5, slots };
        let point: Vec<E> = (0..shape.log_words() + 6).map(|_| r.e()).collect();
        let side = || {
            let over_f = Share::of_planes(planes::over_f(form), shape, &ring, &ring_weights);
            Side::of_block(
                shape,
                &point,
                over_f,
                Share::of_planes(planes::digits(form, 7), shape, &digest, &digit_weights),
            )
        };
        let sums = side().sums(&Threads, &best).unwrap();
        #[cfg(feature = "vector")]
        assert_eq!(side().sums_in::<Plain>(&Serial, &plain), Ok(sums), "{slots} slots");
        if slots == 1 {
            let side = side();
            let (planes, entries) = (eq_table(&side.plane), eq_table(&side.entry));
            let (ring, digest) = (fq::eq_table(&side.ring.entry), fp::eq_table(&side.digest.entry));
            let sum = |parts: &[Part], eta: &[E], exponents: &dyn Fn(usize, usize) -> Vec<u64>| -> E {
                let leaf = |p: &Part, x: usize| {
                    let base: E = eta.iter().zip(exponents(p.segment, x)).map(|(g, k)| g.pow(k)).product();
                    planes[p.plane] * entries[x] * base.pow(p.weight.into()).plus_one()
                };
                parts.iter().map(|p| (0..16).map(|x| leaf(p, x)).sum::<E>()).sum()
            };
            let over_f = |m: usize, x: usize| (ring_weights[m] * ring[x]).0.map(u64::from).to_vec();
            let over_fp = |m: usize, x: usize| (digit_weights[m] * digest[x]).0.to_vec();
            let want =
                [sum(&side.ring.parts, &eta, &over_f), sum(&side.digest.parts, &eta[fq::DEGREE..], &over_fp)];
            assert_eq!(sums, want)
        }
    }
}
#[test]
fn merged_points_keep_the_product_of_weights() {
    let mut r = Random(32);
    let (a, b, value): (Vec<E>, Vec<E>, E) =
        ((0..4).map(|_| r.e()).collect(), (0..4).map(|_| r.e()).collect(), r.e());
    let (point, scaled) = merge(&a, &b, value).unwrap();
    let factor: E = a.iter().zip(&b).map(|(x, y)| (*x + *y).plus_one()).product();
    assert!(
        scaled * factor == value && (0..16).all(|x| eq_at(&a, x) * eq_at(&b, x) == factor * eq_at(&point, x))
    );
    let pole = [&a[..3], &[b[3].plus_one()]].concat();
    assert_eq!(merge(&pole, &b, value).err(), Some(Refusal(Check::Pole)))
}
