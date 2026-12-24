//! The arithmetic against big integers, at random values and at the edges.
use glaze_lasting::code;
use glaze_lasting::deal;
use glaze_lasting::draws::{self, Draws};
use glaze_lasting::matrix::{Matrix, SIZES};
use glaze_lasting::pairs::Pairs;
use glaze_lasting::params::{self, Chain};
use glaze_lasting::ring::{self, Vectors};
use glaze_lasting::zq::four::{self, Four};
use glaze_lasting::zq::many::{self, Start};
use glaze_lasting::zq::{self, Sum, Zq};
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use moulin_mpc::toss::Coin;
use num_bigint::{BigInt, Sign};

fn q() -> BigInt {
    (BigInt::from(1) << 132) - 10_239
}

fn big(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

fn wide(x: &BigInt) -> I192 {
    let mut b = x.to_signed_bytes_le();
    b.resize(24, if x.sign() == Sign::Minus { 255 } else { 0 });
    I192([0, 1, 2].map(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())))
}

fn modulo(x: &BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

fn z(x: &BigInt) -> Zq {
    Zq::from_big(wide(&modulo(x, &q())))
}

fn stream(label: &str) -> Stream {
    Xof::labelled(label.as_bytes()).finish()
}

fn residues(label: &str, count: usize) -> Vec<Zq> {
    let mut s = stream(label);
    (0..count).map(|_| Zq::draw(&mut s)).collect()
}

/// Values at the borders of limbs and of the range, and some drawn ones.
fn edges() -> Vec<BigInt> {
    let mut out: Vec<BigInt> = residues("edges", 12).iter().map(|x| big(x.value())).collect();
    for k in [0, 1, 13, 14, 43, 44, 45, 64, 87, 88, 89, 128, 131] {
        for d in [-1, 0, 1] {
            out.push(modulo(&((BigInt::from(1) << k) + d), &q()));
            out.push(modulo(&(q() - (BigInt::from(1) << k) + d), &q()));
        }
    }
    out.extend([0, 1, 2].map(|d| q() / 2 + d - 1));
    out.extend([10_238, 10_239, 10_240].map(BigInt::from));
    out
}

#[test]
fn the_field_meets_big_integers() {
    let (all, q) = (edges(), q());
    assert_eq!(big(zq::Q), q);
    for a in &all {
        let x = z(a);
        assert_eq!(big(x.value()), *a);
        assert_eq!(big(x.centred()), if a * 2 > q { a - &q } else { a.clone() });
        assert_eq!(big((-x).value()), modulo(&-a, &q));
        assert_eq!((x.any() == 0, x.masked(0).any(), x.masked(u64::MAX)), (*a == 0.into(), 0, x));
        assert_eq!(BigInt::from_bytes_le(Sign::Plus, &x.bytes()), *a);
        for b in &all {
            let y = z(b);
            assert_eq!(big((x + y).value()), modulo(&(a + b), &q));
            assert_eq!(big((x - y).value()), modulo(&(a - b), &q));
            assert_eq!(big((x * y).value()), modulo(&(a * b), &q));
        }
    }
    for x in residues("inverse", 3).into_iter().chain([Zq::ONE, -Zq::ONE]) {
        assert_eq!(x * x.inverse(), Zq::ONE);
    }
    assert_eq!(Zq::ZERO.inverse(), Zq::ZERO);
}

#[test]
fn integers_of_each_width_reduce() {
    let (q, p) = (q(), BigInt::from(P));
    let mut values = vec![BigInt::from(0)];
    for k in [0, 43, 44, 63, 64, 127, 128, 131, 132, 133, 176, 190] {
        for d in [-10_240, -10_239, -1, 0, 1] {
            let x: BigInt = (BigInt::from(1) << k) + d;
            values.extend([x.clone(), -x]);
        }
    }
    let end: BigInt = BigInt::from(1) << 191;
    values.extend([&end - 1, -end, q.clone(), -q.clone(), p.clone()]);
    for x in &values {
        assert_eq!(big(Zq::from_big(wide(x)).value()), modulo(x, &q));
        assert_eq!(BigInt::from(draws::mod_p(wide(x)).value()), modulo(x, &p));
        if let Ok(x128) = i128::try_from(x) {
            assert_eq!(big(Zq::from_i128(x128).value()), modulo(x, &q));
        }
        if let Ok(x64) = i64::try_from(x) {
            assert_eq!(big(Zq::from_i64(x64).value()), modulo(x, &q));
        }
        if x.bits() < 190 {
            for y in [0, 1, P / 2, P / 2 + 1, P - 1] {
                let gap = big(draws::near(wide(x), Fp::residue(y))) - x;
                assert!(modulo(&(&gap + x - y), &p) == 0.into() && (&gap * 2i32).magnitude() < p.magnitude());
            }
        }
    }
    for (low, top) in [(u128::MAX, u64::MAX), (u128::MAX, 15), (0, 16), (u128::MAX - 10_238, 15)] {
        let x = BigInt::from(low) + (BigInt::from(top) << 128);
        assert_eq!(big(Zq::from_words(low, top).value()), modulo(&x, &q));
    }
    assert_eq!(big(Zq::from_u64(u64::MAX).value()), u64::MAX.into());
}

#[test]
fn long_sums_of_the_largest_products_reduce() {
    let (top, count, small) = (-Zq::ONE, 1u64 << 22, (1u64 << 46) - 1);
    let (mut products, mut smalls) = (Sum::ZERO, Sum::ZERO);
    for _ in 0..count {
        products.add_product(&top, &top);
        smalls.add_small(&top, small);
    }
    assert_eq!(products.reduce(), Zq::from_u64(count));
    assert_eq!(smalls.reduce(), -(Zq::from_u64(count) * Zq::from_u64(small)));
    let (a, b) = (residues("a", 700), residues("b", 700));
    let whole: BigInt = a.iter().zip(&b).map(|(x, y)| big(x.value()) * big(y.value())).sum();
    assert_eq!(zq::dot(&a, &b), z(&whole));
}

#[test]
fn four_lanes_meet_the_field() {
    let all: Vec<Zq> = edges().iter().map(z).collect();
    for (i, x) in all.windows(4).enumerate() {
        let y = [0, 1, 2, 3].map(|l| all[(7 * i + 11 * l) % all.len()]);
        let (a, b) = (Four::at(x, 0), Four::of(&y));
        let each = |f: &dyn Fn(Zq, Zq) -> Zq| [0, 1, 2, 3].map(|l| f(x[l], y[l]));
        assert_eq!((a.residues(), a.twice().residues()), (each(&|p, _| p), each(&|p, _| p + p)));
        // Eight steps on one side, as in a transform, and a product on the longest limbs.
        let (t, mut sum, mut less, eight) = (a.times(&b), a, a, Zq::from_u64(8));
        for _ in 0..8 {
            (sum, less) = (sum.both(&t).0, less.both(&t).1);
        }
        assert_eq!(sum.residues(), each(&|p, q| p + eight * p * q));
        assert_eq!(less.residues(), each(&|p, q| p - eight * p * q));
        assert_eq!(less.times(&b).residues(), each(&|p, q| (p - eight * p * q) * q));
    }
    let top = Four::of(&[-Zq::ONE; 4]);
    assert_eq!(four::products(&[top.twice(); 64], &[top; 64]).residues(), [Zq::from_u64(128); 4]);
    // The longest sums: 204 products, and 102 with one factor twice as long.
    assert_eq!(four::products(&[top; 204], &[top; 204]).residues(), [Zq::from_u64(204); 4]);
    assert_eq!(four::products(&[top.twice(); 102], &[top; 102]).residues(), [Zq::from_u64(204); 4]);
    for count in [0, 1, 5, 255, 256, 257, 683] {
        let (a, b) = (residues("a", count), residues("b", count));
        let (mut x, mut y) = (vec![top; count.div_ceil(4)], vec![top; count.div_ceil(4)]);
        four::group(&a, &mut x);
        four::group(&b, &mut y);
        assert_eq!(four::dot(&x, &y), zq::dot(&a, &b));
    }
    assert_eq!(four::dot(&[top; 1_000], &[top; 1_000]), Zq::from_u64(4_000));
    let mut five = vec![Zq::ONE; 5];
    Four::gather(&all, 1, 2).scatter(&mut five, 0, 2);
    assert_eq!(five, [all[1], Zq::ONE, all[3], Zq::ONE, all[5]]);
    assert_eq!(Four::gather(&all[..4], 1, 2).residues(), [all[1], all[3], Zq::ZERO, Zq::ZERO]);
}

#[test]
fn grouped_rows_give_the_same_sums() {
    for count in [1, 12, 49, 8_192] {
        let (a, b, table) =
            (residues("a", count), vec![-Zq::ONE; count], code::encode(&residues("rows", count + 30)));
        let due = [code::dot(&code::encode(&a), &table, 0), code::dot(&code::encode(&b), &table, 0)];
        assert_eq!(code::dots(&[code::encode_grouped(&a), code::encode_grouped(&b)], &table), due);
    }
}

#[test]
fn streams_side_by_side_give_the_draws_of_each() {
    // The parts end at each place near the end of a block, and take lengths of one, two and three bytes.
    for size in [0, 31, 32, 120, 125, 126, 127, 128, 129, 130, 131, 8_191, 8_192] {
        let (part, key, count) = (vec![7u8; size], [9u8; 32], size % 19);
        let starts =
            [Start::new(None, "a/b", &[1], &[&part]), Start::new(Some(&key), "c", &[2, 3], &[&part, &[]])];
        let (mut plain, mut keyed) = (Xof::labelled(b"a/b"), Xof::kmac256(&key, b"c"));
        [&[1][..], &part].iter().for_each(|p| plain.absorb_string(p));
        [&[2, 3][..], &part, &[]].iter().for_each(|p| keyed.absorb_string(p));
        let (mut due, mut got) = (vec![Zq::ZERO; 2 * count], vec![Zq::ONE; 2 * count]);
        Zq::fill(&mut plain.finish(), &mut due[..count]);
        Zq::fill(&mut keyed.finish_kmac_xof(), &mut due[count..]);
        many::fill(&starts, count, &mut got);
        assert_eq!(got, due);
    }
    // A share of zero is the signed sum of the streams of its pairs, for each place and past one run of lanes.
    let (members, set) = (deal::members(3, 12, &[1; 32]), [0, 1, 2, 4, 5, 6, 7, 8, 9, 11]);
    let mut total = vec![Zq::ZERO; 11];
    for place in 0..set.len() {
        let (pairs, mut got, mut due) =
            (Pairs::new(&members[set[place]], &set), [Zq::ZERO; 11], [Zq::ZERO; 11]);
        pairs.add_zero_q("pad", &[b"x"], &mut got);
        pairs.add_zero_q("pad", &[b"x"], &mut total);
        for other in (0..set.len()).filter(|&l| l != place) {
            let mut s = pairs.stream(other, "pad", [set[place.min(other)], set[place.max(other)]], &[b"x"]);
            due.iter_mut()
                .for_each(|x| if place < other { *x += Zq::draw(&mut s) } else { *x -= Zq::draw(&mut s) });
        }
        assert_eq!(got, due);
    }
    assert_eq!(total, [Zq::ZERO; 11]);
}

#[test]
fn packing_has_one_form() {
    for count in [0, 1, 2, 3, 31] {
        let (values, mut bytes) = (residues("pack", count), Vec::new());
        zq::pack(&values, &mut bytes);
        assert_eq!((bytes.len(), zq::unpack(&bytes, count)), (zq::bytes(count), Some(values)));
        bytes.push(0);
        assert_eq!(zq::unpack(&bytes, count), None);
    }
    let at = |x: BigInt, count| {
        let mut b = x.to_bytes_le().1;
        b.resize(zq::bytes(count), 0);
        zq::unpack(&b, count)
    };
    assert_eq!(at(q() - 1, 1), Some(vec![-Zq::ONE]));
    for x in [q(), q() + 1, (BigInt::from(1) << 132) - 1, BigInt::from(1) << 132, BigInt::from(1) << 135] {
        assert_eq!(at(x, 1), None);
    }
    assert_eq!((at((q() - 1) << 132, 2), at(q() << 132, 2)), (Some(vec![Zq::ZERO, -Zq::ONE]), None));
}

#[test]
fn weights_interpolate() {
    let (set, c) = ([0, 2, 3, 7, 30], residues("poly", 5));
    let at = |x: i64| c.iter().rev().fold(Zq::ZERO, |y, a| y * Zq::from_i64(x) + *a);
    for x in [0, 5, 44] {
        let sum = (0..5).fold(Zq::ZERO, |s, l| s + zq::lagrange(&set, l, x) * at(set[l] as i64 + 1));
        assert_eq!(sum, at(x));
    }
}

/// The product of two elements, term by term.
fn times(a: &[Zq], b: &[Zq]) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; 256];
    for i in 0..256 {
        for j in 0..256 {
            let t = a[i] * b[j];
            if i + j < 256 { out[i + j] += t } else { out[i + j - 256] -= t }
        }
    }
    out
}

fn ahead(x: &[Zq]) -> Vec<Zq> {
    let mut x = x.to_vec();
    ring::forward(&mut x);
    x
}

fn back(x: &[Zq]) -> Vec<Zq> {
    let mut x = x.to_vec();
    ring::backward(&mut x);
    x
}

#[test]
fn the_transform_gives_values_at_the_named_roots() {
    let (x, y) = (residues("x", 512), residues("y", 256));
    let (hat, psi) = (ahead(&x), Zq::from_u64(5).pow(wide(&((q() - 1) / 512))));
    for i in [0usize, 1, 2, 77, 255] {
        let root = psi.pow(I192::from_i64(2 * (i as u8).reverse_bits() as i64 + 1));
        for e in 0..2 {
            assert_eq!(
                hat[256 * e + i],
                x[256 * e..256 * e + 256].iter().rev().fold(Zq::ZERO, |s, c| s * root + *c)
            );
        }
    }
    assert_eq!(back(&hat), x);
    for count in [1, 4, 5] {
        let top = vec![-Zq::ONE; 256 * count];
        assert_eq!((back(&ahead(&top)), ahead(&back(&top))), (top.clone(), top));
    }
    let product: Vec<Zq> = hat.iter().zip(ahead(&y)).map(|(a, b)| *a * b).collect();
    assert_eq!(back(&product), times(&x[..256], &y));
}

#[test]
fn the_maps_on_vectors_agree_with_products_of_elements() {
    let (samples, rank) = (2, 3);
    let v = Vectors::new(&[1; 64], &[2; 64], samples, rank);
    // The unit vectors show the entries of each a_j, which are the draws of its stream in order.
    let entry = |j: usize, u: usize| {
        let mut unit = vec![Zq::ZERO; 256 * rank];
        unit[256 * u..256 * u + 256].fill(Zq::ONE);
        v.inner(&unit)[256 * j..256 * j + 256].to_vec()
    };
    let mut x = Xof::labelled(b"glaze-lasting/vector");
    [&[1u8; 64][..], &[2; 64], &[1, 0]].iter().for_each(|part| x.absorb_string(part));
    let mut s = x.finish();
    let drawn: Vec<Zq> = (0..256 * rank).map(|_| Zq::draw(&mut s)).collect();
    assert!((0..rank).all(|u| entry(1, u).iter().eq(drawn.iter().skip(u).step_by(rank))));
    let (x, t, g) = (residues("x", 256 * rank), residues("t", 256 * 6), residues("g", 256 * samples));
    let (inner, quadratic) = (back(&v.inner(&ahead(&x))), back(&v.quadratic(&ahead(&t))));
    for j in 0..samples {
        let a: Vec<Vec<Zq>> = (0..rank).map(|u| back(&entry(j, u))).collect();
        let (mut linear, mut square, mut at) = (vec![Zq::ZERO; 256], vec![Zq::ZERO; 256], 0);
        for u in 0..rank {
            linear.iter_mut().zip(times(&a[u], &x[256 * u..256 * u + 256])).for_each(|(s, y)| *s += y);
            for w in u..rank {
                let term = times(&times(&a[u], &a[w]), &t[256 * at..256 * at + 256]);
                square.iter_mut().zip(term).for_each(|(s, y)| *s += if u == w { y } else { y + y });
                at += 1;
            }
        }
        assert_eq!(
            (&inner[256 * j..256 * j + 256], &quadratic[256 * j..256 * j + 256]),
            (&linear[..], &square[..])
        );
    }
    assert_eq!(zq::dot(&v.adjoint(&g), &x), zq::dot(&g, &inner));
    let other = |store, sid| Vectors::new(&[store; 64], &[sid; 64], samples, rank).inner(&x)[0];
    assert!(other(1, 2) != other(3, 2) && other(1, 2) != other(1, 3));
}

#[test]
fn the_maps_hold_at_the_caps() {
    let (v, top) = (Vectors::new(&[1; 64], &[2; 64], 64, 32), vec![-Zq::ONE; 256 * 528]);
    let (inner, quadratic) = (v.inner(&top), v.quadratic(&top));
    assert!((0..256 * 64).all(|i| quadratic[i] == -(inner[i] * inner[i])));
    let (mut last, mut unit) = (Xof::labelled(b"glaze-lasting/vector"), vec![Zq::ZERO; 256 * 32]);
    [&[1u8; 64][..], &[2; 64], &[63, 0]].iter().for_each(|part| last.absorb_string(part));
    unit[0] = Zq::ONE;
    assert_eq!(v.inner(&unit)[256 * 63], Zq::draw(&mut last.finish()));
    let (g, x) = (residues("g", 256 * 64), residues("x", 256 * 32));
    assert_eq!(zq::dot(&v.adjoint(&g), &x), zq::dot(&g, &back(&v.inner(&ahead(&x)))));
    let (v, g) = (Vectors::new(&[1; 64], &[2; 64], 204, 2), residues("g", 256 * 204));
    assert_eq!(zq::dot(&v.adjoint(&g), &x[..512]), zq::dot(&g, &back(&v.inner(&ahead(&x[..512])))));
}

#[test]
fn slots_and_functionals_modulo_p() {
    let mut s = stream("slots");
    let mut word = || {
        let mut b = [0u8; 8];
        s.squeeze(&mut b);
        i64::from_le_bytes(b)
    };
    let mut x: Vec<i64> = (0..512).map(|_| word()).collect();
    x[..4].copy_from_slice(&[i64::MIN, i64::MAX, -1, 0]);
    let (slots, root) = (ring::slots(&x), Fp::from_i64(7).pow((P - 1) / 512));
    for i in [0, 1, 255, 256, 300] {
        let at = root.pow(2 * (i as u64 % 256) + 1);
        let element = &x[i / 256 * 256..i / 256 * 256 + 256];
        assert_eq!(slots[i], element.iter().rev().fold(Fp::ZERO, |y, c| y * at + Fp::from_i128(*c as i128)));
    }
    let again = ring::from_slots(&slots);
    assert!((0..512).all(|i| again[i] == Fp::from_i128(x[i] as i128)));
    let w: Vec<Fp> = (0..512).map(|_| Fp::from_i128(word() as i128)).collect();
    let phi = ring::functional(&w);
    assert!(phi.iter().all(|f| 2 * f.unsigned_abs() < P));
    let sum: i128 = (0..512).map(|i| phi[i] as i128 * x[i] as i128 % P as i128).sum();
    assert_eq!(Fp::from_i128(sum), Fp::dot(&w, &slots));
}

#[test]
fn the_rounding_of_multiply_is_exact() {
    let (q, p) = (q(), BigInt::from(P));
    for bits in [46, 47, 48, 49, 52] {
        let mut values = edges();
        // The values on both sides of each kind of half.
        for k in [0u64, 1, 12_345, (1 << bits) - 2, (1 << bits) - 1] {
            let half = (&q * (2 * k + 1)) >> (bits + 1);
            values.extend([-1, 0, 1, 2].map(|d| &half + d));
        }
        for y in values {
            let due = ((&y << (bits + 1)) + &q) / (&q * 2) % (BigInt::from(1) << bits);
            assert_eq!(BigInt::from(ring::top_bits(z(&(&y * &p)), bits)), due);
        }
    }
    assert_eq!([2, 3, 4, 5, 13, 17, 25, 32].map(params::product_bits), [46, 46, 47, 47, 48, 48, 49, 49]);
}

#[test]
fn decode_returns_the_sum_modulo_p() {
    // Shares of a short element, under uniform pads that add up to zero modulo Q, decode to its slots.
    let (bits, draws) = (params::product_bits(17), Draws::new(&[3; 64], &[4; 64]));
    let (mut sums, mut total) = (vec![0u64; 256], vec![I192::ZERO; 256]);
    let mut pad = vec![Zq::ZERO; 256];
    for i in 0..17 {
        let (x, mask) = (draws.chain("pm", i, params::PRODUCT, 256), draws.uniform_q("pad", i, 256));
        for c in 0..256 {
            let moved = if i < 16 { mask[c] } else { -pad[c] };
            pad[c] += moved;
            total[c] = total[c].add(x[c]);
            sums[c] = (sums[c] + ring::top_bits(Zq::from_big(x[c]) + moved, bits)) & ((1 << bits) - 1);
        }
    }
    let due: Vec<i64> = total.iter().map(|x| draws::mod_p(*x).centred()).collect();
    assert_eq!(ring::decode(&sums, bits), ring::slots(&due).to_vec());
    let (half, one) = ((1u128 << (bits - 1)).div_ceil(P as u128) as u64, -draws::mod_p(zq::Q));
    let (mut below, mut above) = (vec![0; 256], vec![0; 256]);
    (below[0], above[0]) = (half - 1, half);
    assert_eq!((ring::decode(&below, bits)[9], ring::decode(&above, bits)[9]), (Fp::ZERO, one));
}

/// The weights of a chain, with its extra one.
fn weights(chain: Chain) -> Vec<BigInt> {
    let mut a = vec![BigInt::from(1), BigInt::from(6)];
    while a.len() < chain.draws {
        a.push(&a[a.len() - 1] * 7 - &a[a.len() - 2]);
    }
    a.push(big(chain.extra));
    a
}

#[test]
fn chains_have_their_widths_and_tops() {
    let draws = Draws::new(&[5; 64], &[6; 64]);
    let chains =
        [params::NOISE, params::PROJECTION, params::PRODUCT, params::LANE, params::LIFT, params::TIE];
    for chain in chains {
        let (a, x) = (weights(chain), draws.chain("chain", 0, chain, 4_001));
        assert_eq!(big(draws::top(chain)), a.iter().sum::<BigInt>() * 155);
        let variance: BigInt = a.iter().map(|w| w * w).sum::<BigInt>() * 17_424 / 100;
        let squares: BigInt = x.iter().map(|v| big(*v) * big(*v)).sum();
        let sum: BigInt = x.iter().map(|v| big(*v)).sum();
        assert!(&squares * 10 > &variance * 9 * 4_001 && &squares * 10 < &variance * 11 * 4_001);
        assert!(&sum * &sum < &variance * 4_001 * 25);
        // The low bits are spread too, so that each piece of a weight counts.
        assert!((1_800..2_200).contains(&x.iter().filter(|v| v.0[0] & 1 == 1).count()));
        assert_eq!(
            draws.chain("chain", 0, chain, 6).iter().map(|v| big(*v)).collect::<Vec<_>>(),
            x[..6].iter().map(|v| big(*v)).collect::<Vec<_>>()
        );
    }
    // A phase fits 58 bits.
    assert!(big(draws::top(params::NOISE)) + (BigInt::from(1) << 56) < BigInt::from(1) << 58);
}

#[test]
fn a_chain_is_the_weighted_sum_of_single_draws() {
    let draws = Draws::new(&[5; 64], &[6; 64]);
    let single = draws.chain("sum", 1, Chain { draws: 1, extra: I192::ZERO }, 4 * 45);
    for chain in [params::PRODUCT, params::LIFT] {
        let (a, x) = (weights(chain), draws.chain("sum", 1, chain, 4));
        for j in 0..4 {
            assert_eq!(big(x[j]), a.iter().enumerate().map(|(k, w)| w * big(single[4 * k + j])).sum());
        }
    }
}

#[test]
fn a_single_draw_is_gauss_on_sixteen_bytes() {
    let (draws, mut seeds) = (Draws::new(&[7; 64], &[8; 64]), [0u8; 256]);
    draws.bytes("g", 2, &mut seeds);
    let x = draws.chain("g", 2, Chain { draws: 1, extra: I192::ZERO }, 400);
    let mut streams: Vec<Stream> = seeds.chunks(64).map(|seed| Xof::shake256().with(seed).finish()).collect();
    for i in 0..400 {
        let mut b = [0u8; 16];
        streams[i % 4].squeeze(&mut b);
        let word = u128::from_le_bytes(b);
        let count = moulin_core::gauss::tables::WIDE.iter().filter(|&&tail| tail > word >> 1).count() as i64;
        assert_eq!(x[i].low_i64(), if word & 1 == 1 { -count } else { count });
    }
}

#[test]
fn each_name_number_secret_and_sid_has_its_stream() {
    let first = |secret, sid, name, number| {
        let (d, mut b) = (Draws::new(&[secret; 64], &[sid; 64]), [0u8; 16]);
        d.bytes(name, number, &mut b);
        let chain = d.chain(name, number, params::NOISE, 4).iter().map(|x| x.0[0]).collect::<Vec<_>>();
        (b, d.uniform_p(name, number, 1)[0].value(), d.uniform_q(name, number, 1)[0].bytes(), chain)
    };
    let own = first(1, 2, "a", 3);
    assert_eq!(own, first(1, 2, "a", 3));
    for other in
        [first(9, 2, "a", 3), first(1, 9, "a", 3), first(1, 2, "b", 3), first(1, 2, "a", 3 + (1 << 20))]
    {
        assert!(
            own.0 != other.0
                && own.1 != other.1
                && own.2 != other.2
                && (0..4).all(|j| own.3[j] != other.3[j])
        );
    }
    assert!(own.3[0] != own.3[1] && own.3[1] != own.3[2] && own.3[2] != own.3[3] && own.3[0] != own.3[3]);
}

#[test]
fn the_table_is_that_of_its_gaussian() {
    let one: BigInt = BigInt::from(1) << 300;
    // exp(-1/32768), and from it exp(-x^2/32768) by the steps 2 x + 1.
    let (mut unit, mut term) = (one.clone(), one.clone());
    for k in 1..40 {
        term = -term / (32_768 * k);
        unit += &term;
    }
    let (mut rho, mut step, twice) = (vec![one.clone()], unit.clone(), (&unit * &unit) >> 300);
    for x in 0..2_600 {
        rho.push((&rho[x] * &step) >> 300);
        step = (&step * &twice) >> 300;
    }
    let total: BigInt = rho.iter().sum::<BigInt>() * 2 - &one;
    let mut sum = (&rho[0] << 31) / &total;
    for x in 0..SIZES.len() {
        assert_eq!(sum, SIZES[x].into());
        sum += (&rho[x + 1] << 32) / &total;
    }
    assert_eq!((sum, (1u32 << 31) - SIZES[733]), (SIZES[733].into(), 379));
}

#[test]
fn the_matrix_reads_its_streams_word_by_word() {
    let (toss, n) = (Coin::on([1; 64], 1, [2; 64]), 4_096);
    let g = Matrix::read(&toss, n);
    for r in [0, 1, 6, 47] {
        let (mut s, mut row) = (toss.stream(0, r), Vec::new());
        while row.len() < n {
            let word = u32::from_le_bytes(s.bytes());
            let size = SIZES.partition_point(|&x| x <= word >> 1);
            row.extend((size < 734).then_some(if word & 1 == 1 { -(size as i16) } else { size as i16 }));
        }
        assert_eq!(g.row(r), row);
    }
    let (v, chi) =
        (Vec::from_iter((0..n as i64).map(|c| (c * c * c - (1 << 35)) << 24 | c)), residues("chi", 48));
    let (product, back) = (g.times(&v), g.back(&chi));
    for r in 0..48 {
        assert_eq!(product[r], (0..n).map(|c| g.row(r)[c] as i128 * v[c] as i128).sum());
    }
    for c in [0, 1, n - 1] {
        assert_eq!(back[c], (0..48).fold(Zq::ZERO, |s, r| s + chi[r] * Zq::from_i64(g.row(r)[c] as i64)));
    }
    let top = Matrix::of(vec![-733; 48 * 16_384]);
    assert_eq!(top.times(&vec![-(1 << 60) + 1; 16_384])[47], 733 * 16_384 * ((1 << 60) - 1));
    assert_eq!(top.back(&[-Zq::ONE; 48])[5], Zq::from_u64(48 * 733));
    assert!(!top.short());
}

/// Two rows of entries 256 and 256 * sign, on count columns each. The argument both counts shared columns.
fn rows(count: usize, both: usize, sign: i16) -> Matrix {
    let n = 16_384;
    let mut g = vec![0i16; 48 * n];
    g[7 * n..7 * n + count].fill(256);
    g[30 * n + count - both..30 * n + 2 * count - both].fill(256 * sign);
    Matrix::of(g)
}

#[test]
fn k2_holds_up_to_its_bound_and_not_above() {
    for n in [256, 4_096, 16_384] {
        assert!(Matrix::read(&Coin::on([n as u8; 64], 1, [3; 64]), n).short());
    }
    // The largest eigenvalue is 256^2 (count + both), and the bound is 256^2 times 4,915.2.
    for sign in [1, -1] {
        assert!(rows(4_915, 0, sign).short() && !rows(4_916, 0, sign).short());
        assert!(rows(3_000, 1_915, sign).short() && !rows(3_000, 1_916, sign).short());
    }
    // One row whose squared length is 322,122,545 or 322,122,552, on both sides of the bound.
    let edge = |last: [i16; 2]| {
        let mut g = vec![0i16; 48 * 8_192];
        g[..4_915].fill(256);
        g[4_915..4_918].copy_from_slice(&[114, last[0], last[1]]);
        Matrix::of(g).short()
    };
    assert!(edge([10, 3]) && !edge([10, 4]));
    // A squared length just above 2^32.
    let mut g = vec![0i16; 48 * 8_192];
    g[..7_994].fill(733);
    assert!(!Matrix::of(g).short());
}

#[test]
fn two_values_out_of_range_do_not_cancel() {
    let (mut first, mut last) = ([0u8; 66], [255u8; 17]);
    for at in [0, 33] {
        first[at..at + 16].fill(255);
        first[at + 16] = 15;
    }
    last[16] = 31;
    assert!([(&first[..], 4), (&[255; 33], 2), (&last, 1)].iter().all(|x| zq::unpack(x.0, x.1).is_none()));
}
