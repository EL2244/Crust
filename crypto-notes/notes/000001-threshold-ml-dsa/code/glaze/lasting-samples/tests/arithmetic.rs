//! Residues modulo Q2 and inner products against big integers.
use glaze_lasting_samples::inner::{Label, Part, Use, Vectors, inner};
use glaze_lasting_samples::lanes::prefix_bytes;
use glaze_lasting_samples::wide::{self, Modulus, Q2};
use glaze_lasting_samples::zq::{Q, Zq};
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use num_bigint::{BigInt, Sign};

fn big(x: I192) -> BigInt {
    BigInt::from_signed_bytes_le(&x.0.map(u64::to_le_bytes).concat())
}

fn small(x: &BigInt) -> I192 {
    let mut b = x.to_signed_bytes_le();
    b.resize(24, if x.sign() == Sign::Minus { 255 } else { 0 });
    I192(core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("a word"))))
}

fn modulo(x: BigInt, m: &BigInt) -> BigInt {
    ((x % m) + m) % m
}

fn stream(name: &str) -> Stream {
    Xof::turbo_shake256(1).with(name.as_bytes()).finish()
}

/// Random residues, and those at the edges of cells.
fn residues(name: &str) -> Vec<I192> {
    let mut out = vec![I192::ZERO; 400];
    wide::fill(&mut stream(name), &mut out);
    for edge in
        [big(Q), BigInt::from(P), big(Q) * (P - 1), (big(Q) - 1) * P, BigInt::from(1) << 132, big(Q2) - 2]
    {
        out.extend([-1, 0, 1].map(|d| small(&(&edge + d))));
    }
    out.push(I192::ZERO);
    out
}

fn label(using: Use) -> Label {
    Label { setup: [1; 64], prover: 3, run: [2; 64], using }
}

/// Coefficient i of the inner product, by the definition.
fn plain(va: &[I192], x: &[i32], i: usize) -> BigInt {
    let mut sum = BigInt::from(0);
    for u in 0..va.len() / 256 {
        for j in 0..256 {
            let term = big(va[256 * u + j]) * x[256 * u + (i + 256 - j) % 256];
            sum += if j <= i { term } else { -term };
        }
    }
    modulo(sum, &big(Q2))
}

#[test]
fn residues_meet_big_integers() {
    let (a, b, q2) = (residues("a"), residues("b"), big(Q2));
    assert_eq!(q2, big(Q) * P);
    for (x, y) in a.iter().zip(b.iter().rev()) {
        assert_eq!(big(wide::times(*x, *y)), big(*x) * big(*y) % &q2);
        let ((high, rest), (wide, low)) = (Fp::split(*x), Zq::split(*x));
        assert_eq!((BigInt::from(high.value()), big(rest)), (big(*x) / big(Q), big(*x) % big(Q)));
        assert_eq!((big(wide.value()), big(low)), (big(*x) / P, big(*x) % P));
        assert_eq!((big(high.lifted()) + big(rest), big(wide.lifted()) + big(low)), (big(*x), big(*x)));
        for k in [-17_000i64, -1024, -2, -1, 0, 1, 2, 1023, 17_000] {
            let v = &q2 * k + big(*x);
            assert_eq!(big(wide::reduce(small(&v))), big(*x));
        }
    }
    let top: BigInt = (BigInt::from(1) << 190) - 1;
    for v in [top.clone(), -top] {
        assert_eq!(big(wide::reduce(small(&v))), modulo(v, &q2));
    }
    for x in [-(1i64 << 43), -1, 0, 1, 1 << 43] {
        assert_eq!(Fp::small(x).value(), x.rem_euclid(P as i64) as u64);
        assert_eq!(big(Zq::small(x).value()), modulo(BigInt::from(x), &big(Q)));
    }
    assert_eq!((Fp::BITS, Zq::BITS, big(Fp::CELL) * P, big(Zq::CELL) * big(Q)), (59, 148, q2.clone(), q2));
}

#[test]
fn inner_products_meet_the_definition() {
    for (rank, vectors) in [(1, 1), (3, 6), (39, 2)] {
        let mut s = stream("x");
        let mut x = Vec::from_iter(
            (0..256 * rank * vectors).map(|_| i32::from_le_bytes(core::array::from_fn(|_| s.byte())) >> 7),
        );
        x[..2].copy_from_slice(&[1 << 24, -(1 << 24)]);
        let (a, part) = (label(Use::Block(7)), |first, count| Part { first, count });
        let held = Vectors::over(&a, rank, &[part(1_012, 40), part(0, 400)]);
        let got = inner(&held, &[part(250, 10), part(300, 1), held.all(), part(399, 1)], &x);
        let places = (250..260).chain([300]).chain(1_012..1_052).chain([399]);
        for (at, v) in places.enumerate().filter(|(at, _)| rank < 39 || at % 10 == 0) {
            let va = a.vector(v / 256, rank);
            for (c, x) in x.chunks(256 * rank).enumerate() {
                assert_eq!(big(got[52 * c + at]), plain(&va, x, v % 256), "{rank} {at} {c}");
            }
        }
    }
}

#[test]
fn many_vectors_keep_their_coefficients() {
    // Rare values at the ends of the lazy ranges need many transforms.
    let (l, x) = (label(Use::Upload), Vec::from_iter((0..256 * 39).map(|j| (j % 256 == 0) as i32)));
    let held = Vectors::new(&l, 39, 0, 256 * 80);
    let got = inner(&held, &[held.all()], &x);
    for number in 0..80 {
        let va = l.vector(number, 39);
        let sum = |i: usize| (0..39).fold(I192::ZERO, |s, u| s.add(va[256 * u + i]));
        assert!((0..256).all(|i| wide::reduce(sum(i)).0 == got[256 * number + i].0));
    }
}

#[test]
fn the_largest_products_fit() {
    // Signs that follow the wrap make one coefficient the sum of all entries of va, times 2^24.
    let (l, rank) = (label(Use::Setup), 39);
    let (va, vectors) = (l.vector(0, rank), Vectors::new(&l, rank, 0, 256));
    for sign in [1, -1] {
        let x = Vec::from_iter((0..256 * rank).map(|j| if j % 256 == 0 { sign << 24 } else { -sign << 24 }));
        let all: BigInt = va.iter().map(|&v| big(v)).sum();
        assert_eq!(
            big(inner(&vectors, &[Part { first: 0, count: 1 }], &x)[0]),
            modulo((all << 24) * sign, &big(Q2))
        );
        let flat = vec![sign << 24; 256 * rank];
        assert_eq!(big(inner(&vectors, &[Part { first: 255, count: 1 }], &flat)[0]), plain(&va, &flat, 255));
    }
    assert!(inner(&vectors, &[], &[0; 256 * 39]).is_empty());
}

#[test]
fn a_vector_reads_its_streams_and_each_field_of_its_label() {
    let (l, q2) = (label(Use::Block(7)), big(Q2));
    let fields = [&[1; 64][..], &[2; 64], &[3, 2, 7, 0, 0, 0]].concat();
    let (prefix, va) = (prefix_bytes("glaze-samples/vector", &[&fields]), l.vector(5, 6));
    for u in [0u64, 3, 5] {
        let mut s = Xof::turbo_shake256(0x1f)
            .with(&prefix)
            .with(&(5 + (u << 32)).to_le_bytes())
            .with(&[0; 32])
            .finish();
        let mut due = Vec::new();
        while due.len() < 256 {
            let mut block = [0u8; 136];
            s.squeeze(&mut block);
            due.extend(
                block
                    .as_chunks::<22>()
                    .0
                    .iter()
                    .map(|b| BigInt::from_bytes_le(Sign::Plus, b))
                    .filter(|x| *x < q2),
            );
        }
        assert!(va[256 * u as usize..][..256].iter().zip(&due).all(|(a, b)| big(*a) == *b));
    }
    let others = [
        Label { setup: [9; 64], ..l.clone() },
        Label { run: [9; 64], ..l.clone() },
        Label { prover: 4, ..l.clone() },
        label(Use::Block(7 + (1 << 24))),
        label(Use::Block(0)),
        label(Use::Upload),
        label(Use::Setup),
    ];
    let firsts = others.iter().chain([&l]).map(|x| big(x.vector(0, 1)[0])).chain([big(va[0]), big(va[256])]);
    assert_eq!(firsts.collect::<std::collections::HashSet<_>>().len(), 10);
}

#[test]
fn residues_have_one_form_in_bytes() {
    let (values, mut bytes) = (residues("bytes"), Vec::new());
    wide::pack(&values, &mut bytes);
    let back = wide::unpack(&bytes, values.len()).expect("residues");
    assert!(bytes.len() == 22 * values.len() && back.iter().zip(&values).all(|(a, b)| a.0 == b.0));
    assert!(
        wide::unpack(&bytes[1..], values.len()).is_none() && wide::unpack(&bytes, values.len() - 1).is_none()
    );
    for (x, fits) in [(Q2.sub(I192::ONE), true), (Q2, false)] {
        for at in [0, 2] {
            let (mut three, mut bytes) = ([I192::ONE; 3], Vec::new());
            three[at] = x;
            wide::pack(&three, &mut bytes);
            assert_eq!(wide::unpack(&bytes, 3).is_some(), fits);
        }
    }
    let (mut s, mut due, mut b) = (stream("bytes"), Vec::new(), [0u8; 22]);
    while due.len() < 400 {
        s.squeeze(&mut b);
        due.extend(Some(BigInt::from_bytes_le(Sign::Plus, &b)).filter(|x| *x < big(Q2)));
    }
    assert!(values.iter().zip(&due).all(|(a, b)| big(*a) == *b));
    let (p, q) = ([Fp::small(-1), Fp::small(5)], [Zq::small(-1), Zq::small(5)]);
    let (mut a, mut b) = (vec![7], vec![7]);
    Fp::pack(&p, &mut a);
    Zq::pack(&q, &mut b);
    assert_eq!(BigInt::from_bytes_le(Sign::Plus, &a[1..]), (BigInt::from(5) << 44) + P - 1);
    assert_eq!(BigInt::from_bytes_le(Sign::Plus, &b[1..]), (BigInt::from(5) << 132) + big(Q) - 1);
    let (three, mut c) = ([p[0], p[1], p[0]], Vec::new());
    Fp::pack(&three, &mut c);
    assert_eq!(c, moulin_mpc::wire::write_values(&three));
    assert!(<Fp as Modulus>::dot(&p, &p).value() == 26 && Zq::dot(&q, &q) == Zq::small(26));
}

#[test]
fn shares_of_products_have_their_bits() {
    let bits = [2, 3, 4, 5, 13, 17, 25, 32].map(glaze_lasting_samples::params::product_bits);
    assert_eq!(bits, [46, 46, 47, 47, 48, 48, 49, 49]);
}
