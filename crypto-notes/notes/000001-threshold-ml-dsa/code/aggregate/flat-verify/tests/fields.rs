//! Tests of the fields E, F and F', and of their forms on eight words or lanes.
include!("kit/name.rs");
mod parts;

use flat_verify::e;
use flat_verify::e::E;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fp::P;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::fq::Q;
use parts::*;
use std::array::from_fn;

#[test]
fn sums_that_meet_the_prime_are_zero() {
    assert_eq!((fq::addq(Q - 1, 1), fq::addq(Q - 2, 1)), (0, Q - 1));
    assert_eq!((fq::subq(7, 7), fq::subq(7, 8)), (0, Q - 1));
    assert_eq!((fp::addp(P - 1, 1), fp::addp(P - 2, 1)), (0, P - 1));
    assert_eq!((fp::subp(7, 7), fp::subp(7, 8)), (0, P - 1));
    for x in [P - 1, P, P + 1, 2 * P - 1, 2 * P, (1 << 41) - 1, 1 << 41] {
        assert_eq!(fp::reduce(x.into()), x % P)
    }
    for low in [1, 1 << 40, 1 << 62, 1 << 83, 1 << 100] {
        let x = (1 << 104) - low;
        assert_eq!(u128::from(fp::reduce(x)), x % u128::from(P))
    }
    assert_eq!(fp::mulp(P - 1, P - 1), 1);
    assert_eq!((fq::powq(5, 0), fq::powq(Q - 1, 3)), (1, Q - 1));
}
#[test]
fn readers_keep_their_masks() {
    let q = u64::from(Q);
    let both = |x: u64| [x | x << 32; fq::WORDS];
    for (half, want) in
        [(q - 1, Q - 1), (q, 0), ((1 << 23) - 1, (1 << 23) - 1 - Q), (1 << 23 | 5, 5), (0xff80_0000 | 5, 5)]
    {
        assert_eq!(F::from_words(&both(half)), F([want; fq::DEGREE]))
    }
    for (low, high) in [(q, 0), (0, 1), ((1 << 23) - 1, (1 << 23) - 1)] {
        let noise = 0xff80_0000_ff80_0000;
        let want = ((low + (high << 23)) % q) as u32;
        assert_eq!(F::from_draw(&[low | high << 32 | noise; fq::DEGREE]), F([want; fq::DEGREE]))
    }
    let words = from_fn(|t| [P, u64::MAX, 1 << 41, 1 << 63, P - 1][t]);
    assert_eq!(Fp::from_words(&words), Fp(words.map(|w| w % P)));
    for k in 0..fq::DEGREE {
        assert_eq!(F::power_of_x(k), F::ONE.times_power_of_x(k));
        assert_eq!(F::power_of_x(k).0, from_fn(|t| (t == k).into()))
    }
}
#[test]
fn powers_in_e_at_their_ends() {
    let mut r = Random(1);
    let x = r.e();
    let mut power = x;
    for k in 0..=520 {
        assert_eq!(x.frob(k), power, "{k}");
        power = power.sq()
    }
    assert_ne!(x.frob(E::BITS - 1), x);
    assert_eq!((E::ZERO.pow(0), x.pow(0), x.pow(1)), (E::ONE, E::ONE, x));
    assert_eq!(x.pow(u64::MAX) * x, x.frob(64));
    assert_eq!((E::ZERO.inv(), x.inv() * x), (E::ZERO, E::ONE));
    let v: Vec<E> = (0..9).map(|_| r.e()).collect();
    let want: Vec<E> = v.iter().map(|x| x.inv()).collect();
    assert_eq!(e::inverses(&v), Some(want));
    for at in 0..9 {
        let mut zero = v.clone();
        zero[at] = E::ZERO;
        assert_eq!(e::inverses(&zero), None)
    }
    for l in 0..E::WORDS {
        let x = E(from_fn(|t| (t == l).into()));
        assert_eq!(e::inverses(&[x]), Some(vec![x.inv()]))
    }
    let basis = e::CANTOR;
    assert!((1..64).all(|i| e::mul_k(basis[i], basis[i]) ^ basis[i] == basis[i - 1]));
    assert!(basis[0] == 1 && basis[1..].iter().all(|x| x & 1 == 0));
    let ones = E([u64::MAX; E::WORDS]);
    let (mut fast, mut plain) = (e::Acc::default(), e::PlainAcc::default());
    fast.add_prod(ones, ones);
    plain.add_prod(ones, ones);
    assert_eq!((fast.reduce(), ones.sq()), (plain.reduce(), plain.reduce()));
    assert_eq!(e::cantor_point(1 << 63 | 1), e::CANTOR[63] ^ 1);
}
#[test]
fn tables_and_sums_follow_their_definitions() {
    let mut r = Random(9);
    let v: Vec<E> = (0..60).map(|_| r.e()).collect();
    let (mut fast, mut plain) = (e::Acc::default(), e::PlainAcc::default());
    for x in v.chunks(3) {
        fast.add_prod(x[0], x[1]);
        plain.add_prod(x[0], x[1]);
        fast.add_prod_k(x[1], x[2].0[0]);
        plain.add_prod_k(x[1], x[2].0[0]);
        fast.add_square(x[2]);
        plain.add_square(x[2]);
        assert_eq!(fast.reduce(), plain.reduce())
    }
    let (point, table) = (&v[..5], e::eq_table(&v[..5]));
    assert!((0..32).all(|i| e::eq_at(point, i) == table[i]));
    for n in [0, 5, 8, 21, 32] {
        assert_eq!(e::mle(&v[20..20 + n], point), e::dot(&v[20..20 + n], &table))
    }
    assert_ne!(e::mle(&v[20..41], &v[1..6]), e::dot(&v[20..41], &table));
    let x = F(from_fn(|t| Q - 1 - t as u32));
    assert_eq!(x.to_words()[1], u64::from(Q - 3) | u64::from(Q - 4) << 32);
    assert_eq!(F::from_words(&x.to_words()), x);
    assert_eq!((fq::eq_table(&[x; 3]).len(), fp::eq_table(&[Fp::ONE; 3]).len()), (8, 8));
}
#[test]
fn points_and_tables_must_fit() {
    let x = [E::ONE; 40];
    assert!(panics(|| e::eq_eval(&x[..3], &x[..4])) && panics(|| e::eq_eval(&x[..4], &x[..3])));
    for n in [0, 3, 4, 5] {
        assert!(!panics(|| e::mle(&x[..1 << n], &x[..n])));
        assert!(panics(|| e::mle(&x[..(1 << n) + 1], &x[..n])))
    }
}
#[test]
fn products_follow_the_field_polynomials() {
    let y = E::times_y(1);
    let want = if E::WORDS == 3 { y + E::ONE } else { y.pow(3) + E::times_y(3) + E::ONE };
    assert_eq!(y.pow(E::WORDS as u64), want);
    assert_eq!(e::mul_k(1 << 63, 2), 0x1b);
    let top = F::power_of_x(fq::DEGREE - 1);
    assert_eq!(top * F::power_of_x(1), F::base(if fq::DEGREE == 6 { 7 } else { 2 }));
    let top = (1..fp::DEGREE).fold(Fp::ONE, |x, _| x.times_x());
    assert_eq!(top * Fp::ONE.times_x(), Fp::base(if fp::DEGREE == 4 { 3 } else { 2 }));
    let degrees = if cfg!(feature = "gf128") { (6, 4) } else { (9, 5) };
    assert_eq!(
        (fq::DEGREE, fp::DEGREE, E::WORDS),
        (degrees.0, degrees.1, if cfg!(feature = "gf192") { 3 } else { 4 })
    )
}
#[cfg(feature = "vector")]
mod on_lanes {
    use super::*;
    use flat_verify::fields8::F8;
    use flat_verify::fields8::Fp8;
    use flat_verify::fields8::SumFp8;
    use flat_verify::fields8::times_f;
    use flat_verify::fields8::times_fp;
    use flat_verify::lanes;
    use flat_verify::lanes::Lanes;
    use flat_verify::weights;
    use flat_verify::words;
    use flat_verify::words::Words;

    #[test]
    fn tables_follow_their_definitions() {
        let mut r = Random(9);
        fn tables<W: Words>(r: &mut Random) {
            let y: Vec<Fp> = (0..9).map(|_| Fp::from_words(&from_fn(|_| r.word()))).collect();
            let got = Fp8::<W>::eq_table(&y, 64);
            let got: Vec<Fp> = got.iter().flat_map(Fp8::elements).collect();
            assert_eq!(got, fp::eq_table(&y));
            let half = Fp8::<W>::new(|_| Fp::base(P.div_ceil(2)));
            assert_eq!(half.scaled(&times_fp(Fp::base(2))).elements(), [Fp::ONE; 8])
        }
        tables::<words::Plain>(&mut r);
        tables::<words::Best>(&mut r)
    }
    /// Runs each operation on eight words under one backend and returns all results, for comparison.
    fn words_of<W: Words>(seed: u64) -> Vec<[u64; 8]> {
        let mut r = Random(seed);
        let mut out = vec![];
        for round in 0..40 {
            let mut draw = || match round {
                0 => [u64::MAX; 8],
                1 => [1 << 52; 8],
                _ => r.eight(),
            };
            let (a, b, c) = (W::load(&draw()), W::load(&draw()), W::splat(draw()[0]));
            let small = |x: W| x.shr(38);
            let mut long = W::long(a.shr(12));
            for _ in 0..4093 {
                W::long_mac(&mut long, b.shr(20), (1 << 41) - 1)
            }
            let [low, high] = W::long_parts(long).map(W::words);
            let sum = from_fn::<_, 8, _>(|k| u128::from(low[k]) + (u128::from(high[k]) << 52));
            let bytes: [u8; 64] = from_fn(|i| draw()[i % 8] as u8);
            let [x, y] = W::threes(W::reader(), &bytes);
            let all = [
                a.add(b),
                a.sub(b),
                a.and(b),
                a.or(b),
                a.min(b),
                a.shl(round),
                a.shr(63 - round),
                c.mac(small(a), small(b)),
                c.mac_low(a, b),
                c.mac_high(a, b),
                W::bytes(bytes.first_chunk().unwrap()),
                x,
                y,
                W::fives(W::reader(), &bytes, bytes[63]),
            ];
            out.extend(all.map(W::words));
            out.extend([sum.map(|s| s as u64), sum.map(|s| (s >> 64) as u64)])
        }
        out
    }
    #[test]
    fn words_agree_on_all_bits() {
        let plain = words_of::<words::Plain>(2);
        assert_eq!(plain, words_of::<words::Best>(2));
        assert_ne!(plain, words_of::<words::Best>(3));
        let (max, low) = (u64::MAX, words::LOW);
        let small = max >> 38;
        let first = [
            max - 1,
            0,
            max,
            max,
            max,
            max,
            1,
            small * small - 1,
            0,
            low - 2,
            255,
            (1 << 24) - 1,
            (1 << 24) - 1,
            (1 << 41) - 1,
        ];
        assert_eq!(plain[..14], first.map(|x| [x; 8]));
    }
    /// Runs each operation on eight lanes of E under one backend and returns the limbs of all results.
    fn lanes_of<L: Lanes>(seed: u64) -> Vec<lanes::Limbs> {
        let mut r = Random(seed);
        let table: Box<lanes::Table> = Box::new(from_fn(|_| r.e()));
        let mut out = vec![];
        for round in 0..40 {
            let mut draw =
                || -> [E; 8] { from_fn(|_| if round == 0 { E([u64::MAX; E::WORDS]) } else { r.e() }) };
            let (a, b) = (draw(), draw());
            let (x, y, k) = (L::load(&a), L::load(&b), a.map(|v| v.0[1]));
            let mut stored = a;
            x.add(y).store(&mut stored);
            assert_eq!(stored, from_fn(|i| a[i] + b[i]));
            let mut sum = L::empty();
            L::add_prod(&mut sum, x, y);
            L::add_prod(&mut sum, y, y);
            let mut sum_k = L::empty_k();
            L::add_prod_k(&mut sum_k, x, &k);
            L::add_prod_k(&mut sum_k, y, &k);
            let mut gathered = a;
            L::fetch(&table, &k);
            L::gather(&table, &k).store(&mut gathered);
            assert_eq!(gathered, k.map(|i| table[(i >> 5) as usize % table.len()]));
            let all = [
                x,
                L::splat(a[3]),
                L::pick(from_fn(|i| &b[7 - i])),
                x.sq(),
                x.frob(3),
                x.mul(y),
                L::reduce(sum),
                L::reduce_k(sum_k),
                L::splat(x.total()),
            ];
            out.extend(all.map(L::limbs));
            out.push([L::sq_k(&k); E::WORDS])
        }
        out
    }
    #[test]
    fn lanes_agree() {
        let plain = lanes_of::<lanes::Plain>(4);
        assert_eq!(plain, lanes_of::<lanes::Best>(4));
        assert_ne!(plain, lanes_of::<lanes::Best>(5));
    }
    /// Checks reductions, products, sums and tables of F and F' on eight words at the edges of their ranges.
    fn reductions<W: Words>() {
        let q = u64::from(Q);
        let edges = [0, q - 1, q, q + 1, 2 * q - 1, 2 * q, 2 * q + 1, 3 * q - 1];
        let x = F8([W::load(&edges); fq::DEGREE]);
        assert_eq!(x.reduced().elements(), edges.map(|v| F([(v % q) as u32; fq::DEGREE])));
        let large = [u64::MAX, 1 << 63, 1 << 54, (1 << 46) - 1, 1 << 46, q << 40, 1, 0];
        let sum = large.iter().map(|v| u128::from(*v)).sum::<u128>() % u128::from(q);
        assert_eq!(F8([W::load(&large); fq::DEGREE]).total(), F([sum as u32; fq::DEGREE]));
        let loose = F8([W::load(&large); fq::DEGREE]).loose().0[0].words();
        assert!((0..8).all(|k| loose[k] < 3 * q && loose[k] % q == large[k] % q));
        let top = 1 << 41;
        let edges = [0, P - 1, P, P + 1, top - 1, top, 2 * P, (1 << 44) - 1];
        let y = Fp8([W::load(&edges); fp::DEGREE]);
        assert_eq!(y.reduced().elements(), edges.map(|v| Fp([v % P; fp::DEGREE])));
        let mut r = Random(6);
        for round in 0..3000 {
            let f = |r: &mut Random| match round {
                0 => F([Q - 1; fq::DEGREE]),
                _ => F::from_draw(&from_fn(|_| r.word())),
            };
            let (w, v): (F, [F; 8]) = (f(&mut r), from_fn(|_| f(&mut r)));
            let lanes = F8::<W>::new(|k| v[k]);
            assert_eq!(lanes.scaled(&times_f(w)).elements(), v.map(|a| a * w));
            let raised = F8(lanes.0.map(|a| a.add(W::splat(2 * q))));
            assert_eq!(raised.mul(&raised).reduced().elements(), v.map(|a| a * a));
        }
        let half = F8::<W>::new(|_| F::base(Q.div_ceil(2)));
        assert_eq!(half.scaled(&times_f(F::base(2))).elements(), [F::ONE; 8]);
        let (w, a) = (Fp([P - 1; fp::DEGREE]), top - 1);
        let mut sum = SumFp8::<W>::zero();
        for _ in 0..2048 {
            sum.add_term(1, W::splat(a), &times_fp(w))
        }
        let want = w.times_x().scale(a % P).scale(2048);
        assert_eq!(sum.loose().reduced().elements(), [want; 8]);
        let (x, y) = ([F([3; fq::DEGREE]); 7], [Fp([3; fp::DEGREE]); 7]);
        for n in 1..=16 {
            assert_eq!(F8::<W>::eq_table(&x, n).len(), n);
            assert_eq!(Fp8::<W>::eq_table(&y, n).len(), n)
        }
    }
    #[test]
    fn lanes_reduce_at_their_bounds() {
        reductions::<words::Plain>();
        reductions::<words::Best>()
    }
    #[test]
    fn pairs_end_below_p() {
        let value = |v: usize| match v {
            0 => [(1 << 41) - 1; 2],
            512 => [P - 1; 2],
            _ => [0; 2],
        };
        let want = ((1 << 41) - 2) % P;
        assert_eq!(weights::pairs_at::<words::Plain>(value, Fp::ONE), pair([want; 2]));
        assert_eq!(weights::pairs_at::<words::Best>(value, Fp::ONE), pair([want; 2]));
    }
    #[test]
    fn bit_sums_agree() {
        fn sums<L: Lanes>() -> Vec<lanes::Limbs> {
            let mut r = Random(8);
            let mut draw = || -> Vec<L> { (0..11).map(|_| L::load(&from_fn(|_| r.e()))).collect() };
            let (values, weights) = (draw(), draw());
            L::bit_sums(&values, &weights).map(L::limbs).to_vec()
        }
        assert_eq!(sums::<lanes::Plain>(), sums::<lanes::Best>())
    }
}
