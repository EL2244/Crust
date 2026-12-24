//! Tests of the half form's clear parts: the hashes per signer, the refusals, the cut of the proof and the public side.
#![cfg(not(any(feature = "gf128", feature = "gf192")))]
include!("kit/name.rs");
mod parts;

use flat_verify::Check;
use flat_verify::Form;
use flat_verify::Held;
use flat_verify::Messages;
use flat_verify::Refused;
use flat_verify::Serial;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::fq::Q;
use flat_verify::mldsa::ball::sample_in_ball;
use flat_verify::object::Object;
use flat_verify::pins;
use flat_verify::pins::pin;
use flat_verify::primes::ct_bytes;
use flat_verify::primes::decode_w1;
use flat_verify::sides;
use flat_verify::statement::Hashed;
use flat_verify::statement::Statement;
use flat_verify::statement::signers_for;
use parts::*;

/// Returns SHAKE256 of the concatenated parts, cut to `N` bytes.
fn array<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    shake256(&parts.concat(), N).try_into().unwrap()
}
#[test]
fn each_signer_has_its_own_hashes() {
    let keys = keys(130);
    let held = Held::hold(&keys, &Serial).unwrap();
    let texts: Vec<Vec<u8>> = (0..130).map(|i| vec![i as u8; 2 * i]).collect();
    let texts: Vec<&[u8]> = texts.iter().map(|t| &t[..]).collect();
    for s in [1, 63, 64, 65, 127, 128, 129] {
        let indices: Vec<usize> = (130 - s..130).collect();
        let pin = &pin(Form::Half, s).unwrap();
        let w1: Vec<[u8; 768]> = (0..s).map(|j| [j as u8; 768]).collect();
        let ct = vec![0; ct_bytes(pin)];
        let hashed = Hashed::new(&Serial, pin, &held, &indices, Messages::ByIndex(&texts), &w1, &ct).unwrap();
        let st = Statement::new(pin, &held, &[], &indices, &w1, &ct, &hashed);
        let mu: Vec<[u8; 64]> =
            indices.iter().map(|i| array(&[&shake256(&keys[*i], 64), texts[*i]])).collect();
        let challenges: Vec<[u8; 48]> = mu.iter().zip(&w1).map(|(m, w)| array(&[m, w])).collect();
        assert!(st.mu == mu && st.challenges == challenges, "{s} signers");
    }
}
#[test]
fn parts_that_do_not_fit_are_refused() {
    let held = Held::hold(&keys(56), &Serial).unwrap();
    let (one, small) = (Messages::One(b"m"), &pin(Form::Half, 2).unwrap());
    let (w1, ct) = (vec![[0; 768]; 56], vec![0; ct_bytes(small) + 8]);
    let all: Vec<usize> = (0..56).collect();
    let refused = |indices: &[usize], clear: usize, more: usize| {
        Hashed::new(&Serial, small, &held, indices, one, &w1[..clear], &ct[..ct_bytes(small) + more - 8])
            .err()
    };
    assert_eq!((refused(&[0, 55], 2, 8), refused(&all[..54], 54, 8)), (None, None));
    assert_eq!(refused(&[], 0, 8), Some(Refused::Unsupported));
    assert_eq!(refused(&all[..55], 55, 8), Some(Refused::Unsupported));
    for (clear, more) in [(1, 8), (3, 8), (2, 0), (2, 16)] {
        assert_eq!(refused(&[0, 55], clear, more), Some(Refused::Proof(Check::ObjectShort)));
    }
    for index in [56, 57, usize::MAX] {
        for indices in [&[index][..], &[0, index], &[index, 0]] {
            assert_eq!(signers_for(small, &held, indices, one).err(), Some(Refused::Unsupported));
        }
    }
}
#[test]
fn parse_marks_a_proof_past_the_longest() {
    let long = vec![0u8; 1 << 21];
    for (form, s, opening) in [
        (Form::Whole, 1, 15_076),
        (Form::Whole, 246, 19_857),
        (Form::Whole, 1014, 23_535),
        (Form::Whole, 1024, 23_535),
        (Form::Half, 54, 9_063),
        (Form::Half, 55, 12_194),
        (Form::Half, 247, 16_022),
        (Form::Half, 1024, 16_022),
    ] {
        let pin = &pins::pin(form, s).unwrap();
        assert_eq!(pin.most_opening_words(), opening, "{form:?}, {s}");
        let mut object = long.clone();
        (0..s).for_each(|i| object[i / 8] |= 1 << (i % 8));
        let rows = 14 << (2 + pin.n / 2);
        let most = rows + 8192 + opening;
        let front = 128 + if form == Form::Half { 768 * s } else { 0 } + ct_bytes(pin);
        let kept =
            |words| Object::parse(form, &object[..front + 8 * words], 1024).map(|o| (o.long, o.proof.len()));
        assert_eq!([kept(most), kept(most + 1)], [Ok((false, most)), Ok((true, 0))])
    }
}
/// Checks the public side at the most signers, with every w1 coefficient and weight at its extreme.
fn largest(side: impl Fn(&[[u8; 48]], &[[u8; 768]], &[F], &[F; 8]) -> Option<[F; 2]>) {
    let (mut r, n) = (Random(8), sides::MAX_SIGNERS);
    let w = F([Q - 1; fq::DEGREE]);
    let mut xu = [F::base(Q.div_ceil(2)); 8];
    xu[0] = F::power_of_x(1).scale(Q - 128);
    let challenges: Vec<[u8; 48]> = (0..n).map(|_| r.bytes()).collect();
    let clear = side(&challenges, &vec![[255; 768]; n], &vec![w; n], &xu);
    let eq = fq::eq_table(&xu);
    let at_point = |c: &[u8; 48]| -> F {
        let c = sample_in_ball(c).unwrap();
        c.iter().zip(&eq).map(|(a, e)| e.scale(*a)).sum()
    };
    let rows: F = (0..6).map(F::power_of_x).sum();
    let want = [w * challenges.iter().map(at_point).sum(), w * rows.scale(15 * n as u32)];
    assert_eq!(clear, Some(want))
}
#[test]
fn the_public_side_holds_the_largest_sums() {
    largest(|c, w1, w, xu| sides::plain::public_side(c, w1, w, xu, &Serial));
    #[cfg(feature = "vector")]
    {
        use flat_verify::words::{Best, Plain};
        largest(|c, w1, w, xu| sides::public_side_on::<Plain>(c, w1, w, xu, &Serial));
        largest(|c, w1, w, xu| sides::public_side_on::<Best>(c, w1, w, xu, &Serial))
    }
}
#[test]
#[cfg(feature = "vector")]
fn the_plain_public_side_equals_the_quick_one() {
    let mut r = Random(13);
    for n in [0, 1, 9, 70] {
        let (c, w1): (Vec<[u8; 48]>, Vec<[u8; 768]>) = (0..n).map(|_| (r.bytes(), r.bytes())).unzip();
        let (w, xu) = (r.fs(n), r.fs(8));
        let plain = sides::plain::public_side(&c, &w1, &w, &xu, &Threads);
        assert_eq!(plain, sides::quick::public_side(&c, &w1, &w, &xu, &Serial))
    }
}
#[test]
fn challenges_and_high_bits_equal_those_of_the_shared_crate() {
    let mut r = Random(12);
    let seeds: Vec<[u8; 48]> = (0..200).map(|_| r.bytes()).collect();
    let want: Vec<_> = seeds.iter().map(|seed| standard::sample::sample_in_ball(seed, 49)).collect();
    assert!(seeds.iter().zip(&want).all(|(seed, c)| sample_in_ball(seed) == Some(*c)));
    #[cfg(feature = "vector")]
    assert!(flat_verify::mldsa::ball::balls(&seeds).unwrap().iter().map(|b| b.poly()).eq(want));
    let (bytes, mut again): ([u8; 768], _) = (r.bytes(), [0; 768]);
    standard::encode::w1_encode(standard::Set::MlDsa65, &decode_w1(&bytes), &mut again);
    assert_eq!(bytes, again)
}
