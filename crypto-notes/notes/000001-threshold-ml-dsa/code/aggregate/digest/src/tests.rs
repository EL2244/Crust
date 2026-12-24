//! The decoder at the ends of the noise's range.
use crate::digest::ENTRIES;
use crate::ring::{self, Poly};
use crate::*;

/// Coins whose draws are +eta where coefficient u of the polynomial meets coefficient 0 of a product with a
/// plus sign (u = 0), and -eta elsewhere. So each term of coefficient 0 of a product has the factor +eta.
fn aligned<const N: usize>(eta: usize) -> [u8; N] {
    let mut coins = [0; N];
    for pair in 0..4 * N {
        let first = (pair / eta).is_multiple_of(256);
        coins[pair / 4] |= 1 << (2 * (pair % 4) + usize::from(!first));
    }
    coins
}

fn drawn(label: &str, i: u64) -> Stream {
    harness::seed::fixed(label, i)
}

fn times(n: u64, f: &Poly) -> Poly {
    f.map(|x| (x as u128 * n as u128 % P as u128) as u64)
}

/// Decodes a digest of n signers whose digits, errors, secret and upper remainders push coefficient 0 of the
/// noise up (or down), and says whether the marked digits come back. Six signers serve to aim the remainders,
/// so the noise falls short of the bound by up to a dozen signers' share.
fn decodes(n: u64, up: bool) -> bool {
    let k = Trapdoor::from_coins(&aligned(1));
    let end: Digits = BOUND.map(|b| [if up { b } else { 0 }; 256]);
    let planted = |i: u64, marked: bool| {
        let mut m = matrix_of(&drawn("digest/ends", i)).unwrap();
        k.encrypt(&mut m, &aligned(6), marked);
        m
    };
    // All but seven signers share one matrix, which the decoding lemma allows.
    let (mut sum, mut matrices, mut one) = (Sum::zero(), KeyMatrix::zero(), Sum::zero());
    let shared = planted(0, false);
    one.add(&shared, &end);
    (0..ENTRIES).for_each(|e| sum.transforms[e] = times(n - 7, &one.transforms[e]));
    (0..36).for_each(|i| matrices.entries[i] = times(n - 7, &shared.entries[i]));
    let marked = planted(1, true);
    sum.add(&marked, &end);
    matrices.add(&marked);
    // Six signers, each with the single digit 1, aim the upper entries at a digest plus the chosen remainder.
    let target = sum.round();
    for g in 0..6 {
        let mut m = planted(2 + g as u64, false);
        for t in 0..16 {
            let now = sum.entry(16 * g + t);
            for u in 0..256 {
                let want = ring::add(target.value(16 * g + t, u), if up { REMAINDER } else { 0 });
                m.entries[2 * t][u] = ring::sub(want, now[u]);
            }
        }
        k.encrypt(&mut m, &aligned(6), false);
        assert!(k.fits(&m, false));
        let mut x = [[0; 256]; 11];
        x[g][0] = 1;
        sum.add(&m, &x);
        matrices.add(&m);
    }
    let mut bytes = target.to_bytes();
    bytes[8 * 96 * 96..].copy_from_slice(&sum.round().to_bytes()[8 * 96 * 96..]);
    let digest = Digest::from_bytes(&bytes).unwrap();
    assert!(sum.opens(&digest));
    k.decode(&matrices, &digest) == end
}

/// The bound on the noise reaches LAMBDA / 2 at 5,991 signers.
#[test]
fn the_decoder_holds_at_the_ends_and_fails_past_the_bound() {
    for up in [true, false] {
        assert!(decodes(MAX_SIGNATURES as u64, up) && decodes(5990, up));
        assert!(!decodes(6010, up));
    }
}

/// The transform against the product by the definition, on drawn values and on the largest ones.
#[test]
fn the_transform_computes_the_negacyclic_product() {
    let m = matrix_of(&drawn("digest/product", 0)).unwrap();
    for (a, b) in [(m.entries[0], m.entries[1]), ([P - 1; 256], [P - 1; 256]), ([P - 1; 256], m.entries[2])] {
        let mut got = [0; 256];
        ring::add_product(&mut got, &ring::transform(&a), &ring::transform(&b));
        ring::intt(&mut got);
        let term = |u: usize, v: usize| a[(256 + u - v) % 256] as i128 * b[v] as i128;
        let sum = |u: usize, wrap: i128| {
            (0..256).map(|v| if v <= u { term(u, v) } else { wrap * term(u, v) }).sum()
        };
        let want = |wrap| core::array::from_fn(|u| i128::rem_euclid(sum(u, wrap), P as i128) as u64);
        assert!(got == want(-1) && got != want(1));
    }
}

/// A remainder of REMAINDER opens and one more does not, and an error of 6 fits and one of 7 does not.
#[test]
fn the_bounds_of_the_relation_and_of_the_trapdoor_are_exact() {
    let digest = Sum::zero().round();
    let opens = |x: u64| {
        let mut sum = Sum::zero();
        sum.transforms[100] = ring::transform(&core::array::from_fn(|u| if u == 255 { x } else { 0 }));
        sum.opens(&digest)
    };
    assert!(opens(0) && opens(1654 + 64 * 65535) && !opens(1655 + 64 * 65535) && !opens(P - 1));
    let k = Trapdoor::from_coins(&aligned(1));
    let fits = |e: u64| {
        let mut m = matrix_of(&drawn("digest/fits", 0)).unwrap();
        k.encrypt(&mut m, &[0; 1536], false);
        m.entries[35][255] = ring::add(m.entries[35][255], e);
        k.fits(&m, false)
    };
    assert!(fits(6) && fits(P - 6) && !fits(7) && !fits(P - 7));
    assert!(ring::add(P - 1, 1) == 0 && ring::sub(0, 1) == P - 1 && ring::mul(P - 1, P - 1) == 1);
}

/// Honest rounding opens at the edges of each piece, and the all-ones word is read mod P.
#[test]
fn rounding_holds_at_the_edges() {
    let omega = 64 * 1048183;
    let edges =
        [0, 63, 64, (64 << 19) - 1, 64 << 19, omega - 1, omega, omega << 19, (omega << 19) - 1, P - 1];
    let mut sum = Sum::zero();
    sum.transforms[106] = ring::transform(&core::array::from_fn(|u| edges[u % edges.len()]));
    assert!(sum.opens(&sum.round()));
    assert_eq!(sum.round().value(106, 9), 69_201_599_288_640);
    let ones = Digest::from_bytes(&[0xff; DIGEST_BYTES]).unwrap();
    assert_eq!(ones.value(0, 0), (64 * (7 * 65536 + 523895) + omega * 1048182) % P);
}
