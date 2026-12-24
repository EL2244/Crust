//! The composite on changed and malformed input, and at the edges of the draw.
use chain_handshake::{
    composite::{self, CT, EK},
    hash,
};
use fastp::{CURVE_WORDS, Cpu, P521, Secret, Seed, Work};
use harness::{seed::fixed, unhex};

/// The order of the group, the prime and the base point of P-521 (SP 800-186, 3.2.1.5).
const N: &str = "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409";
const P: &str = "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
const GX: &str = "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66";
const GY: &str = "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650";
/// A root of b, so that (0, ROOT) lies on the curve.
const ROOT: &str = "012df13601594a883ef2d935e44bb90bf4d6619b74e52af7552f97769011c0719eb439cfab2a88d40fe59a2bed1f43557169a2d0a2ccd280c607b92bbf51ffe0b078";

/// The other point with this x-coordinate: p - y turns the last 521 bits of y.
fn negated(point: &[u8]) -> Vec<u8> {
    let turned = point[67..].iter().zip(unhex(P)).map(|(y, p)| y ^ p);
    point[..67].iter().copied().chain(turned).collect()
}

/// a + b on 66 bytes.
fn sum(a: &[u8], b: &[u8]) -> Vec<u8> {
    let (mut out, mut carry) = (vec![0; 66], 0);
    for i in (0..66).rev() {
        carry += a[i] as u16 + b[i] as u16;
        out[i] = carry as u8;
        carry >>= 8;
    }
    out
}

#[test]
fn a_change_in_either_half_of_the_ciphertext_changes_the_secret() {
    let (secret, pk) = composite::generate(&fixed("key", 0));
    let (ct, ss) = composite::encapsulate(&pk, &fixed("coins", 0)).unwrap();
    assert_eq!(composite::decapsulate(&secret, &ct), Some(ss));
    for place in [0, CT - 134] {
        let mut changed = ct;
        changed[place] ^= 0x80;
        assert_ne!(composite::decapsulate(&secret, &changed).unwrap(), ss, "place {place}");
    }
    // The negated point gives the same shared coordinate, and the combiner reads the point itself.
    let mut changed = ct;
    changed[CT - 133..].copy_from_slice(&negated(&ct[CT - 133..]));
    assert_ne!(composite::decapsulate(&secret, &changed).unwrap(), ss);
}

#[test]
fn the_negated_point_of_a_key_changes_the_secret() {
    let (_, pk) = composite::generate(&fixed("key", 0));
    let mut changed = pk;
    changed[EK - 133..].copy_from_slice(&negated(&pk[EK - 133..]));
    let [first, second] = [pk, changed].map(|pk| composite::encapsulate(&pk, &fixed("coins", 0)).unwrap());
    assert!(first.0 == second.0 && first.1 != second.1);
}

#[test]
fn a_coefficient_past_the_modulus_is_refused() {
    let (_, mut pk) = composite::generate(&fixed("key", 0));
    // The first coefficient is 3328 and passes, then 3329 and fails.
    (pk[0], pk[1]) = (0x00, (pk[1] & 0xf0) | 0x0d);
    assert!(composite::encapsulate(&pk, &fixed("coins", 0)).is_some());
    pk[0] = 0x01;
    assert!(composite::encapsulate(&pk, &fixed("coins", 0)).is_none());
}

#[test]
fn a_malformed_point_is_refused_by_both_calls() {
    let (secret, pk) = composite::generate(&fixed("key", 0));
    let (ct, _) = composite::encapsulate(&pk, &fixed("coins", 0)).unwrap();
    let passes = |tag: u8, x: &[u8], y: &[u8]| {
        let (point, mut pk, mut ct) = ([&[tag], x, y].concat(), pk, ct);
        pk[EK - 133..].copy_from_slice(&point);
        ct[CT - 133..].copy_from_slice(&point);
        let passes = composite::encapsulate(&pk, &fixed("coins", 0)).is_some();
        assert_eq!(passes, composite::decapsulate(&secret, &ct).is_some());
        passes
    };
    let (p, x, y, root, zero) = (unhex(P), unhex(GX), unhex(GY), unhex(ROOT), [0; 66]);
    assert!(passes(4, &x, &y) && passes(4, &zero, &root));
    for tag in (0..=255).filter(|tag| *tag != 4) {
        assert!(!passes(tag, &x, &y) && !passes(tag, &x, &zero) && !passes(tag, &zero, &zero), "tag {tag}");
    }
    // Coordinates at p or above, which meet the equation modulo p, or once their first seven bits are dropped.
    assert!(!passes(4, &p, &root) && !passes(4, &sum(&x, &p), &y) && !passes(4, &x, &sum(&y, &p)));
    for bit in 1..8 {
        let high = |coordinate: &[u8]| [&[coordinate[0] | 1 << bit], &coordinate[1..]].concat();
        assert!(!passes(4, &high(&x), &y) && !passes(4, &x, &high(&y)), "bit {bit}");
    }
    // Off the curve.
    assert!(!passes(4, &zero, &zero) && !passes(4, &x, &zero) && !passes(4, &y, &x) && !passes(4, &p, &p));
    for place in 0..66 {
        let turned = |coordinate: &[u8]| {
            let mut turned = coordinate.to_vec();
            turned[place] ^= 1;
            turned
        };
        assert!(!passes(4, &turned(&x), &y) && !passes(4, &x, &turned(&y)), "place {place}");
    }
}

/// The scalar is (v mod (n - 1)) + 1 on the last 521 bits v of the draw.
#[test]
fn each_draw_gives_a_scalar_from_one_to_n_less_one() {
    let (secret, pk) = composite::generate(&fixed("key", 0));
    let point = |draw: &[u8]| {
        let coins = [&[7; 32], draw, &[9; 32]].concat().try_into().unwrap();
        let (ct, ss) = composite::encapsulate(&pk, &coins).unwrap();
        assert_eq!(composite::decapsulate(&secret, &ct), Some(ss));
        ct[CT - 133..].to_vec()
    };
    let ending = |first: &[u8], last: u8| [&first[..65], &[last]].concat();
    let (n, base) = (unhex(N), [vec![4], unhex(GX), unhex(GY)].concat());
    assert_eq!(point(&[0; 66]), base);
    assert_eq!(point(&ending(&n, 7)), negated(&base), "n - 2");
    assert_eq!(point(&ending(&n, 8)), base, "n - 1");
    assert_eq!(point(&n), point(&ending(&[0; 66], 1)), "n");
    assert_eq!(point(&n), negated(&point(&ending(&n, 6))), "2 and n - 2");
    // 2^521 - 1 less n - 1 turns the bits of n - 1.
    let rest: Vec<u8> = ending(&n, 8).iter().zip(unhex(P)).map(|(n, p)| n ^ p).collect();
    assert_eq!(point(&unhex(P)), point(&rest), "2^521 - 1");
    let draw: [u8; 66] = fixed("draw", 0);
    for bit in 0..8 {
        let changed = [&[draw[0] ^ 1 << bit], &draw[1..]].concat();
        assert_eq!(point(&changed) == point(&draw), bit > 0, "bit {bit}");
    }
}

/// Draws that leave n - 1 or a run of ones at each byte, against a comparison and sums, on fastp's portable code.
#[test]
fn borrows_and_carries_pass_each_byte_of_the_draw() {
    let (mut words, mut work) = (vec![0; CURVE_WORDS], Box::<Work>::default());
    let curve = P521::new(&mut words, &mut work, Cpu::detect().only(0)).unwrap();
    let (_, pk) = composite::generate(&fixed("key", 0));
    let first = kem::encapsulate(kem::Set::MlKem1024, &pk[..EK - 133], &[7; 32]).unwrap().1;
    let (mut border, mut one) = (unhex(N), [0; 66]);
    (border[65], one[65]) = (8, 1);
    let less = sum(&border.iter().map(|byte| !byte).collect::<Vec<_>>(), &one);
    for place in 1..66 {
        let ending = |by, rest| {
            [&border[..place], &[border[place].wrapping_add_signed(by)], &[rest; 66][place + 1..]].concat()
        };
        let ones = [&[0; 66][..place], &[255; 66][place..]].concat();
        for draw in [ending(-1, 255), ending(0, 0), ending(0, 255), ending(1, 0), ones] {
            let reduced = if draw < border { draw.clone() } else { sum(&draw, &less) };
            let (key, mut shared) = (Secret(sum(&reduced, &one).try_into().unwrap()), Secret::zero());
            let peer = pk[EK - 132..].try_into().unwrap();
            curve.ecdh(&mut work, &mut shared, &key, &peer, &Seed::zero()).unwrap();
            let coins = [&[7; 32][..], &draw, &fixed::<32>("seed", place as _)].concat().try_into().unwrap();
            let (ct, ss) = composite::encapsulate(&pk, &coins).unwrap();
            assert_eq!(&ct[CT - 132..], curve.public_key(&mut work, &key).unwrap().as_ref(), "place {place}");
            let input = [&first[..], &shared.0, &ct[CT - 133..], &pk[EK - 133..], b"MLKEM1024-P521"].concat();
            assert_eq!(hash::composite_combine(&input), ss, "place {place}");
        }
    }
}

#[test]
fn a_known_point_leaves_the_secret_to_ml_kem() {
    let (_, mut pk) = composite::generate(&fixed("key", 0));
    pk[EK - 132..].copy_from_slice(&[unhex(GX), unhex(GY)].concat());
    let mut coins: [u8; 130] = fixed("coins", 0);
    let (_, first) = composite::encapsulate(&pk, &coins).unwrap();
    coins[0] ^= 1;
    assert_ne!(composite::encapsulate(&pk, &coins).unwrap().1, first);
}
