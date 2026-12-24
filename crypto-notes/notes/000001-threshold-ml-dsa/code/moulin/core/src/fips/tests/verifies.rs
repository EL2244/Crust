//! The verifier on bytes from outside, beside a stock one.
use ml_dsa::{ExpandedSigningKey, MlDsa65, Signature, VerifyingKey};

use super::super::*;

/// The answers of the library and of the stock verifier.
fn answers(key: &PublicKey, message: &[u8], signature: &[u8]) -> [bool; 2] {
    let stock = VerifyingKey::<MlDsa65>::decode(&(*key.bytes()).into());
    let read = Signature::<MlDsa65>::try_from(signature);
    [key.verifies(message, signature), read.is_ok_and(|read| stock.verify_internal(message, &read))]
}

/// A key of the stock signer, with the low part of T left out, and its signature.
fn signed(seed: u8, message: &[u8]) -> (PublicKey, Vec<u8>) {
    let signer = ExpandedSigningKey::<MlDsa65>::from_seed(&[seed; 32].into());
    let key = signer.verifying_key().encode();
    let t = Vector::integers(LEN_K, 10).read(&key[32..]).map(|t1| Fq::from_i64((t1 as i64) << 13)).collect();
    let signature = signer.sign_internal(&[message], &[seed; 32].into()).encode().to_vec();
    (PublicKey::new(Matrix::expand(key[..32].try_into().unwrap()), t), signature)
}

#[test]
fn verify_takes_the_signatures_of_a_stock_signer_on_their_key_and_message_alone() {
    for seed in 0..8 {
        let (key, signature) = signed(seed, b"\xffm");
        assert_eq!(answers(&key, b"\xffm", &signature), [true; 2]);
        // Control: another message and another key.
        assert_eq!(answers(&key, b"\xffn", &signature), [false; 2]);
        assert_eq!(answers(&signed(seed + 8, b"").0, b"\xffm", &signature), [false; 2]);
    }
}

#[test]
fn verify_refuses_a_changed_byte_and_each_other_length() {
    let (key, signature) = signed(1, b"m");
    for at in (0..48).chain((48..3_248).step_by(97)).chain([3_247]).chain(3_248..3_309) {
        let mut other = signature.clone();
        other[at] ^= 1;
        assert_eq!(answers(&key, b"m", &other), [false; 2], "byte {at}");
    }
    for length in [0, 47, 48, 3_248, 3_308, 3_310, 6_618] {
        let other = Vec::from_iter(signature.iter().copied().cycle().take(length));
        assert_eq!(answers(&key, b"m", &other), [false; 2], "length {length}");
    }
    // Control: the bytes as they were.
    assert_eq!(answers(&key, b"m", &signature), [true; 2]);
}

/// Under T = 0 anyone can sign with any z and any hints. The bytes end with this form of the hints.
fn formed(z: &[i64], hints: &[usize], places: &[u8], ends: [u8; K]) -> [bool; 2] {
    let key = PublicKey::new(Matrix::expand(&[0; 32]), vec![Fq::ZERO; LEN_K]);
    let az = key.matrix().times(&Vec::from_iter(z.iter().map(|&z| Fq::from_i64(z))));
    let c = ctilde(&key.mu(b"m"), &Vec::from_iter((0..LEN_K).map(|k| use_hint(hints.contains(&k), az[k]))));
    let mut signature = c.to_vec();
    Vector::integers(LEN_L, 20).write(&mut signature, z.iter().map(|z| (GAMMA1 - z) as u64));
    signature.extend(places.iter().copied().chain([0; OMEGA]).take(OMEGA).chain(ends));
    answers(&key, b"m", &signature)
}

#[test]
fn verify_takes_one_form_of_the_hints_alone() {
    let (z, hints) = (vec![3; LEN_L], [5, 9, N + 9]);
    let others: [(&[u8], [u8; K]); 6] = [
        (&[9, 5, 9], [2, 3, 3, 3, 3, 3]),
        (&[5, 9, 9, 9], [3, 4, 4, 4, 4, 4]),
        (&[5, 9, 9, 1], [2, 3, 3, 3, 3, 3]),
        (&[5, 9, 9], [2, 3, 3, 3, 3, 0]),
        (&[5, 9, 9], [2, 3, 56, 3, 3, 3]),
        (&[5, 9, 9], [2, 3, 3, 3, 3, 255]),
    ];
    for (places, ends) in others {
        assert_eq!(formed(&z, &hints, places, ends), [false; 2], "{places:?} {ends:?}");
    }
    // Control: the form that sigEncode gives.
    assert_eq!(formed(&z, &hints, &[5, 9, 9], [2, 3, 3, 3, 3, 3]), [true; 2]);
}

#[test]
fn verify_reads_hints_at_both_ends_of_each_row_and_55_of_them() {
    let (z, ends) = (vec![-2; LEN_L], Vec::from_iter((0..K).flat_map(|i| [N * i, N * i + N - 1])));
    assert_eq!(formed(&z, &ends, &[0, 255].repeat(K), [2, 4, 6, 8, 10, 12]), [true; 2]);
    let (last, places) = (Vec::from_iter(LEN_K - OMEGA..LEN_K), Vec::from_iter(201..=255));
    assert_eq!(formed(&z, &last, &places, [0, 0, 0, 0, 0, 55]), [true; 2]);
    // Control: the same places in the row before.
    assert_eq!(formed(&z, &last, &places, [0, 0, 0, 0, 55, 55]), [false; 2]);
}

#[test]
fn verify_bounds_each_value_of_z_on_both_sides() {
    for (at, sign) in [0, LEN_L - 1].into_iter().flat_map(|at| [(at, 1), (at, -1)]) {
        let with = |size: i64| Vec::from_iter((0..LEN_L).map(|k| if k == at { sign * size } else { 0 }));
        // The first one is the control.
        let ends =
            [GAMMA1 - BETA - 1, GAMMA1 - BETA, GAMMA1 - 1].map(|size| formed(&with(size), &[], &[], [0; K]));
        assert_eq!(ends, [[true; 2], [false; 2], [false; 2]], "{at} {sign}");
    }
}

#[test]
fn verify_refuses_a_count_that_falls() {
    let z = vec![3; LEN_L];
    // A count that falls lets one place serve two rows: the places [5] with counts 1, 0, 1 would give the hints 5 of
    // rows 0 and 2.
    let twice = [5, 2 * N + 5];
    assert_eq!(formed(&z, &twice, &[5], [1, 0, 1, 1, 1, 1]), [false; 2]);
    // Control: the same hints in the form that sigEncode gives.
    assert_eq!(formed(&z, &twice, &[5, 5], [1, 1, 2, 2, 2, 2]), [true; 2]);
}

#[test]
fn verify_refuses_a_count_past_55() {
    let z = vec![3; LEN_L];
    // A count of 56 would read the first count, 28, as the 56th place: rows 0 and 5 would hold 28 hints each.
    let places = Vec::from_iter((0..28).chain(1..28));
    let hints = Vec::from_iter((0..28).chain((1..29).map(|place| 5 * N + place)));
    assert_eq!(formed(&z, &hints, &places, [28, 28, 28, 28, 28, 56]), [false; 2]);
    // Control: the same places with the last hint left out, 55 in all.
    assert_eq!(formed(&z, &hints[..55], &places, [28, 28, 28, 28, 28, 55]), [true; 2]);
}

#[test]
fn verify_reads_the_order_of_each_pair_of_places_in_a_row() {
    let (z, hints) = (vec![3; LEN_L], [3, 5, 7, 9, N + 9]);
    // Places that fall at the first pair of a row, fall in its middle, or repeat at its first pair, while the row's
    // last pair rises.
    let others: [(&[u8], [u8; K]); 3] = [
        (&[5, 3, 7, 9, 9], [4, 5, 5, 5, 5, 5]),
        (&[3, 7, 5, 9, 9], [4, 5, 5, 5, 5, 5]),
        (&[3, 3, 5, 7, 9, 9], [5, 6, 6, 6, 6, 6]),
    ];
    for (places, ends) in others {
        assert_eq!(formed(&z, &hints, places, ends), [false; 2], "{places:?}");
    }
    // Control: the form that sigEncode gives.
    assert_eq!(formed(&z, &hints, &[3, 5, 7, 9, 9], [4, 5, 5, 5, 5, 5]), [true; 2]);
}

#[test]
fn a_signature_is_withheld_unless_z_and_the_hints_keep_their_bounds() {
    let key = PublicKey::new(Matrix::expand(&[0; 32]), vec![Fq::ZERO; LEN_K]);
    let mu = key.mu(b"m");
    let signs = |first: i64, hints: usize| {
        let z = Vec::from_iter((0..LEN_L as i64).map(|i| if i == 0 { first } else { 401 * i }));
        let az = key.matrix().times(&Vec::from_iter(z.iter().map(|&z| Fq::from_i64(z))));
        let w1 = Vec::from_iter((0..LEN_K).map(|k| use_hint(k < hints, az[k])));
        key.signature(&mu, &ctilde(&mu, &w1), &z, &w1).is_some()
    };
    let top = GAMMA1 - BETA;
    assert_eq!(
        [top - 1, top, GAMMA1 + 1, 1 - top, -top, -GAMMA1].map(|z| signs(z, 0)),
        [true, false, false, true, false, false]
    );
    assert_eq!([55, 56, 311].map(|hints| signs(0, hints)), [true, false, false]);
}
