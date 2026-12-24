//! Extraction end to end on stock signatures, with controls.
mod common;
use aggregate_digest::*;
use common::*;
use harness::stock::{assert_refused, assert_verifies};

/// Whether the digits give a signature that the stock verifiers accept for this signer.
fn accepted(s: &Signed, x: &Digits) -> bool {
    match unpack(&s.pk, &s.formatted(), x) {
        Some(sig) if harness::stock::verifies(&s.pk, b"", &s.message, &sig) => true,
        Some(sig) => {
            assert_refused(&s.pk, b"", &s.message, &sig);
            false
        }
        None => false,
    }
}

#[test]
fn signatures_survive_packing() {
    for j in 0..50 {
        let s = Signed::new(j);
        let x = s.digits();
        assert!(in_range(&x));
        assert_eq!(unpack(&s.pk, &s.formatted(), &x).unwrap()[..], s.sig[..]);
        assert!(!accepted(&Signed::new(j + 1), &x), "another key and message");
    }
}

/// The entries are the kept draws of the stream in order, and their type fixes their count.
#[test]
fn entries_are_the_kept_draws() {
    let x = Signed::new(0).stream();
    let draw = |b: &[u8; 6]| b.iter().rev().fold(0, |d, b| d << 8 | u64::from(*b)) % (1 << 46);
    let kept: Vec<u64> = x.as_chunks().0.iter().map(draw).filter(|d| *d < P).take(36 * 256).collect();
    let entries: [[u64; 256]; 36] = *matrix_of(&x).unwrap().entries();
    assert_eq!(entries.as_flattened(), kept)
}

#[test]
fn malformed_input_is_refused() {
    let s = Signed::new(0);
    assert!(pack(&s.sig).is_some() && pack(&s.sig[1..]).is_none() && pack(&[]).is_none());
    let with = |at: usize, bytes: &[u8]| {
        let mut sig = s.sig.clone();
        sig[at..at + bytes.len()].copy_from_slice(bytes);
        pack(&sig)
    };
    // The first coefficient of z is 2^19 less the low 20 bits. The verifier accepts sizes up to 524,091.
    let top = s.sig[50] & 0xf0;
    assert!(with(48, &[197, 0, top]).is_some() && with(48, &[196, 0, top]).is_none());
    assert!(with(48, &[0x3b, 0xff, top | 15]).is_some() && with(48, &[0x3c, 0xff, top | 15]).is_none());
    assert!(with(3308, &[56]).is_none(), "a malformed count of hints");

    let x = s.digits();
    assert!(unpack(&s.pk, &s.formatted(), &x).is_some() && unpack(&s.pk[1..], &s.formatted(), &x).is_none());
    for i in 0..11 {
        let mut y = x;
        y[i][7] = BOUND[i];
        assert!(in_range(&y));
        y[i][7] += 1;
        assert!(!in_range(&y) && unpack(&s.pk, &s.formatted(), &y).is_none());
    }
    let hints = |n: usize| {
        let mut y = x;
        (0..256).for_each(|u| y[10][u] = y[10][u] & 0xc0 | u16::from(u < n));
        unpack(&s.pk, &s.formatted(), &y)
    };
    assert!(hints(55).is_some() && hints(56).is_none());
    assert!(Digest::from_bytes(&[0; DIGEST_BYTES]).is_some() && Digest::from_bytes(&[0; 8]).is_none());
    assert!(Digest::from_bytes(&[0; DIGEST_BYTES + 1]).is_none());
}

/// The relation reads values within a remainder, so the empty sum opens two strings in each coefficient.
#[test]
fn an_opening_fixes_values_and_not_bytes() {
    let with = |y: u32| {
        let mut bytes = vec![0; DIGEST_BYTES];
        (0..6).for_each(|b| bytes[8 * 16 * b] = (y >> (4 * b) & 15) as u8);
        is_opening(&[], &[], &Digest::from_bytes(&bytes).unwrap())
    };
    assert_eq!([0, 1, 0xfb_f1bc, 0xfb_f1bd, 0xfb_f1be].map(with), [true, false, false, true, false]);
}

#[test]
fn the_trapdoor_decodes_the_marked_signature_and_no_other() {
    let all: Vec<_> = (0..12).map(Signed::new).collect();
    let k = trapdoor(0);
    for marked in [0, 11] {
        let (digest, matrices) = planted_digest(&k, &all, marked);
        let x = k.decode(&matrices, &digest);
        let sig = unpack(&all[marked].pk, &all[marked].formatted(), &x).unwrap();
        assert_eq!(sig[..], all[marked].sig[..]);
        assert_verifies(&all[marked].pk, b"", &all[marked].message, &sig);
        assert!(!accepted(&all[5], &x), "an unmarked key");
        assert!(!accepted(&all[marked], &trapdoor(1).decode(&matrices, &digest)), "another trapdoor");
    }
    let (digest, matrices) = planted_digest(&k, &all, all.len());
    let x = k.decode(&matrices, &digest);
    assert!(all.iter().all(|s| !accepted(s, &x)), "no key is marked");
}

/// A high bit of one word changes the digits of its own column alone, and the signature is lost.
#[test]
fn a_changed_word_spoils_its_column() {
    let all: Vec<_> = (0..3).map(Signed::new).collect();
    let k = trapdoor(2);
    let (digest, matrices) = planted_digest(&k, &all, 1);
    let x = k.decode(&matrices, &digest);
    assert!(accepted(&all[1], &x));
    for g in 0..6 {
        let both: Vec<usize> = [g, g + 6].into_iter().filter(|i| *i < 11).collect();
        for (entry, moved) in [(16 * g + 3 * g, &both[..]), (96 + g, &both[..1])] {
            let mut bytes = digest.to_bytes();
            bytes[8 * (96 * entry + 64 + g) + 2] ^= 0x10;
            let y = k.decode(&matrices, &Digest::from_bytes(&bytes).unwrap());
            assert_eq!((0..11).filter(|&i| y[i] != x[i]).collect::<Vec<_>>(), moved, "entry {entry}");
            assert!(!accepted(&all[1], &y));
        }
    }
}

#[test]
fn planting_keeps_the_draws_and_leaves_a_short_stream_alone() {
    let (a, b) = (Signed::new(0).stream(), Signed::new(1).stream());
    let mut x = a;
    plant(&mut x, &matrix_of(&b).unwrap());
    assert!(x != a);
    // The top two bits of each draw stay, and writing the old matrix back restores the stream.
    assert!((0..STREAM_BYTES / 6).all(|i| x[6 * i + 5] >> 6 == a[6 * i + 5] >> 6));
    plant(&mut x, &matrix_of(&a).unwrap());
    assert!(x == a);
    // Draws of all ones lie above P. A stream that keeps 9,216 draws gives a matrix, and 9,215 give none.
    let keeps = |n: usize| {
        let mut x = [0xff; STREAM_BYTES];
        x[STREAM_BYTES - 6 * n..].fill(0);
        x
    };
    assert!(matrix_of(&keeps(9216)).is_some() && matrix_of(&keeps(9215)).is_none());
    // A draw of P - 1 is kept, and a draw of P is not.
    let with_first = |d: u64| {
        let mut x = keeps(9215);
        x[..6].copy_from_slice(&d.to_le_bytes()[..6]);
        matrix_of(&x).is_some()
    };
    assert!(with_first(P - 1) && !with_first(P));
    let mut short = keeps(9215);
    plant(&mut short, &matrix_of(&a).unwrap());
    assert!(short == keeps(9215));
}

#[test]
fn a_digest_opens_to_its_sum_and_not_to_another() {
    let s = Signed::new(0);
    let m = matrix_of(&s.stream()).unwrap();
    let mut sum = Sum::zero();
    sum.add(&m, &s.digits());
    let digest = sum.round();
    assert!(sum.opens(&digest) && sum.opens(&Digest::from_bytes(&digest.to_bytes()).unwrap()));
    let mut x = s.digits();
    x[10][255] ^= 1;
    let mut other = Sum::zero();
    other.add(&m, &x);
    assert!(!other.opens(&digest));
}

/// The checked calls refuse each breach of the relation and of the trapdoor's test.
#[test]
fn the_relation_and_the_extractor_check_their_inputs() {
    let all: Vec<_> = (0..3).map(Signed::new).collect();
    let k = trapdoor(3);
    let matrices: Vec<_> = all.iter().enumerate().map(|(j, s)| s.planted(&k, j, j == 1)).collect();
    let digest_of = |digits: &[Digits]| {
        let mut sum = Sum::zero();
        (0..3).for_each(|j| sum.add(&matrices[j], &digits[j]));
        sum.round()
    };
    let mut digits: Vec<_> = all.iter().map(Signed::digits).collect();
    let digest = digest_of(&digits);
    assert!(is_opening(&matrices, &digits, &digest) && !is_opening(&matrices, &digits[..2], &digest));
    assert!(!is_opening(&matrices[..2], &digits[..2], &digest));
    assert!(k.extract(&matrices, 1, &digest) == Some(digits[1]));
    assert!([0, 2, 3].iter().all(|&j| k.extract(&matrices, j, &digest).is_none()));
    // A digit of 1,655 wraps to 0 in the decoder, so the relation must refuse it.
    digits[1][0][9] = 1654;
    assert!(is_opening(&matrices, &digits, &digest_of(&digits)));
    digits[1][0][9] = 1655;
    assert!(!is_opening(&matrices, &digits, &digest_of(&digits)));
    assert_eq!(k.extract(&matrices, 1, &digest_of(&digits)).unwrap()[0][9], 0);
    // At most 4,096 matrices. Zero matrices fit each trapdoor.
    let with = |n: usize| {
        let mut many = vec![KeyMatrix::zero(); n];
        many[0] = matrices[1].clone();
        k.extract(&many, 0, &digest).is_some()
    };
    assert!(with(MAX_SIGNATURES) && !with(MAX_SIGNATURES + 1));
}
