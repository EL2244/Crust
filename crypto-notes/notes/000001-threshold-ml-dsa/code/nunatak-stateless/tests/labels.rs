//! The labels of the draws that the message fixes (Table 6 of the specification): a piece of a nonce or of an attempt
//! and a lasting key each change with every field of its label, and each oracle with its key if it has one, its
//! purpose, its input and the version of the rules. A nonce that ignored mu would serve two messages, and give the key.
use nunatak_stateless::oracle::{
    RULES, attempt_piece, derive, lasting, mac, nonce_piece, prf_at, view, view_at,
};

const KEY: [u8; 32] = [1; 32];
const KD: [u8; 64] = [2; 64];
const MU: [u8; 64] = [3; 64];

#[test]
fn a_piece_of_a_nonce_reads_the_seed_the_digest_mu_and_its_number() {
    let piece = nonce_piece(&KEY, &KD, &MU, 5);
    assert_eq!(nonce_piece(&KEY, &KD, &MU, 5), piece);
    for other in [
        nonce_piece(&[9; 32], &KD, &MU, 5),
        nonce_piece(&KEY, &[9; 64], &MU, 5),
        nonce_piece(&KEY, &KD, &[9; 64], 5),
        nonce_piece(&KEY, &KD, &MU, 6),
    ] {
        assert_ne!(other.0, piece.0);
        assert_ne!(other.1, piece.1);
    }
}

#[test]
fn a_piece_of_an_attempt_reads_the_seed_the_digest_mu_and_both_numbers() {
    let piece = attempt_piece(&KEY, &KD, &MU, 5, 7);
    assert_eq!(attempt_piece(&KEY, &KD, &MU, 5, 7), piece);
    for other in [
        attempt_piece(&[9; 32], &KD, &MU, 5, 7),
        attempt_piece(&KEY, &[9; 64], &MU, 5, 7),
        attempt_piece(&KEY, &KD, &[9; 64], 5, 7),
        attempt_piece(&KEY, &KD, &MU, 6, 7),
        attempt_piece(&KEY, &KD, &MU, 5, 8),
        attempt_piece(&KEY, &KD, &MU, 7, 5),
    ] {
        assert_ne!(other.0, piece.0);
        assert_ne!(other.1, piece.1);
        assert_ne!(other.2, piece.2);
    }
}

#[test]
fn a_lasting_key_reads_the_seed_the_digest_the_version_and_the_verifier() {
    let key = lasting(&KEY, &KD, RULES, 2);
    assert!(lasting(&KEY, &KD, RULES, 2) == key);
    for other in [
        lasting(&[9; 32], &KD, RULES, 2),
        lasting(&KEY, &[9; 64], RULES, 2),
        lasting(&KEY, &KD, RULES + 1, 2),
        lasting(&KEY, &KD, RULES, 3),
    ] {
        assert!(other.0 != key.0);
        assert!(other.1 != key.1);
    }
}

/// The first 32 bytes of F under a version of the rules.
fn stream(rules: u32, key: &[u8; 32], purpose: &[u8], input: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    prf_at(rules, key, purpose, input).squeeze(&mut out);
    out
}

/// The MAC of section 3 of the specification, written out under a version of the rules.
fn mac_at(rules: u32, key: &[u8; 32], purpose: &[u8], input: &[u8]) -> [u8; 32] {
    let mut x = mldsa::Xof::kmac256(key, b"nunatak-stateless/mac");
    x.absorb(&rules.to_le_bytes());
    x.absorb_string(purpose);
    x.absorb_string(input);
    let mut out = [0; 32];
    x.finish_kmac_xof().squeeze(&mut out);
    out
}

#[test]
fn each_oracle_reads_its_key_purpose_input_and_version() {
    let f = stream(RULES, &KEY, b"ab", b"c");
    assert_eq!(derive(&KEY, b"ab", b"c"), f);
    assert_ne!(stream(RULES + 1, &KEY, b"ab", b"c"), f);
    let g = view(b"ab", b"c");
    assert_eq!(view_at(RULES, b"ab", b"c"), g);
    assert_ne!(view_at(RULES + 1, b"ab", b"c"), g);
    let m = mac(&KEY, b"ab", b"c");
    assert_eq!(mac_at(RULES, &KEY, b"ab", b"c"), m);
    assert_ne!(mac_at(RULES + 1, &KEY, b"ab", b"c"), m);
    // F and the MAC are apart on one key, purpose and input.
    assert_ne!(m, f);
    assert_ne!(derive(&[9; 32], b"ab", b"c"), f);
    assert_ne!(mac(&[9; 32], b"ab", b"c"), m);
    // Another purpose, another input, and the same bytes split at another place.
    let others: [(&[u8], &[u8]); 3] = [(b"ax", b"c"), (b"ab", b"x"), (b"a", b"bc")];
    for (purpose, input) in others {
        assert_ne!(derive(&KEY, purpose, input), f);
        assert_ne!(view(purpose, input), g);
        assert_ne!(mac(&KEY, purpose, input), m);
    }
}
