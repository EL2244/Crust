//! ML-KEM-768, SHA3-256 and SHA3-512 on the vectors of NIST and Wycheproof.

#[path = "vectors.rs"]
mod vectors;

use super::*;
use vectors::{for_each, unhex};

/// SHA3-512 of `d || 3`, the one hash of the standard that the code leaves to its caller.
fn expand(d: &[u8]) -> [[u8; 32]; 2] {
    let mut state = [0; 25];
    let bytes = bits::bytes_mut(&mut state);
    bytes[..32].copy_from_slice(d);
    (bytes[32], bytes[33], bytes[71]) = (RANK as u8, 0x06, 0x80);
    keccak_f(&mut state);
    from_fn(|i| bits::bytes(&state).as_chunks().0[i])
}

fn from_seed(seed: &[u8]) -> (Matrix, KeyPair) {
    let [rho, sigma] = expand(&seed[..32]);
    let matrix = Matrix::expand(rho);
    let key = matrix.key_pair(&sigma, seed[32..].try_into().unwrap());
    (matrix, key)
}

fn from_ek(ek: &[u8]) -> Option<(Matrix, Vector)> {
    let (vector, rho) = ek.split_first_chunk().unwrap();
    Some((Matrix::expand(rho.try_into().unwrap()), Vector::parse(vector)?))
}

/// The code has no encoding of decapsulation keys.
fn from_dk(dk: &[u8]) -> (Matrix, KeyPair) {
    let (secret, rest) = dk.split_first_chunk().unwrap();
    let (matrix, public) = from_ek(&rest[..VECTOR_BYTES + 32]).unwrap();
    let secret = Vector::parse(secret).unwrap().0;
    (matrix, KeyPair { public, secret, rejection_seed: *dk.last_chunk().unwrap() })
}

fn to_ek(matrix: &Matrix, key: &KeyPair) -> Vec<u8> {
    [&key.public.to_bytes()[..], &matrix.rho].concat()
}

fn check(fields: &[&str]) {
    let field = |i: usize| unhex(fields[i]);
    let decapsulate = |(matrix, key): &(Matrix, _), i| matrix.decapsulate(key, &field(i).try_into().unwrap());
    match (fields[0], fields[2]) {
        ("kem-keygen", _) => {
            let (matrix, key) = from_seed(&field(2));
            let ek = to_ek(&matrix, &key);
            let [hash] = sha3(&[&ek]);
            let dk = [&Vector(key.secret).to_bytes()[..], &ek, &hash, &key.rejection_seed].concat();
            assert_eq!([ek, dk], [field(3), field(4)]);
        }
        ("kem-encaps" | "kem-check-ek", "0") => assert!(from_ek(&field(3)).is_none()),
        ("kem-check-ek", _) => assert!(from_ek(&field(3)).is_some()),
        ("kem-encaps", _) => {
            let (matrix, key) = from_ek(&field(3)).unwrap();
            let (shared, ciphertext) = matrix.encapsulate(&key, &field(4).try_into().unwrap());
            assert_eq!([&ciphertext[..], &shared], [field(5), field(6)]);
        }
        ("kem-decaps", "1") => assert_eq!(decapsulate(&from_dk(&field(3)), 4)[..], field(5)),
        ("kem-decaps-seed", "1") => {
            let pair = from_seed(&field(3));
            assert_eq!(to_ek(&pair.0, &pair.1), field(4));
            assert_eq!(decapsulate(&pair, 5)[..], field(6));
        }
        _ => panic!("{fields:?}"),
    }
}

#[test]
fn published_mlkem() {
    ["acvp_kem", "wycheproof_kem", "edge_kem"].into_iter().for_each(|file| for_each(file, check));
}

#[test]
fn published_sha3() {
    for_each("cavp_sha3", |fields| {
        let [message, digest] = [2, 3].map(|i| unhex(fields[i]));
        match fields[1] {
            "256" => assert_eq!(sha3::<1>(&[&message]).as_flattened(), digest),
            _ => assert_eq!(sha3::<2>(&[&message]).as_flattened(), digest),
        }
    });
}

/// The vectors reach few of the values at which a compressed coefficient changes.
#[test]
fn compression_rounds_every_value_to_the_nearest_integer() {
    let pack = |width: usize, value: u128| {
        let eight = (0..8).fold(0, |packed, _| packed << width | value);
        eight.to_le_bytes()[..width].repeat(32)
    };
    for (x, width) in (0..3329).flat_map(|x| [1, V_BITS, U_BITS].map(|width| (x, width))) {
        let mut compressed = vec![0; 32 * width];
        Poly::parse(&pack(12, x)).unwrap().compress(width, &mut compressed);
        let exact = ((x << width) as f64 / 3329.0).round() as u128 % (1 << width);
        assert_eq!(compressed, pack(width, exact), "{x}");
    }
}
