//! The encoding is canonical, and the digests cover what X2, K5 and W5 say.
use prime_ledger::b2::{merkle, B2};
use prime_ledger::tx::Tx;
use prime_ledger::wire::*;

fn vectors() -> Vec<Vec<u8>> {
    let unhex = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect();
    include_str!("../../vectors.out").lines().map(|l| unhex(l.split(' ').next().unwrap())).collect()
}

fn digests(tx: &Tx) -> [[u64; 4]; 3] {
    [tx.txid(), tx.sighash(&tx.txid()), tx.auth_digest()]
}

#[test]
fn whatever_parses_has_one_encoding() {
    for bytes in vectors() {
        assert_eq!(tx_bytes(&parse_tx(&bytes).unwrap()), bytes);
        for i in 0..bytes.len() {
            assert!(parse_tx(&bytes[..i]).is_err());
            for value in [0, 1, 2, 3, 252, 253, 254, 255, bytes[i] ^ 1] {
                let mut edited = bytes.clone();
                edited[i] = value;
                if let Ok(tx) = parse_tx(&edited) {
                    assert_eq!(tx_bytes(&tx), edited);
                }
            }
        }
    }
}

#[test]
fn every_byte_is_under_the_txid_or_the_auth_digest() {
    for bytes in vectors() {
        let [txid, _, auth] = digests(&parse_tx(&bytes).unwrap());
        for i in 0..bytes.len() {
            let mut edited = bytes.clone();
            edited[i] ^= 64;
            if let Ok(tx) = parse_tx(&edited) {
                let d = digests(&tx);
                assert!((d[0] != txid) != (d[2] != auth), "byte {i} is under neither digest or under both");
            }
        }
    }
}

#[test]
fn a_merkle_root_fixes_the_number_of_leaves() {
    let [a, b, c] = [1, 2, 3].map(prime_ledger::word::int);
    let node = B2::new("node").word(&a).word(&b).finish();
    assert!(merkle("txids", &[a, b, c]) != merkle("txids", &[node, c]));
    assert!(merkle("txids", &[a, b, c]) != merkle("txids", &[a, b, c, c]));
}

#[test]
fn stripping_keeps_the_txid_and_the_sighash() {
    let v = vectors();
    let (stripped, stamped) = (digests(&parse_tx(&v[2]).unwrap()), digests(&parse_tx(&v[3]).unwrap()));
    assert!(stripped[..2] == stamped[..2] && stripped[2] != stamped[2]);
}
