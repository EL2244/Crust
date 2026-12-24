//! NIST's byte-oriented vectors for SHA-256.
use sylvanite_tokens::sha256::sha256;

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

#[test]
fn sha256_cavp() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors/fips180/sha256.txt")).unwrap();
    assert_eq!(text.lines().count(), 69);
    for (digest, m) in text.lines().map(|l| l.split_once(' ').unwrap()) {
        assert_eq!(sha256(&hex(m))[..], hex(digest));
    }
}

#[test]
fn a_million_letters() {
    assert_eq!(sha256(&[b'a'; 1_000_000])[..], hex("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"));
}
