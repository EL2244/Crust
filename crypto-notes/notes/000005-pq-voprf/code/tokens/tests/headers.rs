//! The syntax of header fields (RFC 9110 section 11).
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_tokens::auth::*;
use sylvanite_tokens::b64::encode;
use sylvanite_tokens::message::{Challenge, Token, write_challenge, write_token};

fn challenge(kind: u16) -> String {
    String::from_utf8(encode(&write_challenge(&Challenge { kind, issuer: b"i".to_vec(), context: vec![], origin_info: vec![] }))).unwrap()
}

/// The max-age of each challenge read; C denotes a challenge.
fn ages(field: &str) -> Vec<u64> {
    read_offers(field.replace('C', &format!("\"{}\"", challenge(1))).as_bytes()).iter().map(|o| o.max_age.unwrap_or(0)).collect()
}

#[test]
fn blanks_and_items() {
    for (field, want) in [
        ("privatetoken challenge=C, max-age=1", &[1][..]),
        ("privatetoken\tchallenge=C,\tmax-age\t=\t1\t", &[1]),
        ("privatetoken challenge=C, max-age =1", &[1]),
        ("privatetoken challenge=C, max-age=1\x08", &[]),
        ("privatetoken challenge=C, max-age=1\n", &[]),
        ("privatetoken\x08challenge=C", &[]),
        ("privatetoken\nchallenge=C", &[]),
        ("privatetoken challenge=C, max-age=\"1", &[]),
        ("privatetoken challenge=C, max-age=\"12", &[]),
        ("privatetoken challenge=C, max-age =", &[]),
        // Other parameters are skipped; other schemes end an item.
        ("privatetoken challenge=C, max-age<=1, max-age>=1, max-age=2", &[2]),
        ("privatetoken challenge=C, a<b, max-age=1", &[0]),
        ("privatetoken challenge=C, a>b, max-age=1", &[0]),
        ("privatetoken challenge=C, a <, max-age=1", &[0]),
        ("privatetoken challenge=C, a >, max-age=1", &[0]),
        ("privatetoken challenge=C, max-age=1, privatetoken challenge=C, max-age=2, privatetoken challenge=C", &[1, 2, 0]),
        ("privatetoken challenge=C, basic a=b, max-age=1", &[0]),
        ("\", privatetoken challenge=C", &[]),
        ("privatetoken challenge=C, extensions=*", &[0]),
    ] {
        assert_eq!(ages(field), want, "{field}");
    }
}

#[test]
fn longest_fields() {
    let pad = |s: String, n: usize| [s.as_bytes(), &vec![b' '; n - s.len()]].concat();
    let token = Token { kind: 0x5303, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    let shown = format!("PrivateToken token={}, other=1", String::from_utf8(encode(&write_token(&token))).unwrap());
    for (n, ok) in [(1 << 20, true), ((1 << 20) + 1, false), (1 << 21, false)] {
        assert_eq!(read_offers(&pad(format!("PrivateToken challenge={}", challenge(1)), n)).len(), ok as usize);
        assert_eq!(read_credential(&pad(shown.clone(), n)).is_ok(), ok);
    }
}

#[test]
fn extensions_are_written_unless_empty() {
    let token = Token { kind: 0x5304, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    let field = |x: &[u8]| String::from_utf8(write_credential(&Credential { token: token.clone(), extensions: x.to_vec() })).unwrap();
    assert!(!field(&[]).contains("extensions") && field(&[7]).ends_with(", extensions=\"Bw==\""));
}
