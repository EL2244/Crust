#![no_main]
//! Hash functions and parsers versus other libraries.
use base64ct::{Base64Url, Encoding};
use sha2::Digest;
use sha3::digest::{ExtendableOutput, Update};
use sylvanite::tokens::logic::{b64, json, sha256::sha256};
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::{sponge, xof};
use sylvanite_ct::cpu::{Level, limit};

fn shake(m: &[u8], n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    sha3::Shake256::default().chain(m).finalize_xof_into(&mut out);
    out
}

fn bytes(w: impl IntoIterator<Item = u64>) -> Vec<u8> {
    w.into_iter().flat_map(u64::to_le_bytes).collect()
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((&which, b)) = data.split_first() else { return };
    match which % 4 {
        0 => {
            let mut out = vec![0; 2 * which as usize];
            xof::shake256(b, &mut out);
            assert_eq!(out, shake(b, out.len()));
            assert_eq!(sha256(b)[..], sha2::Sha256::digest(b)[..]);
        }
        1 => {
            let words: Vec<u64> = b.as_chunks().0.iter().map(|&c| u64::from_le_bytes(c)).collect();
            let Some((tags, m)) = words.as_chunks::<4>().0.split_first() else { return };
            for level in [Level::Base, Level::V3, Level::V4] {
                limit(level);
                for (l, d) in sponge::hash4(*tags, m).into_iter().enumerate() {
                    assert_eq!(bytes(d), shake(&bytes([tags[l]].into_iter().chain(m.iter().map(|x| x[l]))), DIGEST_BYTES));
                }
            }
            let (x, y) = words[1..].split_at(which as usize % words.len());
            assert_eq!(bytes(sponge::hash_block(words[0], x, y)), shake(&bytes(words), 136));
        }
        2 => {
            assert_eq!(b64::encode(b), Base64Url::encode_string(b).as_bytes());
            assert_eq!(b64::decode(b), str::from_utf8(b).ok().and_then(|s| Base64Url::decode_vec(s).ok()));
        }
        _ => {
            // Accepted input is JSON; reading it returns what it says.
            let Ok(d) = json::read_directory(b) else { return };
            serde_json::from_slice::<serde::de::IgnoredAny>(b).unwrap();
            // Value refuses deep nesting, huge numbers and lone surrogates.
            let Ok(v) = serde_json::from_slice::<serde_json::Value>(b) else { return };
            assert_eq!(v["issuer-request-uri"].as_str().unwrap().as_bytes(), d.uri);
            let listed = v["token-keys"].as_array().unwrap();
            for e in &d.keys {
                let key = String::from_utf8(b64::encode(&e.key)).unwrap();
                assert!(listed.iter().any(|x| x["token-type"] == e.kind && x["token-key"] == key && x["not-after"] == e.not_after));
            }
        }
    }
});
