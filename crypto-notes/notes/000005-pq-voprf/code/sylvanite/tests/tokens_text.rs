//! The header and JSON readers of code/tokens against RFC 9577's vectors and serde_json, and its SHA-256 against sha2.
use sylvanite_core::params::{DIGEST_BYTES, REF_LEN};
use serde_json::Value;
use sylvanite_tokens::{auth::*, b64, directory::*, json::*, kind::kind, message::*};

#[test]
fn sha256_agrees_with_the_sha2_crate() {
    use sha2::Digest;
    let m: Vec<u8> = (0..=200u8).map(|i| i.wrapping_mul(167) ^ 0x5a).collect();
    for n in 0..=200 {
        assert_eq!(sylvanite_tokens::sha256::sha256(&m[..n])[..], sha2::Sha256::digest(&m[..n])[..], "{n}");
    }
}

#[test]
fn rfc9577_headers() {
    let one = "PrivateToken challenge=\"AAEADmlzc3Vlci5leGFtcGxlIIo-g6M9mABdLzC-9Bn6a_TNXGAF42sShbu0zNQPpLODAA5vcmlnaW4uZXhh\
        bXBsZQ==\", token-key=\"67H-0zgxA2HAjQx1dpaWcSluBemaF9eSbfwopT-r1In6wPgryoYkmmaPOlv6s3TJ\",\
        unknownChallengeAttribute=\"ignore-me\", max-age=\"10\"";
    let two = "privatetoken Challenge = \"AAIADmlzc3Vlci5leGFtcGxlIIo-g6M9mABdLzC-9Bn6a_TNXGAF42sShbu0zNQPpLODAA5vcmlnaW4uZXhh\
        bXBsZQ==\" ,, token-key=MIIB";
    let kinds = |f: &str| read_offers(f.as_bytes()).iter().map(|o| o.challenge.kind).collect::<Vec<_>>();
    assert_eq!(kinds(&format!("{two}, {one}")), [2, 1]);
    assert_eq!(kinds(&format!("Basic realm=\"a, PrivateToken \\\" x\", Bearer abc=, {one}")), [1]);
    assert!(kinds(&format!("{one}, max-age=11")).is_empty());
    let o = read_offers(one.as_bytes()).remove(0);
    assert_eq!((o.max_age, o.token_key.as_ref().map(Vec::len)), (Some(10), Some(48)));
    assert_eq!(write_offer(&read_offers(&write_offer(&o))[0]), write_offer(&o));
    let token = Token { kind: 0x5304, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    let field = write_credential(&Credential { token, extensions: vec![0, 0] });
    assert_eq!(write_credential(&read_credential(&field).unwrap()), field);
    for bad in ["", "Basic x", "PrivateToken", "PrivateToken token=\"AAAA\"", "PrivateToken token=?"] {
        assert!(read_credential(bad.as_bytes()).is_err());
    }
}

/// The number of names, if all are printable ASCII.
fn names(v: &Value) -> Option<usize> {
    match v {
        Value::Object(m) => m.iter().map(|(k, v)| Some(1 + names(v)?).filter(|_| k.bytes().all(|c| (32..127).contains(&c)))).sum(),
        Value::Array(l) => l.iter().map(names).sum(),
        _ => Some(0),
    }
}

/// The colons outside strings. serde_json keeps one of several equal names.
fn colons(text: &[u8]) -> usize {
    let step = |(s, n), &c| match (s, c) {
        (0, b':') => (0, n + 1),
        (0, b'"') | (2, _) => (1, n),
        (1, b'"') => (0, n),
        (1, b'\\') => (2, n),
        _ => (s, n),
    };
    text.iter().fold((0, 0), step).1
}

/// What the reader must return, but for its limits on depth and names and its refusal of names that differ in case only.
fn expected(text: &[u8]) -> Option<Vec<u8>> {
    let v: Value = serde_json::from_slice(text).ok().filter(|v| names(v) == Some(colons(text)))?;
    let uri = v.as_object()?.get("issuer-request-uri")?.as_str()?.as_bytes().to_vec();
    let mut keys = Vec::new();
    for k in v["token-keys"].as_array()? {
        let t = u16::try_from(k.as_object()?.get("token-type")?.as_u64()?).ok()?;
        if kind(t).is_none() {
            continue;
        }
        let key = b64::decode(k["token-key"].as_str()?.as_bytes())?;
        let e = Entry { kind: t, key, not_before: k["not-before"].as_u64()?, not_after: k["not-after"].as_u64()? };
        keys.push(Some(e).filter(entry_ok)?);
    }
    uri.iter().all(|c| (33..127).contains(c)).then(|| write_directory(&Directory { uri, keys }))
}

#[test]
fn json_agrees_with_serde() {
    let key = String::from_utf8(b64::encode(&[3; REF_LEN])).unwrap();
    let good = format!(
        r#" {{"xyz": [1, -0.5e+3, true, null, {{"token-keys": "é\u00e9\n", "abc":{{}}}}, []], "token\u002dkeys": [
        {{"token-type": 2, "token-key": 1}}, {{"zzz": {{"not-after": 0}}, "token-type": 21251, "token-key": "{key}",
        "not-before": 0, "not-after": 18446744073709551615}}], "issuer-request-uri": "\/r\"\\q" }}"#
    );
    let read = |t: &[u8]| read_directory(t).ok().map(|d| write_directory(&d));
    let out = read(good.as_bytes()).unwrap();
    assert_eq!(Some(&out), expected(good.as_bytes()).as_ref());
    assert_eq!(read(&out), Some(out));
    let (mut s, mut accepted) = (1u64, 0);
    let mut next = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (s >> 33) as usize
    };
    let pool = b"{}[]:,\"\\ 0123456789eE+-.uftn\x00\x1f\x7f\x80\xbf\xc2\xe0\xed\xa0\xf0\xf4\x90";
    for _ in 0..300000 {
        let mut t = good.clone().into_bytes();
        for _ in 0..1 + next() % 2 {
            let (at, c) = (next() % t.len(), pool[next() % pool.len()]);
            match next() % 3 {
                0 => t[at] = c,
                1 => t.insert(at, c),
                _ => drop(t.remove(at)),
            }
        }
        // serde_json refuses numbers beyond the range of a double.
        let huge = serde_json::from_slice::<Value>(&t).is_err_and(|e| e.to_string().contains("out of range"));
        assert!(huge || read(&t) == expected(&t), "{}", String::from_utf8_lossy(&t));
        accepted += read(&t).is_some() as usize;
    }
    assert!(accepted > 10000);
    let twice = good.replacen("\"not-before\": 0", "\"not-before\": 0, \"not-before\": 1", 1);
    assert!(read(twice.as_bytes()).is_none());
    let refused = |a: &str, b: &str| good.contains(a) && read(good.replacen(a, b, 1).as_bytes()).is_none();
    for t in ["2.0", "2e0", "\"2\"", "-2", "null", "[2]", "65538", "18446744073709551618"] {
        assert!(refused("\"token-type\": 2,", &format!("\"token-type\": {t},")));
    }
    assert!(refused("\"token-type\": 2,", "") && refused("\"token-type\": 2,", "\"Token-Type\": 2,"));
    assert!(refused("keys\": [", "keys\": [7,") && refused("keys\": [", "keys\": [[],"));
    for (name, again) in [("xyz", "xyz"), ("xyz", "XYZ"), ("xyz", "x\\u0079z"), ("abc", "abc"), ("zzz", "zzz"), ("zzz", "Token-Type")] {
        assert!(refused(&format!("\"{name}\":"), &format!("\"{again}\": 1, \"{name}\":")));
    }
    assert!(refused("\"xyz\"", "\"to\u{212a}en-keys\"") && refused("\"abc\"", "\"\\u00e9\""));
    assert!(refused("\"xyz\"", "\"token-keys\\u0000\"") && refused("\"zzz\"", "\"token-key\\u0000x\""));
    let many = |n| good.replacen("{}", &format!("{{{}\"\":0}}", (1..n).map(|i| format!("\"{i}\":0,")).collect::<String>()), 1);
    assert!(read(many(64).as_bytes()).is_some() && read(many(65).as_bytes()).is_none());
    let deep = |n| good.replacen("[]", &["[".repeat(n), "]".repeat(n)].concat(), 1);
    assert!(read(deep(126).as_bytes()).is_some() && read(deep(127).as_bytes()).is_none());
}
