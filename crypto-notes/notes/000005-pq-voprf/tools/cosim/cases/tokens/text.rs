use sylvanite_core::params::DIGEST_BYTES;
use crate::auth::{read_credential, read_offers, write_credential, write_offer, Credential};
use crate::json::{read_directory, write_directory};
use crate::message::Token;
use alloc::vec::Vec;

fn wide(b: &[u8]) -> Vec<u64> {
    let mut r = Vec::new();
    let mut i = 0;
    while i < b.len() {
        r.push(b[i] as u64);
        i += 1;
    }
    r
}

/// One byte replaced, in three runs of four.
fn changed(t: &[u8], x: &[u64; 16]) -> Vec<u8> {
    let pool = b"{}[]:,\"\\ 09eE+-.u=\x00\x80\xc2\xed\xf0";
    let mut r = t.to_vec();
    if x[0] % 4 != 0 {
        let at = (x[1] % r.len() as u64) as usize;
        r[at] = pool[(x[2] % 23) as usize];
    }
    r
}

/// runs: 60
pub fn text_json(x: &[u64; 16]) -> Vec<u64> {
    let t = b"{\"x\":[-0.5e+3,true,null,false,\"\xc3\xa9\xe0\xa0\x80\xf0\x90\x80\x80\\u00e9\\n\\b\\f\\r\\t\"],\"token\\u002Dkeys\":[{\"token-type\":2},{\"token-type\":21251,\"token-key\":\"AwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMDAwMD\",\"not-before\":0,\"not-after\":10}],\"issuer-request-uri\":\"\\/r\\\"\"}";
    match read_directory(&changed(t, x)) {
        Ok(d) => wide(&write_directory(&d)),
        Err(_) => Vec::new(),
    }
}

/// Types that are not integers below 2^16, entries that are not objects, and names that differ in case only, are not ASCII,
/// repeat in different objects or are too many.
/// runs: 8, counted
pub fn text_strict(x: &[u64; 16]) -> Vec<u64> {
    let mut t = b"{\"issuer-request-uri\":\"/\",\"token-keys\":[".to_vec();
    t.extend_from_slice(match x[0] {
        0 => b"{\"token-type\":2.0}]",
        1 => b"{\"token-type\":65538}]",
        2 => b"7]",
        3 => b"{\"token-type\":2,\"Token-type\":2}]",
        4 => b"{\"token-type\":2,\"\xc3\xa9\":2}]",
        5 => b"{\"token-type\":2,\"a\":{\"a\":1}},{\"token-type\":2,\"a\":1}]",
        _ => b"]",
    });
    let mut i = 0;
    while i < 56 + x[0] as u8 {
        t.extend_from_slice(&[44, 34, 97 + i / 8, 97 + i % 8, 34, 58, 48]);
        i += 1;
    }
    t.push(125);
    [read_directory(&t).is_ok() as u64].to_vec()
}

/// runs: 40
pub fn text_offers(x: &[u64; 16]) -> Vec<u64> {
    let t = b"Basic r=\"a,\\\"\", PrivateToken challenge = \"UwQAAWkAAAFv\",, token-key=AAAA, max-age=\"10\", extensions=\"AAA=\" ";
    let all = read_offers(&changed(t, x));
    if all.len() > 0 { wide(&write_offer(&all[0])) } else { Vec::new() }
}

/// runs: 30
pub fn text_credential(x: &[u64; 16]) -> Vec<u64> {
    let token = Token { kind: 0x5304 + (x[3] % 3) as u16, nonce: [x[4] as u8; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
    let t = write_credential(&Credential { token, extensions: [0, 0].to_vec() });
    match read_credential(&changed(&t, x)) {
        Ok(c) => wide(&write_credential(&c)),
        Err(_) => Vec::new(),
    }
}
