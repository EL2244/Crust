//! The messages of RFC 9577, RFC 9578 and the drafts on batches and extensions.
//! Extensions are held encoded; the empty string stands for none.

use sylvanite_core::params::DIGEST_BYTES;
use crate::bytes::{eq, lower, take};
use crate::error::Error;
use crate::kind::{kind, Kind, MAX_BATCH};
use crate::sha256::sha256;
use alloc::vec::Vec;
use sylvanite_ct::{public64, public_slice};

/// The longest Extensions structure, length prefix included. A limit of these token types, not of the draft.
pub const MAX_EXTENSIONS: usize = 256;

/// Appends the low n bytes of x, most significant first; n is at most 8.
pub fn put_be(out: &mut Vec<u8>, x: u64, n: usize) {
    let mut i = n;
    while i > 0 {
        i -= 1;
        out.push((x >> (8 * i)) as u8);
    }
}

/// The number in at most eight bytes.
pub fn value(b: &[u8]) -> u64 {
    let mut x = 0u64;
    let mut i = 0;
    while i < b.len() {
        x = x * 256 + b[i] as u64;
        i += 1;
    }
    x
}

/// A number in n bytes; n is at most 8.
pub fn get_be(b: &[u8], n: usize) -> Option<(u64, &[u8])> {
    match take(b, n) {
        // Public: numbers are types, lengths, counts, versions and times.
        Some((head, rest)) => Some((public64(value(head)), rest)),
        None => None,
    }
}

/// The first n bytes and the rest.
pub fn get_len(b: &[u8], n: u64) -> Option<(&[u8], &[u8])> {
    if n > b.len() as u64 { None } else { take(b, n as usize) }
}

/// Appends x after its length in n bytes.
pub fn put_vec(out: &mut Vec<u8>, x: &[u8], n: usize) {
    put_be(out, x.len() as u64, n);
    out.extend_from_slice(x);
}

/// A string after its length in n bytes.
pub fn get_vec(b: &[u8], n: usize) -> Option<(&[u8], &[u8])> {
    match get_be(b, n) {
        Some((len, rest)) => get_len(rest, len),
        None => None,
    }
}

pub fn get_array<const N: usize>(b: &[u8]) -> Option<([u8; N], &[u8])> {
    match take(b, N) {
        Some((head, rest)) => {
            let mut out = [0; N];
            out.copy_from_slice(head);
            Some((out, rest))
        }
        None => None,
    }
}

/// Appends n < 2^62 as a variable-size integer of RFC 9000 in its shortest form.
pub fn put_len(out: &mut Vec<u8>, n: u64) {
    if n < 0x40 {
        put_be(out, n, 1);
    } else if n < 0x4000 {
        put_be(out, 0x4000 + n, 2);
    } else if n < 0x4000_0000 {
        put_be(out, 0x8000_0000 + n, 4);
    } else {
        put_be(out, 0xc000_0000_0000_0000 + n, 8);
    }
}

/// Appends x after its length in the form of put_len.
pub fn put_var(out: &mut Vec<u8>, x: &[u8]) {
    put_len(out, x.len() as u64);
    out.extend_from_slice(x);
}

/// A length in n bytes, stored with `base` added, that is at least `least`; then so many bytes.
fn var_form(b: &[u8], n: usize, base: u64, least: u64) -> Option<(&[u8], &[u8])> {
    match get_be(b, n) {
        Some((x, rest)) => {
            if x < base + least { None } else { get_len(rest, x - base) }
        }
        None => None,
    }
}

pub fn get_var(b: &[u8]) -> Option<(&[u8], &[u8])> {
    if b.len() == 0 {
        None
    } else if b[0] < 0x40 {
        var_form(b, 1, 0, 0)
    } else if b[0] < 0x80 {
        var_form(b, 2, 0x4000, 0x40)
    } else if b[0] < 0xc0 {
        var_form(b, 4, 0x8000_0000, 0x4000)
    } else {
        var_form(b, 8, 0xc000_0000_0000_0000, 0x4000_0000)
    }
}

/// One extension: its type and the rest.
fn get_extension(b: &[u8]) -> Option<(u64, &[u8])> {
    match get_be(b, 2) {
        Some((k, rest)) => match get_vec(rest, 2) {
            Some((_, rest)) => Some((k, rest)),
            None => None,
        },
        None => None,
    }
}

fn extension_list(b: &[u8]) -> bool {
    let mut rest = b;
    let mut last = 0;
    let mut ok = true;
    while ok && rest.len() > 0 {
        match get_extension(rest) {
            Some((k, r)) => {
                ok = last <= k;
                last = k;
                rest = r;
            }
            None => ok = false,
        }
    }
    ok
}

/// An Extensions structure at the start of b: types in non-decreasing order, at most MAX_EXTENSIONS bytes.
pub fn get_extensions(b: &[u8]) -> Option<(&[u8], &[u8])> {
    match get_vec(b, 2) {
        Some((list, _)) => {
            if list.len() <= MAX_EXTENSIONS - 2 && extension_list(list) { take(b, 2 + list.len()) } else { None }
        }
        None => None,
    }
}

/// Whether b is exactly one Extensions structure.
pub fn is_extensions(b: &[u8]) -> bool {
    match get_extensions(b) {
        Some((_, rest)) => rest.len() == 0,
        None => false,
    }
}

#[derive(Clone, Debug)]
pub struct Challenge {
    pub kind: u16,
    pub issuer: Vec<u8>,
    /// Empty or 32 bytes.
    pub context: Vec<u8>,
    pub origin_info: Vec<u8>,
}

fn between(c: u8, low: u8, high: u8) -> bool {
    low <= c && c <= high
}

/// Letters, digits and "-._:[]".
fn name_byte(c: u8) -> bool {
    between(c, 97, 122) || between(c, 65, 90) || between(c, 48, 58) || between(c, 45, 46) || c == 95 || c == 91 || c == 93
}

/// A host name and an optional port.
fn is_name(s: &[u8]) -> bool {
    let mut ok = s.len() > 0;
    let mut i = 0;
    while ok && i < s.len() {
        ok = name_byte(s[i]);
        i += 1;
    }
    ok
}

/// The parts between commas.
fn names(s: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut part = Vec::new();
    let mut i = 0;
    while i < s.len() {
        if s[i] == 44 {
            out.push(part);
            part = Vec::new();
        } else {
            part.push(s[i]);
        }
        i += 1;
    }
    out.push(part);
    out
}

fn all_names(list: &[Vec<u8>]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < list.len() {
        ok = is_name(&list[i]);
        i += 1;
    }
    ok
}

/// The issuer is a server name, origin_info is empty or a list of server names separated by commas, both are
/// shorter than 2^16 bytes, and the context has 0 or 32 bytes.
pub fn challenge_ok(c: &Challenge) -> bool {
    is_name(&c.issuer)
        && c.issuer.len() <= 0xffff
        && (c.context.len() == 0 || c.context.len() == 32)
        && c.origin_info.len() <= 0xffff
        && (c.origin_info.len() == 0 || all_names(&names(&c.origin_info)))
}

pub fn read_challenge(b: &[u8]) -> Result<Challenge, Error> {
    let Some((k, b)) = get_be(b, 2) else { return Err(Error::Malformed) };
    let Some((issuer, b)) = get_vec(b, 2) else { return Err(Error::Malformed) };
    let Some((context, b)) = get_vec(b, 1) else { return Err(Error::Malformed) };
    let Some((info, b)) = get_vec(b, 2) else { return Err(Error::Malformed) };
    let c = Challenge { kind: k as u16, issuer: issuer.to_vec(), context: context.to_vec(), origin_info: info.to_vec() };
    if b.len() == 0 && challenge_ok(&c) { Ok(c) } else { Err(Error::Malformed) }
}

/// c satisfies `challenge_ok`.
pub fn write_challenge(c: &Challenge) -> Vec<u8> {
    let mut out = Vec::new();
    put_be(&mut out, c.kind as u64, 2);
    put_vec(&mut out, &c.issuer, 2);
    put_vec(&mut out, &c.context, 1);
    put_vec(&mut out, &c.origin_info, 2);
    out
}

pub fn challenge_digest(c: &Challenge) -> [u8; 32] {
    sha256(&write_challenge(c))
}

/// The name without ":443", in lower case.
pub fn bare(name: &[u8]) -> Vec<u8> {
    let n = name.len();
    if n >= 4 && eq(&name[n - 4..], b":443") { lower(&name[..n - 4]) } else { lower(name) }
}

fn any_bare(list: &[Vec<u8>], name: &[u8]) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < list.len() {
        found = eq(&bare(&list[i]), name);
        i += 1;
    }
    found
}

/// Whether the origin with this name may send a challenge with this origin_info.
pub fn allows_origin(origin_info: &[u8], name: &[u8]) -> bool {
    origin_info.len() == 0 || any_bare(&names(origin_info), &bare(name))
}

/// A bearer secret until it is redeemed: nonce and authenticator are secret.
#[derive(Clone)]
pub struct Token {
    pub kind: u16,
    pub nonce: [u8; 32],
    pub digest: [u8; 32],
    pub key_id: [u8; 32],
    pub auth: [u8; DIGEST_BYTES],
}

pub const TOKEN_LEN: usize = 98 + DIGEST_BYTES;

/// The input of the OPRF: the first 98 bytes of the token.
pub fn token_input(t: &Token) -> Vec<u8> {
    let mut out = Vec::new();
    put_be(&mut out, t.kind as u64, 2);
    out.extend_from_slice(&t.nonce);
    out.extend_from_slice(&t.digest);
    out.extend_from_slice(&t.key_id);
    out
}

pub fn write_token(t: &Token) -> Vec<u8> {
    let mut out = token_input(t);
    out.extend_from_slice(&t.auth);
    out
}

/// A token at the start of b.
pub fn get_token(b: &[u8]) -> Option<(Token, &[u8])> {
    let Some((k, b)) = get_be(b, 2) else { return None };
    let Some((nonce, b)) = get_array::<32>(b) else { return None };
    let Some((digest, b)) = get_array::<32>(b) else { return None };
    let Some((key_id, b)) = get_array::<32>(b) else { return None };
    let Some((auth, b)) = get_array::<DIGEST_BYTES>(b) else { return None };
    // Public: the issuer and the origins know the key of a token.
    public_slice(&key_id);
    Some((Token { kind: k as u16, nonce, digest, key_id, auth }, b))
}

pub fn read_token(b: &[u8]) -> Result<Token, Error> {
    match get_token(b) {
        Some((t, rest)) => {
            if rest.len() == 0 { Ok(t) } else { Err(Error::Malformed) }
        }
        None => Err(Error::Malformed),
    }
}

pub struct Request {
    pub kind: Kind,
    pub truncated: u8,
    pub blinded: Vec<u8>,
    pub extensions: Vec<u8>,
}

/// A request at the start of b. Unsupported if the type is unknown.
pub fn get_request(b: &[u8]) -> Result<(Request, &[u8]), Error> {
    let Some((value, b)) = get_be(b, 2) else { return Err(Error::Malformed) };
    let Some(k) = kind(value as u16) else { return Err(Error::Unsupported) };
    let Some((id, b)) = get_be(b, 1) else { return Err(Error::Malformed) };
    let Some((blinded, b)) = get_var(b) else { return Err(Error::Malformed) };
    if blinded.len() < k.min_request || blinded.len() > k.max_request {
        return Err(Error::Malformed);
    }
    let Some((extensions, b)) = (if k.tagged { get_extensions(b) } else { take(b, 0) }) else {
        return Err(Error::Malformed);
    };
    Ok((Request { kind: k, truncated: id as u8, blinded: blinded.to_vec(), extensions: extensions.to_vec() }, b))
}

pub fn read_request(b: &[u8]) -> Result<Request, Error> {
    match get_request(b) {
        Ok((r, rest)) => {
            if rest.len() == 0 { Ok(r) } else { Err(Error::Malformed) }
        }
        Err(e) => Err(e),
    }
}

pub fn write_request(kind: u16, truncated: u8, blinded: &[u8], extensions: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    put_be(&mut out, kind as u64, 2);
    out.push(truncated);
    put_var(&mut out, blinded);
    out.extend_from_slice(extensions);
    out
}

/// Generic batches (draft-ietf-privacypass-batched-tokens-08, section 6). A request already starts with its type,
/// so none is put in front of it.
pub fn join_requests(requests: &[Vec<u8>]) -> Vec<u8> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < requests.len() {
        all.extend_from_slice(&requests[i]);
        i += 1;
    }
    let mut out = Vec::new();
    put_var(&mut out, &all);
    out
}

fn request_list(b: &[u8]) -> Option<Vec<Request>> {
    let mut out = Vec::new();
    let mut rest = b;
    let mut ok = true;
    while ok && rest.len() > 0 {
        match get_request(rest) {
            Ok((r, more)) => {
                ok = out.len() < MAX_BATCH;
                out.push(r);
                rest = more;
            }
            Err(_) => ok = false,
        }
    }
    if ok { Some(out) } else { None }
}

/// At most MAX_BATCH requests.
pub fn split_requests(b: &[u8]) -> Result<Vec<Request>, Error> {
    let Some((list, rest)) = get_var(b) else { return Err(Error::Malformed) };
    if rest.len() > 0 {
        return Err(Error::Malformed);
    }
    match request_list(list) {
        Some(out) => Ok(out),
        None => Err(Error::Malformed),
    }
}

fn put_response(out: &mut Vec<u8>, kind: u16, response: &Option<Vec<u8>>) {
    match response {
        Some(r) => {
            out.push(1);
            put_be(out, kind as u64, 2);
            out.extend_from_slice(r);
        }
        None => out.push(0),
    }
}

/// For each request the byte 0 if it was refused, else the byte 1, its type and its response.
pub fn join_responses(kinds: &[u16], responses: &[Option<Vec<u8>>]) -> Vec<u8> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < responses.len() {
        put_response(&mut all, kinds[i], &responses[i]);
        i += 1;
    }
    let mut out = Vec::new();
    put_var(&mut out, &all);
    out
}

fn get_response<'a>(b: &'a [u8], k: &Kind) -> Option<(Option<Vec<u8>>, &'a [u8])> {
    let Some((present, b)) = get_be(b, 1) else { return None };
    if present == 0 {
        return Some((None, b));
    }
    let Some((value, b)) = get_be(b, 2) else { return None };
    let Some((r, b)) = take(b, k.response) else { return None };
    if present == 1 && value == k.value as u64 { Some((Some(r.to_vec()), b)) } else { None }
}

fn response_list(b: &[u8], kinds: &[Kind]) -> Option<Vec<Option<Vec<u8>>>> {
    let mut out = Vec::new();
    let mut rest = b;
    let mut ok = true;
    let mut i = 0;
    while ok && i < kinds.len() {
        match get_response(rest, &kinds[i]) {
            Some((r, more)) => {
                out.push(r);
                rest = more;
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok && rest.len() == 0 { Some(out) } else { None }
}

/// One entry for each type requested; None where the issuer refused.
pub fn split_responses(b: &[u8], kinds: &[Kind]) -> Result<Vec<Option<Vec<u8>>>, Error> {
    let Some((list, rest)) = get_var(b) else { return Err(Error::Malformed) };
    if rest.len() > 0 {
        return Err(Error::Malformed);
    }
    match response_list(list, kinds) {
        Some(out) => Ok(out),
        None => Err(Error::Malformed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn variable_lengths() {
        for (n, head) in [(0, 1), (63, 1), (64, 2), (16383, 2), (16384, 4), (70000, 4)] {
            let (x, mut out) = (vec![7; n], Vec::new());
            put_var(&mut out, &x);
            assert_eq!(out.len(), head + n);
            out.push(9);
            assert_eq!(get_var(&out), Some((&x[..], &[9][..])));
        }
        for bad in [&[][..], &[0x40, 1, 0], &[0x80, 0, 0, 1, 0], &[0xc0, 0, 0, 0, 0, 0, 0, 1, 0], &[2, 0], &[0xff; 9]] {
            assert_eq!(get_var(bad), None);
        }
    }

    #[test]
    fn extensions() {
        assert!(is_extensions(&[0, 0]) && is_extensions(&[0, 9, 0, 1, 0, 1, 5, 0, 1, 0, 0]));
        for bad in [&[][..], &[0], &[0, 0, 0], &[0, 3, 0, 1, 0], &[0, 8, 0, 2, 0, 0, 0, 1, 0, 0], &[0, 4, 0, 1, 0, 1]] {
            assert!(!is_extensions(bad));
        }
        for (n, ok) in [(250, true), (251, false)] {
            assert_eq!(is_extensions(&[&[0, n + 4, 0, 1, 0, n][..], &vec![0; n as usize]].concat()), ok);
        }
    }

    #[test]
    fn challenges() {
        let c = |issuer: &str, n: usize, info: &str| Challenge {
            kind: 2,
            issuer: issuer.into(),
            context: vec![1; n],
            origin_info: info.into(),
        };
        for good in [c("a.b", 0, ""), c("[::1]:80", 32, "x,y_z:1")] {
            let b = write_challenge(&good);
            assert_eq!(write_challenge(&read_challenge(&b).unwrap()), b);
            assert!(read_challenge(&b[..b.len() - 1]).is_err() && read_challenge(&[&b[..], &[0]].concat()).is_err());
        }
        for bad in [c("", 0, ""), c("a/", 0, ""), c("a", 1, ""), c("a", 0, ","), c("a", 0, "x,"), c("a", 0, "x, y")] {
            assert!(!challenge_ok(&bad) && read_challenge(&write_challenge(&bad)).is_err());
        }
        assert!(allows_origin(b"", b"x") && allows_origin(b"a,B.c:443", b"b.C") && !allows_origin(b"a,b:80", b"b"));
    }

    #[test]
    fn tokens_and_batches() {
        let t = Token { kind: 0x5303, nonce: [1; 32], digest: [2; 32], key_id: [3; 32], auth: [4; DIGEST_BYTES] };
        let b = write_token(&t);
        assert_eq!((b.len(), &b[..98]), (TOKEN_LEN, &token_input(&t)[..]));
        assert_eq!(write_token(&read_token(&b).unwrap()), b);
        assert!(read_token(&b[1..]).is_err());
        let (v, w) = (kind(0x5303).unwrap(), kind(0x5304).unwrap());
        let one = write_request(v.value, 5, &vec![6; v.min_request], &[]);
        let two = write_request(w.value, 7, &vec![8; w.max_request], &[0, 0]);
        assert!(read_request(&one).is_ok() && read_request(&two[..two.len() - 2]).is_err());
        assert_eq!(read_request(&[0x53, 1]).err(), Some(Error::Unsupported));
        let list = split_requests(&join_requests(&[one.clone(), two])).unwrap();
        assert_eq!((list.len(), list[1].truncated, &list[1].extensions[..]), (2, 7, &[0, 0][..]));
        assert!(split_requests(&join_requests(&vec![one.clone(); 16])).is_ok());
        assert!(split_requests(&join_requests(&vec![one; 17])).is_err());
        let answers = [None, Some(vec![9; w.response])];
        let joined = join_responses(&[v.value, w.value], &answers);
        assert_eq!(split_responses(&joined, &[v, w]).unwrap(), answers);
        assert!(split_responses(&joined, &[v, v]).is_err() && split_responses(&joined, &[v]).is_err());
    }

    #[test]
    fn shortest_forms_only() {
        let with = |head: &[u8], n: usize| {
            let mut b = vec![0; head.len() + n];
            b[..head.len()].copy_from_slice(head);
            get_var(&b).map(|(x, rest)| (x.len(), rest.len()))
        };
        assert_eq!((with(&[0x40, 0x3f], 0x3f), with(&[0x80, 0, 0x3f, 0xff], 0x3fff)), (None, None));
        // The zeros of these strings are never touched.
        assert_eq!(with(&[0xbf, 0xff, 0xff, 0xff], (1 << 30) - 1), Some(((1 << 30) - 1, 0)));
        assert_eq!(with(&[0xc0, 0, 0, 0, 0x3f, 0xff, 0xff, 0xff], 1 << 30), None);
        assert_eq!(with(&[0xc0, 0, 0, 0, 0x40, 0, 0, 0], 1 << 30), Some((1 << 30, 0)));
    }

    #[test]
    fn names_and_lengths() {
        for c in 0..=255u8 {
            assert_eq!(name_byte(c), c.is_ascii_alphanumeric() || b"-._:[]".contains(&c));
        }
        let c = |issuer, info| Challenge { kind: 2, issuer: vec![b'a'; issuer], context: vec![], origin_info: vec![b'a'; info] };
        assert!(challenge_ok(&c(0xffff, 0xffff)) && !challenge_ok(&c(0x10000, 0)) && !challenge_ok(&c(1, 0x10000)));
        assert_eq!(write_challenge(&c(0x1234, 0))[2..4], [0x12, 0x34]);
        assert!(!challenge_ok(&Challenge { origin_info: b"/,a".to_vec(), ..c(1, 0) }));
        assert!(bare(b":443").is_empty() && is_extensions(&[0, 4, 0, 0, 0, 0]));
    }

    /// Tells only where usize has 32 bits.
    #[test]
    fn lengths_are_not_cut() {
        assert_eq!(get_len(&[7; 2], (1 << 32) + 1), None);
        assert_eq!(get_var(&[0xc0, 0, 0, 1, 0, 0, 0, 1, 7]), None);
    }
}
