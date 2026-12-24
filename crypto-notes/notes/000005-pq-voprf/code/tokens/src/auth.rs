//! The PrivateToken scheme in WWW-Authenticate and Authorization header fields (RFC 9577 section 2).

use crate::b64::{decode, encode};
use crate::bytes::{decimal, eq, lower, parse_decimal};
use crate::error::Error;
use crate::kind::kind;
use crate::message::{is_extensions, read_challenge, read_token, write_challenge, write_token, Challenge, Token};
use alloc::vec::Vec;

/// Longer header values are refused.
pub const MAX_FIELD: usize = 1048576;

fn blank(c: u8) -> bool {
    c == 32 || c == 9
}

/// Without spaces and tabs at the start.
fn trim_start(s: &[u8]) -> &[u8] {
    let mut i = 0;
    while i < s.len() && blank(s[i]) {
        i += 1;
    }
    &s[i..]
}

fn trim_end(s: &[u8]) -> &[u8] {
    let mut n = s.len();
    while n > 0 && blank(s[n - 1]) {
        n -= 1;
    }
    &s[..n]
}

/// The length of the longest start of s without the bytes a and b.
fn span(s: &[u8], a: u8, b: u8) -> usize {
    let mut i = 0;
    while i < s.len() && s[i] != a && s[i] != b {
        i += 1;
    }
    i
}

/// The parts between commas outside quoted strings.
fn elements(s: &[u8]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut part = Vec::new();
    let mut quoted = false;
    let mut escaped = false;
    let mut i = 0;
    while i < s.len() {
        let c = s[i];
        if c == 44 && !quoted {
            out.push(part);
            part = Vec::new();
        } else {
            part.push(c);
        }
        quoted = quoted != (c == 34 && !escaped);
        escaped = c == 92 && quoted && !escaped;
        i += 1;
    }
    out.push(part);
    out
}

/// A parameter of one item.
enum Slot {
    Absent,
    One(Vec<u8>),
    Many,
}

struct Params {
    challenge: Slot,
    token_key: Slot,
    max_age: Slot,
    extensions: Slot,
    token: Slot,
}

fn no_params() -> Params {
    Params { challenge: Slot::Absent, token_key: Slot::Absent, max_age: Slot::Absent, extensions: Slot::Absent, token: Slot::Absent }
}

fn fill(s: Slot, value: &[u8]) -> Slot {
    match s {
        Slot::Absent => Slot::One(value.to_vec()),
        _ => Slot::Many,
    }
}

/// Without the quotes around it. Values are not unescaped: the ones used have no escapes.
fn unquote(v: &[u8]) -> &[u8] {
    if v.len() >= 2 && v[0] == 34 && v[v.len() - 1] == 34 { &v[1..v.len() - 1] } else { v }
}

fn set(p: Params, name: &[u8], value: &[u8]) -> Params {
    if eq(name, b"challenge") {
        Params { challenge: fill(p.challenge, value), ..p }
    } else if eq(name, b"token-key") {
        Params { token_key: fill(p.token_key, value), ..p }
    } else if eq(name, b"max-age") {
        Params { max_age: fill(p.max_age, value), ..p }
    } else if eq(name, b"extensions") {
        Params { extensions: fill(p.extensions, value), ..p }
    } else if eq(name, b"token") {
        Params { token: fill(p.token, value), ..p }
    } else {
        p
    }
}

/// Enters name=value, if e has that form.
fn param(p: Params, e: &[u8]) -> Params {
    let n = span(e, 61, 61);
    if n < e.len() { set(p, &lower(trim_end(&e[..n])), unquote(trim_start(&e[n + 1..]))) } else { p }
}

/// The items that are complete, and the PrivateToken item under way.
struct Items {
    done: Vec<Params>,
    current: Option<Params>,
}

fn close(mut done: Vec<Params>, current: Option<Params>) -> Vec<Params> {
    match current {
        Some(p) => {
            done.push(p);
            done
        }
        None => done,
    }
}

fn element(x: Items, raw: &[u8]) -> Items {
    let e = trim_end(trim_start(raw));
    let n = span(e, 32, 9);
    let word = &e[..n];
    let rest = trim_start(&e[n..]);
    if e.len() == 0 {
        x
    } else if span(word, 61, 61) == n && !(rest.len() > 0 && rest[0] == 61) {
        let done = close(x.done, x.current);
        let current = if eq(&lower(word), b"privatetoken") { Some(param(no_params(), rest)) } else { None };
        Items { done, current }
    } else {
        match x.current {
            Some(p) => Items { done: x.done, current: Some(param(p, e)) },
            None => Items { done: x.done, current: None },
        }
    }
}

/// The parameters of each PrivateToken item.
fn items(field: &[u8]) -> Vec<Params> {
    let parts = elements(field);
    let mut x = Items { done: Vec::new(), current: None };
    let mut i = 0;
    while i < parts.len() {
        x = element(x, &parts[i]);
        i += 1;
    }
    close(x.done, x.current)
}

/// The decoded value. A parameter that occurs twice is an error.
fn decoded(s: &Slot) -> Result<Option<Vec<u8>>, Error> {
    match s {
        Slot::Absent => Ok(None),
        Slot::One(v) => match decode(v) {
            Some(b) => Ok(Some(b)),
            None => Err(Error::Malformed),
        },
        Slot::Many => Err(Error::Malformed),
    }
}

fn required(s: &Slot) -> Result<Vec<u8>, Error> {
    match decoded(s)? {
        Some(b) => Ok(b),
        None => Err(Error::Malformed),
    }
}

fn number(s: &Slot) -> Result<Option<u64>, Error> {
    match s {
        Slot::Absent => Ok(None),
        Slot::One(v) => match parse_decimal(v) {
            Some(n) => Ok(Some(n)),
            None => Err(Error::Malformed),
        },
        Slot::Many => Err(Error::Malformed),
    }
}

/// Extensions are ignored for types that take none.
fn extensions(s: &Slot, tagged: bool) -> Result<Vec<u8>, Error> {
    if !tagged {
        return Ok(Vec::new());
    }
    match decoded(s)? {
        Some(b) => {
            if is_extensions(&b) { Ok(b) } else { Err(Error::Malformed) }
        }
        None => Ok(Vec::new()),
    }
}

pub struct Offer {
    pub challenge: Challenge,
    pub token_key: Option<Vec<u8>>,
    pub max_age: Option<u64>,
    /// Empty if absent, and for types that take none.
    pub extensions: Vec<u8>,
}

fn offer(p: &Params) -> Result<Offer, Error> {
    let challenge = read_challenge(&required(&p.challenge)?)?;
    let tagged = match kind(challenge.kind) {
        Some(k) => k.tagged,
        None => false,
    };
    let token_key = decoded(&p.token_key)?;
    let max_age = number(&p.max_age)?;
    let extensions = extensions(&p.extensions, tagged)?;
    Ok(Offer { challenge, token_key, max_age, extensions })
}

/// The well-formed challenges in a WWW-Authenticate value, of any token type, in order.
pub fn read_offers(field: &[u8]) -> Vec<Offer> {
    let mut out = Vec::new();
    if field.len() > MAX_FIELD {
        return out;
    }
    let all = items(field);
    let mut i = 0;
    while i < all.len() {
        match offer(&all[i]) {
            Ok(o) => out.push(o),
            Err(_) => {}
        }
        i += 1;
    }
    out
}

/// Appends head, the value and a quote.
fn put(out: &mut Vec<u8>, head: &[u8], value: &[u8]) {
    out.extend_from_slice(head);
    out.extend_from_slice(value);
    out.push(34);
}

fn put_extensions(out: &mut Vec<u8>, extensions: &[u8]) {
    if extensions.len() > 0 {
        put(out, b", extensions=\"", &encode(extensions));
    }
}

pub fn write_offer(o: &Offer) -> Vec<u8> {
    let mut out = Vec::new();
    put(&mut out, b"PrivateToken challenge=\"", &encode(&write_challenge(&o.challenge)));
    match &o.token_key {
        Some(k) => put(&mut out, b", token-key=\"", &encode(k)),
        None => {}
    }
    match o.max_age {
        Some(a) => put(&mut out, b", max-age=\"", &decimal(a)),
        None => {}
    }
    put_extensions(&mut out, &o.extensions);
    out
}

#[derive(Clone)]
pub struct Credential {
    pub token: Token,
    /// Empty if absent, and for types that take none.
    pub extensions: Vec<u8>,
}

/// From an Authorization value.
pub fn read_credential(field: &[u8]) -> Result<Credential, Error> {
    if field.len() > MAX_FIELD {
        return Err(Error::Malformed);
    }
    let all = items(field);
    if all.len() != 1 {
        return Err(Error::Malformed);
    }
    let token = read_token(&required(&all[0].token)?)?;
    match kind(token.kind) {
        None => Err(Error::Unsupported),
        Some(k) => {
            let extensions = extensions(&all[0].extensions, k.tagged)?;
            Ok(Credential { token, extensions })
        }
    }
}

pub fn write_credential(c: &Credential) -> Vec<u8> {
    let mut out = Vec::with_capacity(1024);
    put(&mut out, b"PrivateToken token=\"", &encode(&write_token(&c.token)));
    put_extensions(&mut out, &c.extensions);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blanks_only() {
        for s in [&b""[..], b" ", b"\t", b" \t "] {
            assert!(trim_start(s).is_empty() && trim_end(s).is_empty());
        }
    }
}
