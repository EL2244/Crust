//! The directory as JSON (RFC 8259).

use crate::b64::{decode, encode};
use crate::bytes::{decimal, eq, listed, lower, parse_decimal};
use crate::directory::{entry_ok, Directory, Entry, MAX_KEYS};
use crate::error::Error;
use crate::kind::kind;
use alloc::vec::Vec;

pub const MAX_LEN: usize = 65536;
/// Deeper nesting is refused.
const MAX_DEPTH: usize = 128;
/// The most members of one object.
const MAX_MEMBERS: usize = 64;

fn within(x: u8, lo: u8, hi: u8) -> bool {
    lo <= x && x <= hi
}

/// What the first byte of a UTF-8 sequence asks for: the bytes to follow and the range of the next. None if no
/// sequence starts with it.
fn lead(c: u8) -> Option<(u8, u8, u8)> {
    if c < 0x80 {
        Some((0, 0x80, 0xbf))
    } else if c < 0xc2 {
        None
    } else if c < 0xe0 {
        Some((1, 0x80, 0xbf))
    } else if c < 0xf0 {
        Some((2, if c == 0xe0 { 0xa0 } else { 0x80 }, if c == 0xed { 0x9f } else { 0xbf }))
    } else if c < 0xf5 {
        Some((3, if c == 0xf0 { 0x90 } else { 0x80 }, if c == 0xf4 { 0x8f } else { 0xbf }))
    } else {
        None
    }
}

fn utf8_step(s: Option<(u8, u8, u8)>, c: u8) -> Option<(u8, u8, u8)> {
    match s {
        None => None,
        Some((n, lo, hi)) => {
            if n == 0 {
                lead(c)
            } else if within(c, lo, hi) {
                Some((n - 1, 0x80, 0xbf))
            } else {
                None
            }
        }
    }
}

fn is_utf8(text: &[u8]) -> bool {
    let mut s = Some((0, 0x80, 0xbf));
    let mut i = 0;
    while i < text.len() {
        s = utf8_step(s, text[i]);
        i += 1;
    }
    match s {
        Some((n, _, _)) => n == 0,
        None => false,
    }
}

/// States: 0 start, 1 after the sign, 2 after a leading zero, 3 in the integer, 4 after the point, 5 in the
/// fraction, 6 after e, 7 after its sign, 8 in the exponent, 9 not a number.
fn number_step(s: u8, c: u8) -> u8 {
    if within(c, 48, 57) {
        if s <= 1 {
            if c == 48 { 2 } else { 3 }
        } else if s == 3 {
            3
        } else if within(s, 4, 5) {
            5
        } else if within(s, 6, 8) {
            8
        } else {
            9
        }
    } else if c == 45 {
        if s == 0 {
            1
        } else if s == 6 {
            7
        } else {
            9
        }
    } else if c == 43 {
        if s == 6 { 7 } else { 9 }
    } else if c == 46 {
        if within(s, 2, 3) { 4 } else { 9 }
    } else if c == 101 || c == 69 {
        if within(s, 2, 3) || s == 5 { 6 } else { 9 }
    } else {
        9
    }
}

fn is_number(w: &[u8]) -> bool {
    let mut s = 0;
    let mut i = 0;
    while i < w.len() {
        s = number_step(s, w[i]);
        i += 1;
    }
    s == 2 || s == 3 || s == 5 || s == 8
}

enum Piece {
    /// One of { } [ ] : ,
    Mark(u8),
    /// A string. Escapes of characters outside ASCII give the byte 255.
    Text(Vec<u8>),
    /// An integer below 2^64, with no sign, point or exponent.
    Num(u64),
    /// Another number, true, false or null.
    Other,
}

/// Modes: 0 between pieces, 1 in a number or name, 2 in a string, 3 after a backslash, 4 to 7 before each digit of
/// a \u escape, 8 refused.
struct Lexer {
    mode: u8,
    code: u8,
    text: Vec<u8>,
    out: Vec<Piece>,
}

fn is_word(c: u8) -> bool {
    within(c, 48, 57) || within(c, 97, 122) || c == 69 || c == 43 || c == 45 || c == 46
}

fn end_word(x: &mut Lexer) {
    if is_number(&x.text) {
        x.out.push(match parse_decimal(&x.text) {
            Some(n) => Piece::Num(n),
            None => Piece::Other,
        });
        x.mode = 0;
    } else if eq(&x.text, b"true") || eq(&x.text, b"false") || eq(&x.text, b"null") {
        x.out.push(Piece::Other);
        x.mode = 0;
    } else {
        x.mode = 8;
    }
    x.text = Vec::new();
}

fn between(x: &mut Lexer, c: u8) {
    if c == 123 || c == 125 || c == 91 || c == 93 || c == 58 || c == 44 {
        x.out.push(Piece::Mark(c));
    } else if c == 34 {
        x.mode = 2;
    } else if is_word(c) {
        x.text.push(c);
        x.mode = 1;
    } else if !(c == 32 || c == 9 || c == 10 || c == 13) {
        x.mode = 8;
    }
}

fn in_word(x: &mut Lexer, c: u8) {
    if is_word(c) {
        x.text.push(c);
    } else {
        end_word(x);
        if x.mode == 0 {
            between(x, c);
        }
    }
}

fn in_string(x: &mut Lexer, c: u8) {
    if c == 34 {
        x.out.push(Piece::Text(x.text.clone()));
        x.text = Vec::new();
        x.mode = 0;
    } else if c == 92 {
        x.mode = 3;
    } else if c < 32 {
        x.mode = 8;
    } else {
        x.text.push(c);
    }
}

/// The byte that a backslash and c stand for, or 0.
fn unescape(c: u8) -> u8 {
    if c == 34 || c == 92 || c == 47 {
        c
    } else if c == 98 {
        8
    } else if c == 102 {
        12
    } else if c == 110 {
        10
    } else if c == 114 {
        13
    } else if c == 116 {
        9
    } else {
        0
    }
}

fn in_escape(x: &mut Lexer, c: u8) {
    if c == 117 {
        x.code = 0;
        x.mode = 4;
    } else if unescape(c) == 0 {
        x.mode = 8;
    } else {
        x.text.push(unescape(c));
        x.mode = 2;
    }
}

/// The value of a hexadecimal digit, or 16.
fn digit(c: u8) -> u8 {
    if within(c, 48, 57) {
        c - 48
    } else if within(c, 97, 102) {
        c - 87
    } else if within(c, 65, 70) {
        c - 55
    } else {
        16
    }
}

/// `code` is the value so far, or 255 once it has left ASCII.
fn in_code(x: &mut Lexer, c: u8) {
    let d = digit(c);
    if d == 16 {
        x.mode = 8;
    } else {
        x.code = if x.code < 8 { 16 * x.code + d } else { 255 };
        if x.mode == 7 {
            x.text.push(x.code);
            x.mode = 2;
        } else {
            x.mode += 1;
        }
    }
}

fn lex_step(x: &mut Lexer, c: u8) {
    if x.mode == 0 {
        between(x, c);
    } else if x.mode == 1 {
        in_word(x, c);
    } else if x.mode == 2 {
        in_string(x, c);
    } else if x.mode == 3 {
        in_escape(x, c);
    } else if x.mode <= 7 {
        in_code(x, c);
    }
}

fn lex(text: &[u8]) -> Option<Vec<Piece>> {
    let mut x = Lexer { mode: 0, code: 0, text: Vec::new(), out: Vec::new() };
    let mut i = 0;
    while i < text.len() {
        lex_step(&mut x, text[i]);
        i += 1;
    }
    lex_step(&mut x, 32);
    if x.mode == 0 { Some(x.out) } else { None }
}

/// The value of a member that is read.
enum Field {
    Absent,
    Text(Vec<u8>),
    Num(u64),
    Other,
}

/// What may come next.
const VALUE: u8 = 0;
const VALUE_OR_END: u8 = 1;
const NAME: u8 = 2;
const NAME_OR_END: u8 = 3;
const COLON: u8 = 4;
const COMMA_OR_END: u8 = 5;
const NOTHING: u8 = 6;
const REFUSED: u8 = 7;

/// The names that are read: of the directory, then of an entry.
const URI: u8 = 1;
const KEYS: u8 = 2;
const KIND: u8 = 3;
const KEY: u8 = 4;
const NOT_BEFORE: u8 = 5;
const NOT_AFTER: u8 = 6;

struct Parser {
    next: u8,
    /// The opening marks of the enclosing objects and arrays.
    stack: [u8; 128],
    depth: usize,
    /// The last name in the outer object, and the last in an entry.
    outer: u8,
    inner: u8,
    uri: Field,
    listed: bool,
    kind: Field,
    key: Field,
    not_before: Field,
    not_after: Field,
    keys: Vec<Entry>,
}

fn name(s: &[u8]) -> u8 {
    if eq(s, b"issuer-request-uri") {
        URI
    } else if eq(s, b"token-keys") {
        KEYS
    } else if eq(s, b"token-type") {
        KIND
    } else if eq(s, b"token-key") {
        KEY
    } else if eq(s, b"not-before") {
        NOT_BEFORE
    } else if eq(s, b"not-after") {
        NOT_AFTER
    } else {
        0
    }
}

fn in_entry(p: &Parser) -> bool {
    p.depth == 3 && p.outer == KEYS && p.stack[2] == 123
}

fn absent(f: &Field) -> bool {
    match f {
        Field::Absent => true,
        _ => false,
    }
}

/// Enters the value of a member of an entry. False if it is the second.
fn entry_value(p: &mut Parser, f: Field) -> bool {
    if p.inner == KIND {
        let ok = absent(&p.kind);
        p.kind = f;
        ok
    } else if p.inner == KEY {
        let ok = absent(&p.key);
        p.key = f;
        ok
    } else if p.inner == NOT_BEFORE {
        let ok = absent(&p.not_before);
        p.not_before = f;
        ok
    } else if p.inner == NOT_AFTER {
        let ok = absent(&p.not_after);
        p.not_after = f;
        ok
    } else {
        true
    }
}

/// Enters the value of a member of the outer object.
fn outer_value(p: &mut Parser, f: Field, mark: u8) -> bool {
    if p.outer == URI {
        let ok = absent(&p.uri);
        p.uri = f;
        ok
    } else if p.outer == KEYS {
        let ok = mark == 91 && !p.listed;
        p.listed = true;
        ok
    } else {
        true
    }
}

/// Enters a value, which opens an object or array if `mark` says so. False if it is not allowed here.
fn value(p: &mut Parser, f: Field, mark: u8) -> bool {
    if p.depth == 0 {
        mark == 123
    } else if p.depth == 1 {
        outer_value(p, f, mark)
    } else if p.depth == 2 {
        p.kind = Field::Absent;
        p.key = Field::Absent;
        p.not_before = Field::Absent;
        p.not_after = Field::Absent;
        p.outer != KEYS || mark == 123
    } else if in_entry(p) {
        entry_value(p, f)
    } else {
        true
    }
}

fn known(f: &Field) -> Option<u16> {
    match f {
        Field::Num(n) => {
            if *n <= 0xffff && kind(*n as u16).is_some() { Some(*n as u16) } else { None }
        }
        _ => None,
    }
}

/// Whether the value can be a token type.
fn typed(f: &Field) -> bool {
    match f {
        Field::Num(n) => *n <= 0xffff,
        _ => false,
    }
}

fn entry(value: u16, key: &Field, not_before: &Field, not_after: &Field) -> Option<Entry> {
    match (key, not_before, not_after) {
        (Field::Text(t), Field::Num(a), Field::Num(b)) => match decode(t) {
            Some(key) => {
                let e = Entry { kind: value, key, not_before: *a, not_after: *b };
                if entry_ok(&e) { Some(e) } else { None }
            }
            None => None,
        },
        _ => None,
    }
}

/// At the end of an entry. False if its type is missing or no integer below 2^16, or if its type is known and it is not well formed or exceeds MAX_KEYS.
fn end_entry(p: &mut Parser) -> bool {
    match known(&p.kind) {
        None => typed(&p.kind),
        Some(k) => match entry(k, &p.key, &p.not_before, &p.not_after) {
            Some(e) => {
                if p.keys.len() < MAX_KEYS {
                    p.keys.push(e);
                    true
                } else {
                    false
                }
            }
            None => false,
        },
    }
}

/// Whether the innermost opening mark is this one.
fn inside(p: &Parser, mark: u8) -> bool {
    p.depth > 0 && p.stack[p.depth - 1] == mark
}

fn leave(p: &mut Parser) {
    let ok = if in_entry(p) { end_entry(p) } else { true };
    p.depth -= 1;
    p.next = if !ok {
        REFUSED
    } else if p.depth == 0 {
        NOTHING
    } else {
        COMMA_OR_END
    };
}

fn may_end(next: u8) -> bool {
    next == VALUE_OR_END || next == NAME_OR_END || next == COMMA_OR_END
}

/// At a closing mark; `opening` is the one that it matches.
fn close(p: &mut Parser, opening: u8) {
    if may_end(p.next) && inside(p, opening) {
        leave(p);
    } else {
        p.next = REFUSED;
    }
}

fn enter(p: &mut Parser, mark: u8) {
    if p.next <= VALUE_OR_END && p.depth < MAX_DEPTH && value(p, Field::Other, mark) {
        p.stack[p.depth] = mark;
        p.depth += 1;
        p.next = if mark == 123 { NAME_OR_END } else { VALUE_OR_END };
    } else {
        p.next = REFUSED;
    }
}

fn scalar(p: &mut Parser, f: Field) {
    p.next = if value(p, f, 0) { COMMA_OR_END } else { REFUSED };
}

fn on_mark(p: &mut Parser, c: u8) {
    if c == 123 || c == 91 {
        enter(p, c);
    } else if c == 125 {
        close(p, 123);
    } else if c == 93 {
        close(p, 91);
    } else if c == 58 {
        p.next = if p.next == COLON { VALUE } else { REFUSED };
    } else {
        p.next = if p.next != COMMA_OR_END {
            REFUSED
        } else if inside(p, 123) {
            NAME
        } else {
            VALUE
        };
    }
}

fn on_text(p: &mut Parser, s: &[u8]) {
    if p.next <= VALUE_OR_END {
        scalar(p, Field::Text(s.to_vec()));
    } else if p.next <= NAME_OR_END {
        if p.depth == 1 {
            p.outer = name(s);
        } else if in_entry(p) {
            p.inner = name(s);
        }
        p.next = COLON;
    } else {
        p.next = REFUSED;
    }
}

fn on_scalar(p: &mut Parser, f: Field) {
    if p.next <= VALUE_OR_END {
        scalar(p, f);
    } else {
        p.next = REFUSED;
    }
}

fn parse_step(p: &mut Parser, t: &Piece) {
    match t {
        Piece::Mark(c) => on_mark(p, *c),
        Piece::Text(s) => on_text(p, s),
        Piece::Num(n) => on_scalar(p, Field::Num(*n)),
        Piece::Other => on_scalar(p, Field::Other),
    }
}

fn printable(s: &[u8]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = within(s[i], 33, 126);
        i += 1;
    }
    ok
}

fn parse(pieces: &[Piece]) -> Option<Directory> {
    let mut p = Parser {
        next: VALUE,
        stack: [0; 128],
        depth: 0,
        outer: 0,
        inner: 0,
        uri: Field::Absent,
        listed: false,
        kind: Field::Absent,
        key: Field::Absent,
        not_before: Field::Absent,
        not_after: Field::Absent,
        keys: Vec::new(),
    };
    let mut i = 0;
    while i < pieces.len() {
        parse_step(&mut p, &pieces[i]);
        i += 1;
    }
    match p.uri {
        Field::Text(uri) => {
            if p.next == NOTHING && p.listed && printable(&uri) { Some(Directory { uri, keys: p.keys }) } else { None }
        }
        _ => None,
    }
}

/// Printable ASCII, spaces included.
fn is_ascii(s: &[u8]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = within(s[i], 32, 126);
        i += 1;
    }
    ok
}

/// For each level up to `depth`, the names so far in the object or array that is open there, in lower case.
struct Names {
    depth: usize,
    seen: Vec<Vec<Vec<u8>>>,
}

fn deeper(x: &mut Names) {
    x.depth += 1;
    if x.depth < x.seen.len() {
        x.seen[x.depth] = Vec::new();
    } else {
        x.seen.push(Vec::new());
    }
}

/// False if the name is not printable ASCII, is there already, or is one too many.
fn add_name(x: &mut Names, s: &[u8]) -> bool {
    let name = lower(s);
    let ok = is_ascii(s) && x.seen[x.depth].len() < MAX_MEMBERS && !listed(&x.seen[x.depth], &name);
    if ok {
        x.seen[x.depth].push(name);
    }
    ok
}

fn is_colon(t: &Piece) -> bool {
    match t {
        Piece::Mark(c) => *c == 58,
        _ => false,
    }
}

/// A string before a colon is a name.
fn names_step(x: &mut Names, t: &Piece, next: &Piece) -> bool {
    match t {
        Piece::Mark(c) => {
            if *c == 123 || *c == 91 {
                deeper(x);
            } else if (*c == 125 || *c == 93) && x.depth > 0 {
                x.depth -= 1;
            }
            true
        }
        Piece::Text(s) => !is_colon(next) || add_name(x, s),
        _ => true,
    }
}

/// No object has two names that differ in case only or not at all.
fn distinct(pieces: &[Piece]) -> bool {
    let mut x = Names { depth: 0, seen: Vec::new() };
    x.seen.push(Vec::new());
    let mut ok = true;
    let mut i = 1;
    while ok && i < pieces.len() {
        ok = names_step(&mut x, &pieces[i - 1], &pieces[i]);
        i += 1;
    }
    ok
}

/// Entries of unknown types and unknown members are skipped. The other entries must satisfy `entry_ok`, the URI must be printable
/// ASCII without spaces, and the limits on length, depth, members and keys must hold. Also refused, since other readers could differ:
/// an entry that is no object or whose type is no integer below 2^16, and names that repeat or are not printable ASCII.
pub fn read_directory(text: &[u8]) -> Result<Directory, Error> {
    if text.len() > MAX_LEN || !is_utf8(text) {
        return Err(Error::Malformed);
    }
    match lex(text) {
        None => Err(Error::Malformed),
        Some(pieces) => match parse(&pieces) {
            Some(d) => {
                if distinct(&pieces) { Ok(d) } else { Err(Error::Malformed) }
            }
            None => Err(Error::Malformed),
        },
    }
}

fn put_escaped(out: &mut Vec<u8>, s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        if s[i] == 34 || s[i] == 92 {
            out.push(92);
        }
        out.push(s[i]);
        i += 1;
    }
}

fn put_entry(out: &mut Vec<u8>, e: &Entry) {
    out.extend_from_slice(b"{\"not-after\":");
    out.extend_from_slice(&decimal(e.not_after));
    out.extend_from_slice(b",\"not-before\":");
    out.extend_from_slice(&decimal(e.not_before));
    out.extend_from_slice(b",\"token-key\":\"");
    out.extend_from_slice(&encode(&e.key));
    out.extend_from_slice(b"\",\"token-type\":");
    out.extend_from_slice(&decimal(e.kind as u64));
    out.push(125);
}

pub fn write_directory(d: &Directory) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"{\"issuer-request-uri\":\"");
    put_escaped(&mut out, &d.uri);
    out.extend_from_slice(b"\",\"token-keys\":[");
    let mut i = 0;
    while i < d.keys.len() {
        if i > 0 {
            out.push(44);
        }
        put_entry(&mut out, &d.keys[i]);
        i += 1;
    }
    out.extend_from_slice(b"]}");
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, string::String, vec};
    use sylvanite_core::params::REF_LEN;

    fn one(text: &[u8]) -> Option<Piece> {
        lex(text).filter(|p| p.len() == 1)?.pop()
    }

    fn string(text: &[u8]) -> Option<Vec<u8>> {
        if let Piece::Text(s) = one(text)? { Some(s) } else { None }
    }

    /// A well-formed entry, with more members at its end.
    fn key(more: &str) -> String {
        let key = String::from_utf8(encode(&[3; REF_LEN])).unwrap();
        format!(r#"{{"not-before":1,"not-after":2,"token-key":"{key}","token-type":21251{more}}}"#)
    }

    fn with(keys: &str, more: &str) -> String {
        format!(r#"{{"issuer-request-uri":"/r","token-keys":[{keys}]{more}}}"#)
    }

    fn count(text: &str) -> Option<usize> {
        read_directory(text.as_bytes()).ok().map(|d| d.keys.len())
    }

    /// The parser with neither the length limit nor the name test.
    fn parsed(text: &str) -> Option<usize> {
        parse(&lex(text.as_bytes())?).map(|d| d.keys.len())
    }

    #[test]
    fn utf8_as_in_core() {
        let same = |s: &[u8]| assert_eq!(is_utf8(s), core::str::from_utf8(s).is_ok(), "{s:x?}");
        let edges = [0, 0x7f, 0x80, 0x81, 0xbe, 0xbf, 0xc0, 0xc2];
        for a in 0..=255 {
            same(&[a]);
            for b in 0..=255 {
                same(&[a, b]);
                for c in edges {
                    same(&[a, b, c]);
                    edges.iter().for_each(|&d| same(&[a, b, c, d]));
                }
            }
        }
    }

    /// number = [ minus ] int [ frac ] [ exp ], RFC 8259 section 6.
    fn grammar(w: &[u8]) -> bool {
        let digits = |s: &[u8]| !s.is_empty() && s.iter().all(u8::is_ascii_digit);
        let mut halves = w.splitn(2, |c| b"eE".contains(c));
        let (head, exp) = (halves.next().unwrap(), halves.next());
        let mut parts = head.strip_prefix(b"-").unwrap_or(head).splitn(2, |&c| c == b'.');
        let (int, frac) = (parts.next().unwrap(), parts.next());
        digits(int) && (int.len() == 1 || int[0] != b'0') && frac.is_none_or(digits)
            && exp.is_none_or(|e| digits(e.strip_prefix(b"-").or(e.strip_prefix(b"+")).unwrap_or(e)))
    }

    #[test]
    fn numbers_follow_the_grammar() {
        let letters = b"/0189:+-.eEd";
        for len in 0..6 {
            for n in 0..letters.len().pow(len) {
                let w: Vec<u8> = (0..len).map(|i| letters[n / letters.len().pow(i) % letters.len()]).collect();
                assert_eq!(is_number(&w), grammar(&w), "{w:?}");
            }
        }
    }

    #[test]
    fn classes_of_bytes() {
        for c in 0..=255u8 {
            assert_eq!(is_word(c), c.is_ascii_digit() || c.is_ascii_lowercase() || b"E+-.".contains(&c));
            assert_eq!(digit(c) as u32, (c as char).to_digit(16).unwrap_or(16));
            assert_eq!(lex(&[c]).is_some(), c.is_ascii_digit() || b"{}[]:, \t\r\n".contains(&c));
            assert_eq!(string(&[b'"', c, b'"']).is_some(), c >= 32 && c != b'"' && c != b'\\');
            assert_eq!((printable(&[c]), is_ascii(&[c])), (c.is_ascii_graphic(), c.is_ascii_graphic() || c == b' '));
        }
    }

    #[test]
    fn escapes() {
        for c in 0..=255u8 {
            let want = b"\"\\/bfnrt".iter().position(|&x| x == c).map(|i| vec![b"\"\\/\x08\x0c\n\r\t"[i]]);
            assert_eq!(string(&[b'"', b'\\', c, b'"']), want);
        }
        for code in 0..=0xffffu32 {
            let want = Some(vec![if code < 128 { code as u8 } else { 255 }]);
            assert_eq!(string(format!("\"\\u{code:04x}\"").as_bytes()), want);
            assert_eq!(string(format!("\"\\u{code:04X}\"").as_bytes()), want);
        }
    }

    #[test]
    fn words() {
        assert!(matches!(one(b"18446744073709551615"), Some(Piece::Num(u64::MAX))));
        for w in ["true", "false", "null", "-0", "1e3", "18446744073709551616"] {
            assert!(matches!(one(w.as_bytes()), Some(Piece::Other)), "{w}");
        }
        // A refusal lasts, whatever follows.
        for w in ["tru", "False", "@0\"", "@0000\"", "\"\\x0000\""] {
            assert!(lex(w.as_bytes()).is_none(), "{w}");
        }
    }

    #[test]
    fn shapes() {
        for more in ["", r#","x":["a"]"#, r#","x":[[1,2],{"token-type":1,"y":[false]}]"#, r#","~ ":null"#, r#","token-type":1"#] {
            assert_eq!(count(&with(&key(""), more)), Some(1), "{more}");
        }
        for text in [
            r#"{"issuer-request-uri":"/r","token-keys":{}}"#,
            r#"{"issuer-request-uri":"/r","token-keys":1}"#,
            r#"{"issuer-request-uri":"/r","token-keys":[1"#,
            r#"1,{"issuer-request-uri":"/r","token-keys":[]}"#,
            r#"{"issuer-request-uri":"/r","token-keys":[],"\u001f":1}"#,
            r#"{"issuer-request-uri":"/r","token-keys":[],"x":1,"X":1}"#,
        ] {
            assert_eq!(read_directory(text.as_bytes()).err(), Some(Error::Malformed), "{text}");
        }
    }

    #[test]
    fn types_of_tokens() {
        assert_eq!(count(&with(r#"{"token-type":65535}"#, "")), Some(0));
        assert_eq!(count(&with(r#"{"token-type":65536}"#, "")), None);
        assert_eq!(count(&with(&key("").replace("21251", "86787"), "")), None);
    }

    #[test]
    fn the_parser_refuses_a_second_value() {
        assert_eq!(parsed(&with(&key(""), r#","x":1,"x":1"#)), Some(1));
        assert_eq!(parsed(&with("", r#","token-keys":[]"#)), None);
        assert_eq!(parsed(&with("", r#","issuer-request-uri":"/r""#)), None);
        for name in ["not-before", "not-after", "token-key", "token-type"] {
            for first in ["1", "null", "[]", "\"\""] {
                assert_eq!(parsed(&with(&key("").replace("{", &format!("{{\"{name}\":{first},")), "")), None, "{name} {first}");
            }
        }
    }

    #[test]
    fn limits() {
        let padded = |n: usize| with("", "") + &" ".repeat(n - with("", "").len());
        assert_eq!((count(&padded(65536)), count(&padded(65537)), count(&padded(70000))), (Some(0), None, None));
        let keys = |n: usize| parsed(&with(&vec![key(""); n].join(","), ""));
        assert_eq!((keys(1024), keys(1025)), (Some(1024), None));
        let deep = |n: usize| count(&with("", &format!(",\"x\":{}{}", "[".repeat(n), "]".repeat(n))));
        assert_eq!((deep(127), deep(128)), (Some(0), None));
        let wide = |n: usize| count(&with("", &(0..n).map(|i| format!(",\"{i}\":0")).collect::<String>()));
        assert_eq!((wide(62), wide(63)), (Some(0), None));
    }

    #[test]
    fn states_are_those_listed() {
        for c in 0..=255 {
            assert!((0..=9).all(|s| number_step(s, c) <= 9) && number_step(9, c) == 9);
            for mode in 0..=8 {
                let mut x = Lexer { mode, code: 0, text: b"x".to_vec(), out: vec![] };
                lex_step(&mut x, c);
                assert!(x.mode <= 8 && (mode < 8 || x.mode == 8));
            }
        }
        let marks = b"{}[]:,".map(Piece::Mark);
        for t in marks.iter().chain(&[Piece::Text(vec![]), Piece::Num(0), Piece::Other]) {
            for next in VALUE..=REFUSED {
                let mut p = parser(next, b"");
                parse_step(&mut p, t);
                assert!(p.next <= REFUSED && (next < NOTHING || p.next == REFUSED));
            }
        }
    }

    /// In the list of keys, within these marks.
    fn parser(next: u8, marks: &[u8]) -> Parser {
        let mut stack = [0; 128];
        stack[..marks.len()].copy_from_slice(marks);
        let [uri, kind, key, not_before, not_after] = [(); 5].map(|_| Field::Absent);
        Parser { next, stack, depth: marks.len(), outer: KEYS, inner: 0, uri, listed: true, kind, key, not_before, not_after, keys: vec![] }
    }

    #[test]
    fn names_count_at_their_level() {
        for (marks, inner) in [(&b"{[{"[..], KEY), (b"{[{{", 0)] {
            let mut p = parser(NAME, marks);
            on_text(&mut p, b"token-key");
            assert_eq!((p.outer, p.inner, p.next), (KEYS, inner, COLON));
        }
        assert!(is_colon(&Piece::Mark(58)) && ![Piece::Text(b":".to_vec()), Piece::Num(58), Piece::Other].iter().any(is_colon));
        let mut x = Names { depth: 1, seen: vec![vec![], vec![]] };
        assert!(add_name(&mut x, b"a") && !add_name(&mut x, b"A") && x.seen[1] == [b"a"]);
        for _ in 0..2 {
            assert!(names_step(&mut x, &Piece::Mark(125), &Piece::Other) && x.depth == 0);
        }
    }
}
