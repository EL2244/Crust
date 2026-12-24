//! A reader for the vector files, which hold one JSON object a line, and the digest that they print.
#![allow(dead_code)]
use mldsa::Xof;

/// A JSON value. Numbers are integers, and strings hold no escape.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(i64),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

fn value(s: &str) -> (Json, &str) {
    let word = s.find([',', ']', '}']).unwrap_or(s.len());
    match s.as_bytes()[0] {
        b'"' => {
            let end = s[1..].find('"').expect("a string ends") + 1;
            (Json::Text(s[1..end].into()), &s[end + 1..])
        }
        b'[' => {
            let (mut items, mut rest) = (vec![], &s[1..]);
            while !rest.starts_with(']') {
                let (x, after) = value(rest);
                items.push(x);
                rest = after.strip_prefix(',').unwrap_or(after);
            }
            (Json::List(items), &rest[1..])
        }
        b'{' => {
            let (mut items, mut rest) = (vec![], &s[1..]);
            while !rest.starts_with('}') {
                let (name, after) = value(rest);
                let (x, after) = value(after.strip_prefix(':').expect("a name has a value"));
                items.push((name.text().to_string(), x));
                rest = after.strip_prefix(',').unwrap_or(after);
            }
            (Json::Object(items), &rest[1..])
        }
        b'n' => (Json::Null, &s[word..]),
        b't' | b'f' => (Json::Bool(s.starts_with('t')), &s[word..]),
        _ => (Json::Number(s[..word].parse().expect("an integer")), &s[word..]),
    }
}

impl Json {
    pub fn get(&self, name: &str) -> Option<&Json> {
        let Json::Object(items) = self else { panic!("not an object") };
        items.iter().find(|x| x.0 == name).map(|x| &x.1)
    }
    pub fn at(&self, name: &str) -> &Json {
        self.get(name).unwrap_or_else(|| panic!("no field {name}"))
    }
    pub fn text(&self) -> &str {
        let Json::Text(x) = self else { panic!("not a string") };
        x
    }
    pub fn number(&self) -> i64 {
        let Json::Number(x) = self else { panic!("not a number") };
        *x
    }
    pub fn list(&self) -> &[Json] {
        let Json::List(x) = self else { panic!("not a list") };
        x
    }
    pub fn bytes(&self) -> Vec<u8> {
        harness::unhex(self.text())
    }
    pub fn array<const N: usize>(&self) -> [u8; N] {
        self.bytes().try_into().expect("the string has its length")
    }
    pub fn numbers(&self) -> Vec<i64> {
        self.list().iter().map(Json::number).collect()
    }
}

/// The lines of a file in the folder vectors.
pub fn lines(file: &str) -> Vec<Json> {
    let path = format!("{}/vectors/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).expect("the file can be read");
    text.lines().map(|line| value(line).0).collect()
}

/// The first 16 bytes of SHA3-256, in hexadecimal digits.
pub fn digest(bytes: &[u8]) -> String {
    harness::hex(&Xof::sha3_256().with(bytes).digest32()[..16])
}

/// SHAKE256 of the input, to this length.
pub fn shake(input: &[u8], len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    Xof::shake256().with(input).finish().squeeze(&mut out);
    out
}
