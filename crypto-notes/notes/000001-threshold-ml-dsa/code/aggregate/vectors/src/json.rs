//! A reader for the part of JSON that the cases use: no escapes, and whole numbers.

/// A value.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    /// null.
    Null,
    /// A whole number.
    Number(u64),
    /// A string.
    Text(String),
    /// A list.
    List(Vec<Json>),
    /// An object, with its keys in order.
    Object(Vec<(String, Json)>),
}

impl Json {
    /// The value in this text. It panics on other text.
    pub fn parse(text: &str) -> Json {
        let mut rest = text;
        let value = value(&mut rest);
        assert!(rest.trim().is_empty(), "text follows the value");
        value
    }
    /// The value under a key, or null.
    pub fn get(&self, key: &str) -> &Json {
        match self {
            Json::Object(pairs) => pairs.iter().find(|p| p.0 == key).map_or(&Json::Null, |p| &p.1),
            _ => &Json::Null,
        }
    }
    /// The items of a list, or none.
    pub fn list(&self) -> &[Json] {
        if let Json::List(items) = self { items } else { &[] }
    }
    /// The items under a key. It panics unless they are this many, so that a loop over them cannot pass on none.
    pub fn counted(&self, key: &str, count: usize) -> &[Json] {
        assert_eq!(self.get(key).list().len(), count, "items under {key}");
        self.get(key).list()
    }
    /// The string, or the empty string.
    pub fn text(&self) -> &str {
        if let Json::Text(text) = self { text } else { "" }
    }
    /// The number, if it is one.
    pub fn number(&self) -> Option<u64> {
        if let Json::Number(n) = self { Some(*n) } else { None }
    }
    /// The number as an index. It panics on another value.
    pub fn index(&self) -> usize {
        self.number().expect("a number") as usize
    }
    /// The bytes of a string of hexadecimal digits.
    pub fn bytes(&self) -> Vec<u8> {
        harness::unhex(self.text())
    }
}

fn take(rest: &mut &str, mark: char) -> bool {
    *rest = rest.trim_start();
    rest.strip_prefix(mark).map(|after| *rest = after).is_some()
}

fn items<T>(rest: &mut &str, close: char, mut item: impl FnMut(&mut &str) -> T) -> Vec<T> {
    let mut out = Vec::new();
    while !take(rest, close) {
        assert!(out.is_empty() || take(rest, ','), "a comma parts two items");
        out.push(item(rest))
    }
    out
}

fn value(rest: &mut &str) -> Json {
    if take(rest, '[') {
        Json::List(items(rest, ']', value))
    } else if take(rest, '{') {
        Json::Object(items(rest, '}', |rest| {
            let key = value(rest).text().to_string();
            assert!(take(rest, ':'), "a colon follows a key");
            (key, value(rest))
        }))
    } else if take(rest, '"') {
        let (text, after) = rest.split_once('"').expect("a string ends");
        *rest = after;
        Json::Text(text.to_string())
    } else {
        let end = rest.find([',', ']', '}', '\n']).unwrap_or(rest.len());
        let (word, after) = rest.split_at(end);
        *rest = after;
        if word.trim() == "null" { Json::Null } else { Json::Number(word.trim().parse().expect("a number")) }
    }
}
