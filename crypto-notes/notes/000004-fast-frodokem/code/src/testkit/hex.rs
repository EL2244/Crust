//! Hexadecimal text.

use std::string::String;
use std::vec::Vec;

pub(crate) fn encode(bytes: impl AsRef<[u8]>) -> String {
    let digits = |b: &u8| [b >> 4, b & 15].map(|d| char::from_digit(u32::from(d), 16).unwrap());
    bytes.as_ref().iter().flat_map(digits).collect()
}

/// The bytes of an even run of hexadecimal digits, or `None`.
pub(crate) fn decode(text: &str) -> Option<Vec<u8>> {
    let digits: Option<Vec<u32>> = text.chars().map(|c| c.to_digit(16)).collect();
    let digits = digits.filter(|d| d.len() % 2 == 0)?;
    Some(digits.chunks(2).map(|d| (d[0] << 4 | d[1]) as u8).collect())
}
