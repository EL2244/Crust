//! Lists of keys as clients get them.

use crate::bytes::{join, put64};
use alloc::vec::Vec;

/// The answer to `List`: a time at which the directory was in service, and its text.
pub fn dated(date: u64, text: &[u8]) -> Vec<u8> {
    let mut head = Vec::new();
    put64(&mut head, date);
    join(&head, text)
}
