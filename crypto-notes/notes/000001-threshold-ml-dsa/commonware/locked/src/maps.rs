//! Walks over maps with numbers as keys.

use std::collections::BTreeMap;

/// The keys, rising.
pub(crate) fn keys<V>(map: &BTreeMap<u64, V>) -> Vec<u64> {
    let mut out = Vec::new();
    for key in map.keys() {
        out.push(*key);
    }
    out
}

/// Keeps the entries from key least up to below key end.
pub(crate) fn keep<V>(map: &mut BTreeMap<u64, V>, least: u64, end: Option<u64>) {
    let keys = keys(map);
    for k in 0..keys.len() {
        if outside(keys[k], least, end) {
            map.remove(&keys[k]);
        }
    }
}

fn outside(key: u64, least: u64, end: Option<u64>) -> bool {
    match end {
        Some(end) => key < least || key >= end,
        None => key < least,
    }
}
