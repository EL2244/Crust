//! A planted fault: the check of a MAC that stops at the first wrong byte.

use crate::bytes::ct_eq;
use crate::mac::mac;

fn agree(want: &[u8], tag: &[u8]) -> bool {
    let mut ok = want.len() == tag.len();
    let mut i = 0;
    while ok && i < want.len() {
        ok = ct_eq(&want[i..i + 1], &tag[i..i + 1]);
        i += 1;
    }
    ok
}

pub fn check(key: &[u8; 32], m: &[u8], tag: &[u8]) -> bool {
    agree(&mac(key, m), tag)
}
