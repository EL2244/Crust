//! Digests of strings and actions.
use crate::act::{Act, Msg};
use alloc::vec::Vec;

pub fn sum(b: &[u8]) -> u64 {
    let mut s = b.len() as u64;
    let mut i = 0;
    while i < b.len() {
        s = s.wrapping_mul(0x1_0000_01b3).wrapping_add(b[i] as u64);
        i += 1;
    }
    s
}

fn put_msg(tag: u64, m: &Msg, out: &mut Vec<u64>) {
    out.push(tag);
    let mut i = 0;
    while i < m.len() {
        out.push(sum(&m[i]));
        i += 1;
    }
}

pub fn put_act(a: &Act, out: &mut Vec<u64>) {
    match a {
        Act::Draw(n, f) => out.extend_from_slice(&[1, *n as u64, *f as u64]),
        Act::Ask(m) => put_msg(2, m, out),
        Act::Echo(m) => put_msg(3, m, out),
        Act::Put(k, v) => out.extend_from_slice(&[4, sum(k), v[0], v[16]]),
        Act::Mark => out.push(5),
        Act::Undo => out.push(6),
        Act::Return(m) => put_msg(7, m, out),
    }
}
