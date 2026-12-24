//! Messages of the layers that stand between an adversary and a game (lean/Sylvanite/Spec/Cost/Layer.lean).

use sylvanite_core::params::DIGEST_BYTES;
use crate::act::Msg;
use alloc::vec::Vec;

fn flag(b: bool) -> u8 {
    if b { 1 } else { 0 }
}

/// An answer: leakage, two optional strings and a verdict. Outputs are added by with_outs.
pub fn reply(leak: Vec<u8>, a: Option<Vec<u8>>, b: Option<Vec<u8>>, ok: bool) -> Msg {
    let mut f = Vec::new();
    f.push(flag(a.is_some()));
    f.push(flag(b.is_some()));
    f.push(0);
    f.push(flag(ok));
    let mut m = Vec::new();
    m.push(leak);
    m.push(f);
    match a {
        Some(x) => m.push(x),
        None => m.push(Vec::new()),
    }
    match b {
        Some(x) => m.push(x),
        None => m.push(Vec::new()),
    }
    m
}

pub fn with_outs(m0: Msg, outs: &[Vec<u8>]) -> Msg {
    let mut m = m0;
    m[1][2] = 1;
    m.extend_from_slice(outs);
    m
}

/// Flag i of an answer: 0 and 1 for the strings in fields 2 and 3, 2 for the outputs, 3 for the verdict.
pub fn has(m: &Msg, i: usize) -> bool {
    m[1][i] == 1
}

/// A call of the game below: the opcode, then the fields of m from index o on.
pub fn down(op: u8, m: &Msg, o: usize) -> Msg {
    let mut h = Vec::new();
    h.push(op);
    let mut out = Vec::new();
    out.push(h);
    out.extend_from_slice(&m[o..m.len()]);
    out
}

/// A number in 16 bytes.
pub fn num(n: u128) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < 16 {
        out.push((n >> (8 * i)) as u8);
        i += 1;
    }
    out
}

pub fn unnum(b: &[u8]) -> u128 {
    let mut n = 0u128;
    let mut i = 16;
    while i > 0 {
        i -= 1;
        n = (n << 8) | (b[i] as u128);
    }
    n
}

/// False for the strings of Blind's coin streams.
pub fn not_coins(b: &[u8]) -> bool {
    !(b.len() == 24 + DIGEST_BYTES && ((0x18 <= b[4] && b[4] <= 0x1d) || b[4] == 0x47))
}
