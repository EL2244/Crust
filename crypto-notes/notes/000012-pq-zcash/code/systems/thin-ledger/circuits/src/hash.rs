//! The uses of h (B.1 to B.6), outside the circuit. A call takes 12 words: 4 of key, 8 of block.
pub use base::{app, hw, Dg, Z};

macro_rules! domains { ($($n:ident = $v:expr),*) => { $(pub const $n: u64 = $v;)* } }
domains!(
    IDLE = 64,
    NIL = 65,
    ACCT = 66,
    POL = 67,
    NK = 68,
    KEYTREE = 69,
    KAPPA = 70,
    MK = 71,
    TAG = 72,
    PAD = 73,
    PK = 74,
    CM = 75,
    FACT = 76,
    ST = 77,
    CAR = 78,
    WORD = 79,
    DEBIT = 80,
    CREDIT = 81,
    G = 82,
    MASKTREE = 83,
    BATCH3 = 84,
    BATCH = 85,
    BLOCKTIER = 86,
    EPOCHTIER = 87,
    EPOCHLEAF = 88,
    TOPTIER = 89,
    K = 90,
    DIRCHAIN = 91,
    DIRTREE = 92,
    AN = 93,
    EP = 94,
    STMT = 95,
    EFF = 96,
    MSG = 97,
    GRP = 98,
    U = 99,
    THETA = 100,
    BATCHDIGEST = 101,
    CHI = 102,
    FIN = 103,
    SN = 104,
    AH = 105,
    SEAL = 106,
    Q = 107,
    DEAL = 108,
    CO = 109,
    TD = 110
);

/// Tweak of block i of a chain.
pub const fn link(dom: u64, i: usize, last: bool) -> u64 {
    app(dom, (last as u64) << 20 | i as u64)
}
/// Tweak of a statement's continuation block, numbered by the outputs that are still to come.
pub const fn more(left: u64) -> u64 {
    app(STMT, 64 | left)
}
/// Tweak of call r of a directory leaf; the epoch's number fills the low 16 bits.
pub const fn dir_link(r: usize) -> u64 {
    app(DIRCHAIN, (r as u64) << 16)
}
pub fn cat(parts: &[&[u64]]) -> Vec<u64> {
    parts.concat()
}
pub fn dg(w: &[u64]) -> Dg {
    w[..4].try_into().unwrap()
}
/// The chain H_dom, from the key 0.
pub fn chain(dom: u64, w: &[u64]) -> Dg {
    let n = w.len().div_ceil(8);
    w.chunks(8).enumerate().fold(Z, |s, (i, b)| hw(link(dom, i, i + 1 == n), &cat(&[&s, b])))
}
pub fn nil() -> Dg {
    hw(app(NIL, 0), &[])
}
pub fn epoch_key(kappa: &Dg, beta: &Dg, e: u64) -> Dg {
    hw(app(MK, 0), &cat(&[kappa, beta, &[e]]))
}
/// child is 0 for a main slot and c + 1 for child c
pub fn tag(mk: &Dg, e: u64, n: u64, child: u64) -> Dg {
    hw(app(TAG, 0), &cat(&[mk, &[e, n, child]]))
}
pub fn pad(mk: &Dg, e: u64, n: u64, child: u64, nu: u64) -> u64 {
    hw(app(PAD, 0), &cat(&[mk, &[e, n, child, nu]]))[0] & LOW48
}
pub fn address(d: &Dg, a: &Dg) -> Dg {
    chain(PK, &cat(&[d, a]))
}
pub fn note(v: u64, asset: u64, rcm: &Dg, pk: &Dg) -> Dg {
    chain(CM, &cat(&[rcm, pk, &[v, asset]]))
}
pub fn commit(r: &Dg, fact: &[u64]) -> Dg {
    chain(ST, &cat(&[r, &chain(FACT, fact)]))
}
pub const KIND_F: u64 = 0;
pub const KIND_G: u64 = 1;
pub fn word(sigma: &Dg, kind: u64, i: u64, z: &Dg) -> Dg {
    hw(app(WORD, 0), &cat(&[sigma, z, &[kind, i]]))
}
pub fn statement(x: &[u64]) -> Dg {
    let omega = x[0] >> 16 & 63;
    let mut s = (0..6).fold(Z, |s, i| hw(link(STMT, i, false), &cat(&[&s, &x[8 * i..8 * i + 8]])));
    for (j, b) in x[48..].chunks(8).enumerate() {
        s = hw(more(omega - 1 - 2 * j as u64), &cat(&[&s, b]));
    }
    s
}
pub const LOW48: u64 = (1 << 48) - 1;
/// The fee multiple of a level 4s + m: m for s = 0, and (4 + m) 2^(s - 1) above.
pub fn phi(level: u64) -> u64 {
    let (s, m) = (level >> 2, level & 3);
    if s == 0 {
        m
    } else {
        (4 + m) << (s - 1)
    }
}
/// A plaintext: mantissa (36 bits), exponent (4), asset bit, voucher code (2), budget code (5).
#[derive(Clone, Copy, Default, Debug)]
pub struct Plain {
    pub amount: u64,
    pub bit: u64,
    pub k: u64,
    pub budget: u64,
}
pub fn decode(pt: u64) -> Plain {
    Plain {
        amount: (pt & (1 << 36) - 1) << (pt >> 36 & 15),
        bit: pt >> 40 & 1,
        k: [0, 4, 16, 64][(pt >> 41 & 3) as usize],
        budget: 1 << (13 + (pt >> 43 & 31)),
    }
}
/// amount below 2^36, so that the exponent is 0
pub fn encode(amount: u64, bit: u64, kcode: u64, j: u64) -> u64 {
    assert!(amount < 1 << 36);
    amount | bit << 40 | kcode << 41 | j << 43
}
