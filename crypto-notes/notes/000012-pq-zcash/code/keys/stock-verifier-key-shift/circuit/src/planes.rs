//! The inputs that both circuits share, as bit planes: one word holds one bit of 64 coefficients.
use prover::region::{Region, N};

pub const B: i64 = 3456;
pub const E0: i64 = 4094;
/// Offset of the low part: a coefficient of 2^13 t1 + e is stored as t1 in 10 planes over e + 4096 in 13.
pub const LOW: i64 = 4096;

thread_local!(/** Control: leaves out both range checks. */ pub static UNCHECKED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

fn never(r: &mut Region, a: N, b: N) {
    if !UNCHECKED.get() {
        r.row(a, b, 0);
    }
}

fn and(r: &mut Region, a: N, b: N) -> N {
    let w = r.and(a, b, 0);
    r.id(w)
}

fn or(r: &mut Region, a: N, b: N) -> N {
    let c = r.xor(a, b);
    let w = r.and(a, b, c);
    r.id(w)
}

/// 13 planes that hold r + B, with the check r + B < 2B = 27 * 2^8 on the top five.
pub fn shift(r: &mut Region) -> u32 {
    let w = r.io.len() as u32;
    for _ in 0..13 {
        r.word(false);
    }
    r.begin(60);
    let b: Vec<N> = (8..13).map(|i| r.id(w + i)).collect();
    let (top, low) = (and(r, b[4], b[3]), and(r, b[1], b[0]));
    let low = or(r, b[2], low);
    never(r, top, low);
    r.end();
    w
}

/// 23 planes that hold 2^13 t1 + e + 4096. The check 2 <= e + 4096 <= 8189 says that planes 1 to 12 are not all equal.
/// The planes of t1 are wired out, to be hashed.
pub fn shifted_key(r: &mut Region) -> u32 {
    let w = r.io.len() as u32;
    for i in 0..23 {
        r.word(i >= 13);
    }
    r.begin(61);
    let first = r.id(w + 1);
    let d: Vec<N> = (2..13)
        .map(|i| {
            let x = r.id(w + i);
            r.xor(x, first)
        })
        .collect();
    let any = d[1..10].iter().fold(d[0], |a, &x| or(r, a, x));
    let (a, b) = (r.not(any), r.not(d[10]));
    never(r, a, b);
    r.end();
    w
}
