//! The rejection test and its tables, which follow from the public Z and are made in variable time. The test reads
//! secrets, so each comparison is a mask.
use crate::arith::Pair;
use crate::arith::dots;
use core::hint::black_box;

/// A number below 2^320 in five words, least first.
type Wide = [u64; 5];

fn wide_add(x: &Wide, y: &Wide) -> Wide {
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    for k in 0..5 {
        let s = x[k] as u128 + y[k] as u128 + carry;
        out[k] = s as u64;
        carry = s >> 64;
    }
    assert!(carry == 0);
    out
}

/// x - y, for x >= y.
fn wide_sub(x: &Wide, y: &Wide) -> Wide {
    let mut out = [0u64; 5];
    let mut borrow = 0u128;
    for k in 0..5 {
        let s = (1u128 << 64) + x[k] as u128 - y[k] as u128 - borrow;
        out[k] = s as u64;
        borrow = 1 - (s >> 64);
    }
    assert!(borrow == 0);
    out
}

/// The quotient of x by d > 0, and the remainder.
fn wide_div(x: &Wide, d: u64) -> (Wide, u128) {
    let mut out = [0u64; 5];
    let mut rem = 0u128;
    for step in 0..5 {
        let k = 4 - step;
        let cur = rem * (1 << 64) + x[k] as u128;
        out[k] = (cur / d as u128) as u64;
        rem = cur % d as u128;
    }
    (out, rem)
}

/// Adds x p 2^(64 i) to prod, whose words from i + 4 on are zero.
fn add_row(prod: &mut [u64; 8], x: u64, p: &Wide, i: usize) {
    let mut carry = 0u128;
    for j in 0..4 {
        let cur = prod[i + j] as u128 + x as u128 * p[j] as u128 + carry;
        prod[i + j] = cur as u64;
        carry = cur >> 64;
    }
    prod[i + 4] = carry as u64;
}

/// (p p) >> 256, for p below 2^256. Both tables square each p that they read, so this test bounds their entries.
fn wide_square(p: &Wide) -> Wide {
    assert!(p[4] == 0);
    let mut prod = [0u64; 8];
    for i in 0..4 {
        add_row(&mut prod, p[i], p, i);
    }
    [prod[4], prod[5], prod[6], prod[7], 0]
}

/// The first p of the loop that both tables share, about 2^256 exp(-1 / (unit z)). u changes its sign at each term,
/// so the code keeps its size. A negative quotient rounds down, which adds one to its size if a remainder is lost.
fn first_power(z: u64, unit: u64) -> Wide {
    assert!(z < 1 << 61);
    let mut p: Wide = [0, 0, 0, 0, 1];
    let mut u: Wide = [0, 0, 0, 0, 1];
    for step in 0..8u64 {
        let (shifted, lost) = wide_div(&u, unit);
        let (q, more) = wide_div(&shifted, z * (step + 1));
        if step % 2 == 0 {
            let up = if lost + more > 0 { 1 } else { 0 };
            u = wide_add(&q, &[up, 0, 0, 0, 0]);
            p = wide_sub(&p, &u);
        } else {
            u = q;
            p = wide_add(&p, &u);
        }
    }
    wide_sub(&p, &[32, 0, 0, 0, 0])
}

/// The thresholds of the test: T[j] is about 2^64 exp(-2^j / Z).
pub(crate) fn trials(z: u64) -> [u64; 64] {
    let mut p = first_power(z, 1);
    let mut t = [0u64; 64];
    for j in 0..64 {
        t[j] = p[3];
        p = wide_square(&p);
    }
    t
}

/// The table of the open form's rule: T[j] is about 2^96 exp(-2^j / (2^32 Z)).
pub(crate) fn exps(z: u64) -> [u128; 80] {
    let mut p = first_power(z, 1 << 32);
    let mut t = [0u128; 80];
    for j in 0..80 {
        t[j] = (p[3] as u128 * (1 << 64) + p[2] as u128) >> 32;
        p = wide_square(&p);
    }
    t
}

/// Q = <w1, w1> + 2 <w2, w2>, for w = c times the scaled share.
pub(crate) fn energy(w: &Pair) -> i64 {
    dots(&w.one, &w.one) + 2 * dots(&w.two, &w.two)
}

/// The specification's e = 2 L (<y, W1> + 8 <y', W2>) + |W1|^2 + 2 |W2|^2 + lnMZ for the nonce (y, y'), where den is
/// the common denominator L of the shares, ln_mz is Z ln M, and q = |W1|^2 + 2 |W2|^2. The ratio of densities over M is
/// exp(-e / Z).
pub(crate) fn exponent(den: u64, ln_mz: u64, nonce: &Pair, w: &Pair, q: i64) -> i64 {
    2 * den as i64 * (dots(&nonce.one, &w.one) + 8 * dots(&nonce.two, &w.two)) + q + ln_mz as i64
}

/// Accepts with probability about min(1, exp(-e / Z)): e <= 0, or the coin words[j] is below t[j] at each set bit j of e.
pub(crate) fn accept(t: &[u64; 64], e: i64, words: &[u64; 64]) -> bool {
    let mut passed = 0u64;
    for j in 0..64 {
        let below = ((words[j] as u128).wrapping_sub(t[j] as u128) >> 127) as u64;
        passed |= black_box(below) << j;
    }
    (e & !(e >> 63)) as u64 & !passed == 0
}
