//! The public test of one response, which the coordinator runs after a failed session. An honest response fails it
//! with chance below 2^-64 plus an advantage against MLWE. All inputs are public.
use crate::ledger::{charge, cosine};
use crate::params::Row;
use crate::suite::ROOT_FACTOR;
use crate::vector::{K, L, ShortK, ShortL, VecK, rotate};
use mldsa::ring::{add_assign, centred, lifted, multiply, size, sub_assign};
use mldsa::{Matrix, Poly, SignedPoly};

/// The second part of the response that the equation A z + z' = X^g w + c t implies, mod± q.
pub fn gap(a: &Matrix, w: &VecK, g: u16, c: &Poly, t: &VecK, z: &ShortL) -> ShortK {
    let mut z_q = [[0; 256]; L];
    for i in 0..L {
        z_q[i] = lifted(&z[i]);
    }
    let mut az = [[0; 256]; K];
    a.times(&z_q, &mut az);
    let mut out = [[0; 256]; K];
    for i in 0..K {
        let mut x = rotate(&w[i], g);
        add_assign(&mut x, &multiply(c, &t[i]));
        sub_assign(&mut x, &az[i]);
        out[i] = centred(&x);
    }
    out
}

/// The number of values above this size.
fn above(p: &SignedPoly, bound: u32) -> u32 {
    let mut n = 0;
    for j in 0..256 {
        if size(p[j]) > bound {
            n += 1;
        }
    }
    n
}

/// The squared norm, for values below 2^23.
fn energy(p: &SignedPoly) -> u64 {
    let mut sum = 0;
    for j in 0..256 {
        let x = size(p[j]) as u64;
        sum += x * x;
    }
    sum
}

fn square(x: u32) -> u64 {
    x as u64 * x as u64
}

fn short_first(row: &Row, z: &ShortL) -> bool {
    let mut good = true;
    for i in 0..L {
        if above(&z[i], row.z_sup) > 0 || energy(&z[i]) > square(row.z_poly) {
            good = false;
        }
    }
    good
}

fn short_second(row: &Row, e: &ShortK) -> bool {
    let mut large = 0;
    let mut total = 0;
    for i in 0..K {
        large += above(&e[i], row.e_sup);
        total += energy(&e[i]);
    }
    large == 0 && total <= square(row.e_norm)
}

/// The squared size of p at root j, with both parts rounded to integers, for values below 2^20.
fn at_root(p: &SignedPoly, j: usize) -> u64 {
    let mut re: i64 = 32768;
    let mut im: i64 = 32768;
    for k in 0..256 {
        re += p[k] as i64 * cosine(k * (2 * j + 1)) as i64;
        im += p[k] as i64 * cosine(k * (2 * j + 1) + 384) as i64;
    }
    let a = (re >> 16).unsigned_abs();
    let b = (im >> 16).unsigned_abs();
    a * a + b * b
}

fn energy_at_root(e: &ShortK, j: usize) -> u64 {
    let mut sum = 0;
    for i in 0..K {
        sum += at_root(&e[i], j);
    }
    sum
}

/// Whether no root holds too much of the gap. Without this test, parties could pile their noise onto one frequency.
fn flat(row: &Row, c: &Poly, e: &ShortK) -> bool {
    let cost = charge(c);
    let mut good = true;
    for j in 0..128 {
        let weight = (cost[j] + 0xffff_ffff) >> 32;
        if energy_at_root(e, j) > ROOT_FACTOR * (row.v0 as u64 + row.vs as u64 * weight) {
            good = false;
        }
    }
    good
}

/// Whether a response z with gap e on the challenge c lies within the bounds of an honest one.
pub fn plausible(row: &Row, c: &Poly, z: &ShortL, e: &ShortK) -> bool {
    short_first(row, z) && short_second(row, e) && flat(row, c, e)
}
