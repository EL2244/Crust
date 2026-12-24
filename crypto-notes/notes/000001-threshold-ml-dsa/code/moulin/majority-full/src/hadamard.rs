//! The mixing matrix of a nonce block, H_44 ⊗ H_256 in step 3 of Block (section 4.1 of the signing layer).
//! H_44 is Paley's matrix of the first kind, built on the field of 43 elements, and H_256 is Sylvester's
//! matrix. Entry (256a + i, 256b + j) is `pal(a, b)` times -1 to the number of ones in i AND j. The matrix
//! times its transpose is 11,264 times the identity.
//!
//! The maps work on one-word integers. Each value mod P enters centred. Sylvester's matrix grows magnitudes
//! from 2^43 to 2^51 and Paley's to below 2^56.5, so one reduction mod P ends the map. The values may be
//! shares, so no step branches on them.
use crate::field::{Fp, P};
use crate::secret::Secret;

/// The orders of Paley's factor, of Sylvester's factor and of the whole matrix. The last is also the number
/// of coordinates of a block.
pub const PALEY: usize = 44;
pub const SYLVESTER: usize = 256;
pub const ORDER: usize = PALEY * SYLVESTER;

/// The prime of Paley's construction.
const FIELD: usize = PALEY - 1;

/// Whether x is a nonzero square mod 43.
const fn square(x: usize) -> bool {
    let mut y = 1;
    while y < FIELD {
        if y * y % FIELD == x {
            return true;
        }
        y += 1;
    }
    false
}

/// Entry (a, b) of Paley's matrix: 1 if a = b or a = 0, -1 if b = 0 < a, and otherwise 1 or -1 as b - a is or
/// is not a nonzero square mod 43.
pub const fn pal(a: usize, b: usize) -> i64 {
    if a == b || a == 0 {
        1
    } else if b == 0 {
        -1
    } else if square((b + FIELD - a) % FIELD) {
        1
    } else {
        -1
    }
}

/// Paley's matrix as a table, row by row.
pub const PAL: [[i64; PALEY]; PALEY] = table();

const fn table() -> [[i64; PALEY]; PALEY] {
    let mut table = [[0; PALEY]; PALEY];
    let mut a = 0;
    while a < PALEY {
        table[a] = row(a);
        a += 1;
    }
    table
}

const fn row(a: usize) -> [i64; PALEY] {
    let mut row = [0; PALEY];
    let mut b = 0;
    while b < PALEY {
        row[b] = pal(a, b);
        b += 1;
    }
    row
}

/// Replaces two runs by their sum and their difference, place by place. No sum in this file can overflow. The
/// wrapping operations keep the loops free of overflow checks, which would branch on shares.
fn butterflies(low: &mut [i64], high: &mut [i64]) {
    for j in 0..low.len() {
        let (a, b) = (low[j], high[j]);
        low[j] = a.wrapping_add(b);
        high[j] = a.wrapping_sub(b);
    }
}

fn layer(x: &mut [i64], len: usize) {
    for block in 0..x.len() / (2 * len) {
        let (low, high) = x[2 * len * block..2 * len * (block + 1)].split_at_mut(len);
        butterflies(low, high);
    }
}

/// Applies Sylvester's matrix in place to each run of 256 values. The caller passes a length that is a
/// multiple of 256.
pub fn sylvester(x: &mut [i64]) {
    let mut len = 1;
    while len < SYLVESTER {
        layer(x, len);
        len *= 2;
    }
}

/// Adds sign times a run to the sums.
fn add_run(sums: &mut [i64], sign: i64, run: &[i64]) {
    for j in 0..SYLVESTER {
        sums[j] = sums[j].wrapping_add(sign.wrapping_mul(run[j]));
    }
}

/// Adds to the sums the sum over b of `signs[b]` times run b of x.
fn add_row(sums: &mut [i64], signs: &[i64; PALEY], x: &[i64]) {
    for b in 0..PALEY {
        add_run(sums, signs[b], &x[SYLVESTER * b..SYLVESTER * (b + 1)]);
    }
}

/// Applies Paley's matrix to the 44 runs of a block and adds the result to `out`, which must hold zeros: run
/// a of the result is the sum over b of `pal(a, b)` times run b.
fn paley(x: &[i64], out: &mut [i64]) {
    let rows = &PAL;
    for a in 0..PALEY {
        add_row(&mut out[SYLVESTER * a..SYLVESTER * (a + 1)], &rows[a], x);
    }
}

/// Applies the whole mixing matrix in place to one block of centred integers. The two factors commute, so
/// Sylvester's matrix goes first. Panics unless the block has 11,264 coordinates.
pub fn mix(x: &mut [i64]) {
    assert!(x.len() == ORDER, "a block has 11,264 coordinates");
    let mut out = Secret::new(vec![0i64; ORDER]);
    sylvester(x);
    paley(x, &mut out);
    x.copy_from_slice(&out);
}

/// A multiple of P that makes every result of `mix` positive and keeps it below 2^60, so that one unsigned
/// reduction mod P follows.
const LIFT: i64 = (P << 15) as i64;

fn centre(held: &mut [i64], block: &[Fp]) {
    for i in 0..ORDER {
        held[i] = block[i].centred();
    }
}

fn reduce(block: &mut [Fp], held: &[i64]) {
    for i in 0..ORDER {
        block[i] = Fp::reduce(held[i].wrapping_add(LIFT) as u64);
    }
}

/// Applies the mixing matrix to each whole block of 11,264 values of x. Each block is centred, mixed as
/// integers in a zeroized buffer and reduced mod P.
pub fn on_blocks(x: &mut [Fp]) {
    let mut held = Secret::new(vec![0i64; ORDER]);
    for b in 0..x.len() / ORDER {
        centre(&mut held, &x[ORDER * b..ORDER * (b + 1)]);
        mix(&mut held);
        reduce(&mut x[ORDER * b..ORDER * (b + 1)], &held);
    }
}
