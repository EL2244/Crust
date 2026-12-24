//! The Hadamard matrix of order 11,264 that mixes a block of nonce entries, so that each coordinate is a sum of
//! thousands of independent terms and near Gaussian. It is the Kronecker product of Paley's matrix of order 44 and
//! Sylvester's of order 256.
//!
//! The maps run on signed words: a centred value has 43 bits, Sylvester's factor adds 8 and Paley's under 5.5, and one
//! reduction mod P follows. They act on shares, so they branch on no value.
use crate::field::{Fp, P};
use crate::secret::Secret;

/// The order of Paley's factor.
pub const PALEY: usize = 44;
/// The order of Sylvester's factor.
pub const SYLVESTER: usize = 256;
/// The order of the product, which is the number of coordinates of a block.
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

/// Entry (a, b) of Paley's matrix.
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

/// Paley's matrix, row by row.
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

/// The sums and differences of two runs. No sum here can wrap, and the wrapping forms keep overflow checks, which
/// would branch on shares, out of the loops.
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

/// Sylvester's matrix on each run of 256 values, in place.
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

/// Adds the sum over b of signs[b] times run b.
fn add_row(sums: &mut [i64], signs: &[i64; PALEY], x: &[i64]) {
    for b in 0..PALEY {
        add_run(sums, signs[b], &x[SYLVESTER * b..SYLVESTER * (b + 1)]);
    }
}

/// Paley's matrix on the 44 runs of a block, into zeros.
fn paley(x: &[i64], out: &mut [i64]) {
    let rows = &PAL;
    for a in 0..PALEY {
        add_row(&mut out[SYLVESTER * a..SYLVESTER * (a + 1)], &rows[a], x);
    }
}

/// The matrix on one block of integers. The two factors commute.
pub fn mix(x: &mut [i64]) {
    assert!(x.len() == ORDER, "a block has 11,264 coordinates");
    let mut out = Secret::new(vec![0i64; ORDER]);
    sylvester(x);
    paley(x, &mut out);
    x.copy_from_slice(&out);
}

/// A multiple of P that lifts each result of mix into [0, 2^60).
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

/// The matrix on each block of a vector mod P.
pub fn on_blocks(x: &mut [Fp]) {
    let mut held = Secret::new(vec![0i64; ORDER]);
    for b in 0..x.len() / ORDER {
        centre(&mut held, &x[ORDER * b..ORDER * (b + 1)]);
        mix(&mut held);
        reduce(&mut x[ORDER * b..ORDER * (b + 1)], &held);
    }
}

#[cfg(test)]
mod tests;
