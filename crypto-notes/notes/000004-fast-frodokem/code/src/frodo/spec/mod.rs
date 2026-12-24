//! FrodoKEM as draft-longa-cfrg-frodokem-03 defines it: sections 4 to 7 and 9, in the draft's
//! names, to be read beside it. [`kernels`] is not from the draft.
//!
//! A bit string is a sequence of integers 0 or 1, and a matrix is a sequence of rows of integers.
//! An entry in `Z_q` is its representative from 0 to `q - 1`. A sampled entry is the signed
//! integer that the draft samples, and the matrix operations reduce their results modulo `q`. A
//! loop that accumulates a value is a [`sum`], and a loop that fills an array is the value at each
//! index. Inputs and outputs that the draft calls bit strings are byte arrays here, as section 6.1
//! allows, and [`bits::bits`] or [`bits::pack_bits`] marks each place where their bits are read.

pub(crate) mod bits;
pub(crate) mod codec;
pub(crate) mod generate;
pub(crate) mod kem;
pub(crate) mod kernels;
pub(crate) mod sample;

use super::params::Level;
use super::params::ParamSet;
use super::params::Prg;
use crate::sha3::spec::shake128;
use crate::sha3::spec::shake256;
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Section 5: a parameter set. Lengths are in bits.
pub(crate) struct Params {
    /// `D`, with `q = 2^D`.
    pub log_q: nat,
    /// `n`.
    pub n: nat,
    /// `nHat`.
    pub n_hat: nat,
    /// `B`.
    pub b: nat,
    /// `d`.
    pub d: nat,
    /// `lenA`.
    pub len_a: nat,
    /// `lensec`.
    pub len_sec: nat,
    /// Whether `SHAKE` is SHAKE128; otherwise it is SHAKE256.
    pub shake_is_128: bool,
    /// `lenSE`.
    pub len_se: nat,
    /// `lensalt`.
    pub len_salt: nat,
    /// `T_X`.
    pub t_x: Seq<int>,
    /// The generator of the matrix `A`.
    pub prg: Prg,
}

/// `q`.
pub(crate) open spec fn q(p: Params) -> int {
    pow2(p.log_q) as int
}

/// One row of a table of section 9.1, at the column of `level`.
pub(crate) open spec fn column<T>(level: Level, at_640: T, at_976: T, at_1344: T) -> T {
    match level {
        Level::N640 => at_640,
        Level::N976 => at_976,
        Level::N1344 => at_1344,
    }
}

/// Table 5.
pub(crate) open spec fn table_5(level: Level) -> Seq<int> {
    column(
        level,
        seq![4643int, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766, 32767],
        seq![5638int, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767],
        seq![9142int, 23462, 30338, 32361, 32725, 32765, 32767],
    )
}

/// Tables 1, 2, 3 and 5.
pub(crate) open spec fn params(set: ParamSet) -> Params {
    let l = set.level;
    Params {
        log_q: column(l, 15, 16, 16),
        n: column(l, 640, 976, 1344),
        n_hat: column(l, 8, 8, 8),
        b: column(l, 2, 3, 4),
        d: column(l, 12, 10, 6),
        len_a: column(l, 128, 128, 128),
        len_sec: column(l, 128, 192, 256),
        shake_is_128: column(l, true, false, false),
        len_se: if set.ephemeral { column(l, 128, 192, 256) } else { column(l, 256, 384, 512) },
        len_salt: if set.ephemeral { column(l, 0, 0, 0) } else { column(l, 256, 384, 512) },
        t_x: table_5(l),
        prg: set.prg,
    }
}

/// `f(0) + f(1) + ... + f(n - 1)`.
pub(crate) open spec fn sum(n: nat, f: spec_fn(int) -> int) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        sum((n - 1) as nat, f) + f(n - 1)
    }
}

/// Section 4, `a / b` rounded to the nearest integer for positive `b`: the floor of `a / b + 1/2`.
pub(crate) open spec fn round(a: int, b: int) -> int {
    (2 * a + b) / (2 * b)
}

/// `SHAKE(x, y)`, for `y` bits that are a whole number of bytes.
#[verifier::opaque]
pub(crate) open spec fn shake(p: Params, x: Seq<u8>, y: nat) -> Seq<u8> {
    if p.shake_is_128 {
        shake128(x, y / 8)
    } else {
        shake256(x, y / 8)
    }
}

/// A matrix: `C[i,j]` is `c[i][j]`.
pub(crate) type Matrix = Seq<Seq<int>>;

/// The `n1 * n2` matrix whose entry `[i,j]` is `f(i, j)`.
pub(crate) open spec fn matrix(n1: nat, n2: nat, f: spec_fn(int, int) -> int) -> Matrix {
    Seq::new(n1, |i: int| Seq::new(n2, |j: int| f(i, j)))
}

/// The number of rows.
pub(crate) open spec fn rows(c: Matrix) -> nat {
    c.len()
}

/// The number of columns, of a matrix that has a row.
pub(crate) open spec fn cols(c: Matrix) -> nat {
    c[0].len()
}

/// `C^T`.
#[verifier::opaque]
pub(crate) open spec fn transpose(c: Matrix) -> Matrix {
    matrix(cols(c), rows(c), |i: int, j: int| c[j][i])
}

/// `X * Y` over `Z_q`.
#[verifier::opaque]
pub(crate) open spec fn mat_mul(p: Params, x: Matrix, y: Matrix) -> Matrix {
    matrix(rows(x), cols(y), |i: int, j: int| sum(cols(x), |k: int| x[i][k] * y[k][j]) % q(p))
}

/// `X + Y` over `Z_q`.
#[verifier::opaque]
pub(crate) open spec fn mat_add(p: Params, x: Matrix, y: Matrix) -> Matrix {
    matrix(rows(x), cols(x), |i: int, j: int| (x[i][j] + y[i][j]) % q(p))
}

/// `X - Y` over `Z_q`.
#[verifier::opaque]
pub(crate) open spec fn mat_sub(p: Params, x: Matrix, y: Matrix) -> Matrix {
    matrix(rows(x), cols(x), |i: int, j: int| (x[i][j] - y[i][j]) % q(p))
}

} // verus!
