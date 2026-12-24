//! Section 6.7: the matrix `A`.

use super::bits::*;
use super::*;
use crate::aes::spec::aes;

verus! {

/// `b = i || j || 0 || 0 || 0 || 0 || 0 || 0`, each element two bytes in little-endian order.
pub(crate) open spec fn aes_input(i: int, j: int) -> Seq<u8> {
    seq![(i % 256) as u8, (i / 256) as u8, (j % 256) as u8, (j / 256) as u8] + Seq::new(12, |_t: int| 0u8)
}

/// Section 6.7.1. Column `j + k` is element `k` of the block at `j`, a multiple of 8.
pub(crate) open spec fn gen_aes(p: Params, seed_a: Seq<u8>) -> Matrix {
    matrix(
        p.n,
        p.n,
        |i: int, column: int|
            {
                let (j, k) = (column - column % 8, column % 8);
                let c = aes(seed_a, aes_input(i, j));
                (c[2 * k + 1] * 256 + c[2 * k]) % q(p)
            },
    )
}

/// Section 6.7.2.
pub(crate) open spec fn gen_shake(p: Params, seed_a: Seq<u8>) -> Matrix {
    matrix(
        p.n,
        p.n,
        |i: int, j: int|
            {
                let b = bytes(string16(i)) + seed_a;
                let c = strings16(bits(shake128(b, 16 * p.n / 8)));
                unsigned(c[j]) % q(p)
            },
    )
}

/// `Gen(seedA)`.
#[verifier::opaque]
pub(crate) open spec fn generate(p: Params, seed_a: Seq<u8>) -> Matrix {
    match p.prg {
        Prg::Aes => gen_aes(p, seed_a),
        Prg::Shake => gen_shake(p, seed_a),
    }
}

} // verus!
