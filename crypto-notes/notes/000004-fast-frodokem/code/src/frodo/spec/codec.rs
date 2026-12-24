//! Sections 6.3 and 6.4: bit strings and byte arrays to matrices and back.

use super::bits::*;
use super::*;

verus! {

/// `ec(val)`.
pub(crate) open spec fn ec(p: Params, val: int) -> int {
    val * q(p) / pow2(p.b) as int
}

/// `dc(c)`.
pub(crate) open spec fn dc(p: Params, c: int) -> int {
    round(c * pow2(p.b), q(p)) % pow2(p.b) as int
}

/// `Encode(b)`.
#[verifier::opaque]
pub(crate) open spec fn encode(p: Params, b: Bits) -> Matrix {
    matrix(
        p.n_hat,
        p.n_hat,
        |i: int, j: int|
            {
                let val = sum(p.b, |k: int| b[(i * p.n_hat + j) * p.b + k] * pow2(k as nat));
                ec(p, val)
            },
    )
}

/// `Decode(C)`: bit `(i * nHat + j) B + k` is bit `k` of `dc(C[i,j])`.
#[verifier::opaque]
pub(crate) open spec fn decode(p: Params, c: Matrix) -> Bits {
    Seq::new(
        p.b * (p.n_hat * p.n_hat),
        |t: int|
            {
                let (entry, k) = (t / p.b as int, t % p.b as int);
                let (i, j) = (entry / p.n_hat as int, entry % p.n_hat as int);
                bit(dc(p, c[i][j]), k)
            },
    )
}

/// `Pack(C, n1, n2)`: bit `(i * n2 + j) D + k` is bit `D - 1 - k` of `C[i,j]`.
#[verifier::opaque]
pub(crate) open spec fn pack(p: Params, c: Matrix, n1: nat, n2: nat) -> Seq<u8> {
    let b = Seq::new(
        p.log_q * n1 * n2,
        |t: int|
            {
                let (entry, k) = (t / p.log_q as int, t % p.log_q as int);
                let (i, j) = (entry / n2 as int, entry % n2 as int);
                bit(c[i][j], p.log_q - 1 - k)
            },
    );
    pack_bytes(b)
}

/// `Unpack(o, n1, n2)`.
#[verifier::opaque]
pub(crate) open spec fn unpack(p: Params, o: Seq<u8>, n1: nat, n2: nat) -> Matrix {
    let b = pack_bits(o);
    matrix(
        n1,
        n2,
        |i: int, j: int|
            sum(p.log_q, |k: int| b[(i * n2 + j) * p.log_q + k] * pow2((p.log_q - 1 - k) as nat)),
    )
}

} // verus!
