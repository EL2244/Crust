//! Constants of the skip domain of the inner proof's Boolean half (aggregate-inner-proof.md, section 8).
//!
//! The AES field GF(2^8) embeds in K by phi (field.rs, gf8_embedding). The polynomial What_k vanishes at phi(z) for z <
//! 2^k and is 1 at phi(2^k): What_0 = Z, and What_(k+1) is What_k^2 + What_k scaled to be 1 at phi(2^(k+1)).
use crate::outer::field::*;

use std::sync::OnceLock;

/// The constants. Bit z of a word sits at the point phi(z), z < 64.
pub struct Skip {
    /// phi(g^i) for i < 8, with g the generator of the AES field.
    pub emb: [u64; 8],
    /// The scale of each step: What_(k+1) = `step[k]` (What_k^2 + What_k).
    pub step: [u64; 6],
    /// What_k(phi(z)) for k < 7 and z < 128.
    pub what: [[u64; 128]; 7],
}
/// The constants, computed once.
#[expect(
    clippy::needless_range_loop,
    reason = "z is also the element that phi8 maps, and row k + 1 of what is written from row k in the same loop"
)]
pub fn skip() -> &'static Skip {
    static S: OnceLock<Skip> = OnceLock::new();
    S.get_or_init(|| {
        let emb = gf8_embedding();
        let mut what = [[0u64; 128]; 7];
        let mut step = [0u64; 6];
        for z in 0..128 {
            what[0][z] = phi8(&emb, z as u8)
        }
        for k in 0..6 {
            let f = |x: u64| ksq(x) ^ x;
            step[k] = kinv(f(what[k][1 << (k + 1)]));
            for z in 0..128 {
                what[k + 1][z] = kmul(step[k], f(what[k][z]))
            }
        }
        Skip { emb, step, what }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What_k vanishes at phi(z) for z < 2^k and is 1 at phi(2^k).
    #[test]
    fn skip_polynomials() {
        let s = skip();
        for k in 0..7 {
            assert!((0..1 << k).all(|z| s.what[k][z] == 0));
            assert_eq!(s.what[k][1 << k], 1);
        }
    }
}
