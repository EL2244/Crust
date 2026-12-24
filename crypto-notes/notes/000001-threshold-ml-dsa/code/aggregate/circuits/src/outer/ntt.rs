//! Points of the additive code (aggregate-proof-system.md, section 4).
//!
//! Row x of a codeword is the point cm(x), the sum of the Cantor basis elements cb_i over the set bits i of x. The
//! prover's crate holds the transform itself.
use crate::outer::field::*;
use std::sync::OnceLock;

/// The Cantor basis, and three tables of cm over twelve bits each.
pub struct Omega {
    /// cb_0 to cb_63.
    pub basis: [u64; 64],
    // t[h][x] is the sum of cb_(12 h + i) over the set bits i of x < 4,096.
    t: [Vec<u64>; 3],
}
/// cm(x) for x < 2^36.
#[inline(always)]
pub fn omega(o: &Omega, x: usize) -> u64 {
    o.t[0][x & 4095] ^ o.t[1][x >> 12 & 4095] ^ o.t[2][x >> 24 & 4095]
}
/// The basis and tables, computed once.
pub fn tables() -> &'static Omega {
    static T: OnceLock<Omega> = OnceLock::new();
    T.get_or_init(|| {
        let basis = cantor_basis();
        let t = core::array::from_fn(|h| {
            let mut v = vec![0u64; 4096];
            for x in 1..4096usize {
                v[x] = v[x & (x - 1)] ^ basis[12 * h + x.trailing_zeros() as usize]
            }
            v
        });
        Omega { basis, t }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// cm(x) of aggregate-proof-system.md, section 1: the sum of cb_i over the set bits i of x.
    #[test]
    fn points_from_the_basis() {
        let o = tables();
        for x in [0usize, 1, 2, 3, 4095, 4096, 0x00ab_cdef, (1 << 36) - 1, 0x9_8765_4321] {
            let plain = (0..36).filter(|i| x >> i & 1 == 1).fold(0, |s, i| s ^ o.basis[i]);
            assert_eq!(omega(o, x), plain);
        }
    }
}
