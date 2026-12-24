//! E_4 as an extension of degree 2 of E_2 (aggregate-proof-system.md, section 1, from E_4 to E_2).
use crate::outer::field::E;
use gf128::outer::field::E as E2;

/// u: the root of E_2's modulus in E_4 that emb uses.
const U: E = E([0x8e59_9c5a_232d_87bc, 0x2ade_c2f6_fb57_d3df, 0xaab6_0823_8858_a420, 0xc034_656a_b987_bbf2]);
/// a: Y^2 = emb(a) Y + emb(b).
const A: E2 = E2([0x18ef_95c0_b8a6_53e4, 0x8000_0000_0000_000d]);
/// b.
const B: E2 = E2([0xc5c2_c5b0_7b6f_896c, 0xc034_656a_b987_bbf2]);

/// emb: the embedding of E_2 in E_4.
pub fn iota(z: E2) -> E {
    E::from_k(z.0[0]) + U.mul_k(z.0[1])
}
/// emb of each element.
pub fn iota_all(z: &[E2]) -> Vec<E> {
    z.iter().map(|&z| iota(z)).collect()
}

/// lam_rho, linear over E_2, held as the images of 1, Y, Y^2 and Y^3.
pub struct Lam([E2; 4]);
impl Lam {
    /// lam_rho for the draw rho.
    pub fn new(rho: E2) -> Self {
        Self([E2::ONE, rho, B + rho * A, A * B + rho * (B + A.sq())])
    }
    /// lam_rho(e).
    pub fn of(&self, e: E) -> E2 {
        (0..4).map(|l| self.0[l].mul_k(e.0[l])).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;

    /// emb and lam_rho of aggregate-proof-system.md, section 1.
    #[test]
    fn the_tower() {
        let (mut r2, mut r4) = (gf128::outer::field::CheckRng::new(6), CheckRng::new(7));
        let y = E::basis(1);
        assert_eq!(y.sq(), iota(A) * y + iota(B));
        for _ in 0..20 {
            let (a, b, e, rho) = (r2.e(), r2.e(), r4.e(), r2.e());
            assert_eq!(iota(a * b), iota(a) * iota(b));
            assert_eq!(iota(a + b), iota(a) + iota(b));
            let lam = Lam::new(rho);
            assert_eq!(lam.of(iota(a) * e), a * lam.of(e));
            assert_eq!(lam.of(y), rho);
        }
    }
}
