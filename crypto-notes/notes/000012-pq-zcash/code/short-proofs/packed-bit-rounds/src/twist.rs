//! Twisted sums over powers of the Frobenius map (Section A).
use prover::{field::*, verify::dot};
use std::sync::OnceLock;

/// An F2-linear map on 64-bit words, by byte tables.
pub struct WordMap(Vec<[u64; 256]>);
impl WordMap {
    /// The map that sends bit i to img[i].
    pub fn new(img: &[u64; 64]) -> WordMap {
        WordMap(
            (0..8)
                .map(|g| {
                    let mut t = [0; 256];
                    for v in 1..256usize {
                        t[v] = t[v & (v - 1)] ^ img[8 * g + v.trailing_zeros() as usize];
                    }
                    t
                })
                .collect(),
        )
    }
    #[inline(always)]
    pub fn apply(&self, x: u64) -> u64 {
        (0..8).fold(0, |s, g| s ^ self.0[g][(x >> (8 * g)) as usize & 255])
    }
}

/// The K-automorphism of F that sends y to sigma^e(y).
#[inline(always)]
pub fn y_power(x: F, e: i32) -> F {
    let [a, b, c] = x.0;
    match e.rem_euclid(3) {
        0 => x,
        1 => F([a, c, b ^ c]),
        _ => F([a, b ^ c, b]),
    }
}

/// sigma^e(x) for any integer e.
pub fn frob(x: F, e: i32) -> F {
    static T: OnceLock<Vec<WordMap>> = OnceLock::new();
    let t =
        &T.get_or_init(|| (0..64).map(|j| WordMap::new(&moore()[(64 - j) % 64])).collect())[e.rem_euclid(64) as usize];
    y_power(F(x.0.map(|a| t.apply(a))), e)
}

/// sigma^j(x) for j < 64.
pub fn conjugates(x: F) -> [F; 64] {
    let mut o = [x; 64];
    for j in 1..64 {
        o[j] = o[j - 1].sq();
    }
    o
}
/// sigma^-j(x) for j < 64. On K, sigma^-64 is the identity.
pub fn inverse_conjugates(x: F) -> [F; 64] {
    let mut o = [x; 64];
    let mut s = y_power(x, -64);
    for j in (1..64).rev() {
        s = s.sq();
        o[j] = s;
    }
    o
}

/// The lists d and d*, as exponents of sigma.
pub const DOWN: [i32; 6] = [1, 2, 4, 8, 16, 32];
pub const UP: [i32; 6] = [-32, -16, -8, -4, -2, -1];
/// Reverses the six digits of an index.
pub fn star(j: usize) -> usize {
    (j as u8).reverse_bits() as usize >> 2
}

/// The coefficients psi_j of the twisted sum with automorphisms s and twists tau.
pub fn psi(s: &[i32], tau: &[F]) -> Vec<F> {
    let mut t = vec![F::ONE];
    for (e, x) in s.iter().zip(tau).rev() {
        t = t.iter().flat_map(|p| [*p, *x * frob(*p, *e)]).collect();
    }
    t
}
/// The coefficients phi_j left by six down rounds with challenges lam.
pub fn phi(lam: &[F]) -> Vec<F> {
    let p = psi(&UP, &lam.iter().rev().cloned().collect::<Vec<_>>());
    (0..64).map(|j| p[star(j)]).collect()
}

/// A twisted sum in the middle of its rounds. Entry j of v is s^j(U_j), so that the sum is <psi, v>.
#[derive(Clone)]
pub struct Twisted {
    pub s: Vec<i32>,
    pub tau: Vec<F>,
    pub v: Vec<F>,
}
impl Twisted {
    /// The sum Q with twists tau over the table b.
    pub fn down(tau: &[F], b: &[F]) -> Twisted {
        Twisted { s: DOWN.to_vec(), tau: tau.to_vec(), v: (0..64).map(|j| frob(b[j], j as i32)).collect() }
    }
    /// The sum P with challenges lam over the table b.
    pub fn up(lam: &[F], b: &[F]) -> Twisted {
        Twisted { s: UP.to_vec(), tau: lam.iter().rev().cloned().collect(), v: (0..64).map(|j| b[star(j)]).collect() }
    }
    pub fn sum(&self) -> F {
        dot(&psi(&self.s, &self.tau), &self.v)
    }
    fn odd(&self) -> Vec<F> {
        self.v.chunks(2).map(|p| frob(p[1], -self.s[0])).collect()
    }
    /// (T^0, T^1)
    pub fn halves(&self) -> (F, F) {
        let p = psi(&self.s[1..], &self.tau[1..]);
        (dot(&p, &self.v.iter().step_by(2).cloned().collect::<Vec<_>>()), dot(&p, &self.odd()))
    }
    pub fn fold(&mut self, lam: F) {
        self.v = self.v.chunks(2).zip(self.odd()).map(|(p, o)| p[0] + lam * o).collect();
        self.s.remove(0);
        self.tau.remove(0);
    }
}
