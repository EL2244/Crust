//! The field of P^4 elements, modulo X^4 - 31.
use seed_engine::large;

/// The product, on four coefficients each.
pub fn times(a: &[u64], b: &[u64]) -> [u64; 4] {
    let mut out = [0; 4];
    for i in 0..4 {
        for j in 0..4 {
            let x = large::mul(a[i], b[j]);
            out[(i + j) % 4] = large::add(out[(i + j) % 4], if i + j < 4 { x } else { large::mul(x, 31) });
        }
    }
    out
}

/// The first six coordinates of (f_1 y, f_2 y), for f of eight coefficients.
pub fn circ(f: &[u64], y: &[u64]) -> [u64; 6] {
    let (a, b) = (times(&f[..4], y), times(&f[4..8], y));
    [a[0], a[1], a[2], a[3], b[0], b[1]]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_modulus_is_irreducible() {
        assert!(large::P % 4 == 1 && large::power(31, (large::P - 1) / 2) == large::P - 1);
        assert_eq!(times(&[0, 0, 0, 1], &[0, 1, 0, 0]), [31, 0, 0, 0]);
    }
}
