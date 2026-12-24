//! Party u stands at the point u + 1 modulo q. The weights of a piece at the points of all parties lie on a polynomial
//! of degree T - 1, which is 1 at zero and 0 at each party that lacks the piece. All values here are public.
use mldsa::ring;
use mldsa::ring::Poly;

fn inverse(a: u32) -> u32 {
    let (mut out, mut power) = (1, a);
    for bit in 0..23u32 {
        if (ring::Q - 2) >> bit & 1 == 1 {
            out = ring::mul(out, power);
        }
        power = ring::mul(power, power);
    }
    out
}

/// For each party u, the factor (x_u - x_i) / x_u.
pub fn factors(n: usize, i: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n);
    for u in 0..n as u32 {
        out.push(ring::mul(ring::sub(u + 1, i as u32 + 1), inverse(u + 1)));
    }
    out
}

/// The weight L_H(x_i) of the piece of these holders.
pub fn weight(factors: &[u32], holders: u32) -> u32 {
    let mut out = 1;
    for u in 0..factors.len() {
        if holders >> u & 1 == 0 {
            out = ring::mul(out, factors[u]);
        }
    }
    out
}

/// The value at x of the polynomial through the vectors of the first t parties.
pub fn through(vectors: &[Vec<Poly>], t: usize, x: u32) -> Vec<Poly> {
    let mut out = vec![[0; 256]; vectors[0].len()];
    for u in 0..t {
        add_times(&mut out, basis(t as u32, u as u32, x), &vectors[u]);
    }
    out
}

/// The value at x of the polynomial that is 1 at the point of u and 0 at those of the other parties below t.
fn basis(t: u32, u: u32, x: u32) -> u32 {
    let mut w = 1;
    for v in 0..t {
        if v != u {
            w = ring::mul(w, ring::mul(ring::sub(x, v + 1), inverse(ring::sub(u, v))));
        }
    }
    w
}

fn add_times(to: &mut [Poly], w: u32, from: &[Poly]) {
    for j in 0..to.len() {
        for c in 0..256 {
            to[j][c] = ring::add(to[j][c], ring::mul(w, from[j][c]));
        }
    }
}
