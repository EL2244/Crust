//! Vectors modulo p' in key generation: draws by rejection, interpolation and the encoding at 20 bits.
use crate::prime;
use crate::prime::PRIME;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::Xof;

/// Bytes of a polynomial modulo p'.
pub(crate) const SHORT: usize = 640;
/// A vector of secret residues.
pub(crate) type Values = Wiped<Vec<Poly>>;

/// Values below a bound from a stream, 3 bytes a try under a mask. A value that is kept does not depend on the number
/// of tries, which may show.
pub(crate) fn below(x: Xof, mask: u32, bound: u32, polys: usize) -> Values {
    let (mut stream, mut out, mut c) = (x.finish(), Wiped::new(vec![[0u32; 256]; polys]), 0);
    while c < 256 * polys {
        let low = u32::from(stream.byte()) | (u32::from(stream.byte()) << 8);
        let value = (low | (u32::from(stream.byte()) << 16)) & mask;
        if ct::open(value.wrapping_sub(bound) >> 31) == 1 {
            out.0[c / 256][c % 256] = value;
            c += 1;
        }
    }
    out
}
/// Adds a public factor times a vector, modulo p'.
pub(crate) fn add_times(to: &mut [Poly], by: u32, from: &[Poly]) {
    for j in 0..to.len() {
        for c in 0..256 {
            let term = u64::from(by).wrapping_mul(u64::from(from[j][c]));
            to[j][c] = prime::reduce(term.wrapping_add(u64::from(to[j][c])));
        }
    }
}
/// The Lagrange weight at x of point number a among distinct public points below p'.
fn weight(points: &[u32], a: usize, x: u32) -> u32 {
    let (mut above, mut under) = (1, 1);
    for b in 0..points.len() {
        if b != a {
            above = prime::mul(above, (x + PRIME - points[b]) % PRIME);
            under = prime::mul(under, (points[a] + PRIME - points[b]) % PRIME);
        }
    }
    prime::mul(above, prime::inverse(under))
}
/// The value at x of the polynomial with these values at these points.
pub(crate) fn through(points: &[u32], values: &[Values], x: u32) -> Values {
    let mut out = Wiped::new(vec![[0u32; 256]; values[0].0.len()]);
    for a in 0..points.len() {
        add_times(&mut out.0, weight(points, a, x), &values[a].0);
    }
    out
}
/// pack20.
pub(crate) fn packed(x: &[Poly]) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0u8; SHORT * x.len()]);
    for j in 0..x.len() {
        mldsa::encode::pack(&x[j], 20, &mut out.0, SHORT * j);
    }
    out
}
fn reduced(x: &Poly) -> bool {
    let mut all = true;
    for c in 0..256 {
        all &= x[c] < PRIME;
    }
    all
}
/// The public values of a string of whole polynomials, and whether all lie below p'.
pub(crate) fn unpacked(b: &[u8]) -> (Vec<Poly>, bool) {
    let (mut out, mut all) = (Vec::with_capacity(b.len() / SHORT), true);
    for j in 0..b.len() / SHORT {
        out.push(mldsa::encode::unpack(b, SHORT * j, 20));
        all &= reduced(&out[j]);
    }
    (out, all)
}
