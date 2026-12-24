//! The two factors of each entry. They are linear in the secret signs, so a party forms its shares of them alone. Places
//! and branches read public values only.
use moulin_core::field::{Fp, P};
use moulin_core::secret::Secret;

use crate::profile::{DIVISOR, KINDS, Profile, SHORT};
use crate::signs::bit;

/// Adds one level to the sums of parallel lines. Line c reads the point at c + shift mod the prime in a row of points,
/// under its public sign and the weight of its kind.
fn add(sums: &mut [u64], points: &[Fp], shift: usize, bits: &[u8], kinds: &[usize], weights: &[u64]) {
    let q = points.len();
    for c in 0..q {
        let z = c + shift;
        let value = points[if z < q { z } else { z - q }].value();
        let negate = 0u64.wrapping_sub(bit(bits, 0, c));
        let signed = value ^ (negate & (value ^ P.wrapping_sub(value)));
        sums[c] = sums[c].wrapping_add(weights[kinds[c]].wrapping_mul(signed));
    }
}

/// The sums of the lines (a; b, c) over these levels, by c, not reduced. They lie below 2^54 if the weights
/// of a line add up to less than 2^10, as on D18 and D35, and below 2^55 on the test profile of blocks.
fn sums(
    profile: &Profile,
    public: &[u8],
    signs: &[Fp],
    weights: &[u64],
    kinds: &[usize],
    a: usize,
    b: usize,
    from: usize,
    to: usize,
) -> Secret<Vec<u64>> {
    let q = profile.prime;
    let mut out = Secret::new(vec![0; q]);
    for k in from..to {
        let (start, row) = (profile.point(k, (b + a * k) % q, 0), profile.row(a, k, b));
        let (points, bits) = (&signs[start..start + q], &public[row..row + profile.row_bytes()]);
        add(&mut out, points, a * a * k % q, bits, kinds, &weights[(KINDS + 1) * k..(KINDS + 1) * (k + 1)]);
    }
    out
}

/// The short and the long factor of each kept line. The signs are in the order of the layout, and the outer signs may be
/// left out.
pub fn factors(profile: &Profile, public: &[u8], signs: &[Fp]) -> (Secret<Vec<Fp>>, Secret<Vec<Fp>>) {
    ct::wiped!(131_072, {
        assert!(
            public.len() == profile.public_bytes() && signs.len() >= profile.outer(),
            "the sizes fit the profile"
        );
        let (q, weights, scale) = (profile.prime, profile.level_weights(), Fp::reduce(DIVISOR).inv());
        let mut short = Secret::new(vec![Fp::ZERO; profile.lines()]);
        let mut long = Secret::new(vec![Fp::ZERO; profile.lines()]);
        let mut kinds = vec![0; q];
        for a in 0..profile.directions {
            for b in 0..q {
                for c in 0..q {
                    kinds[c] = profile.kind(a, q * b + c);
                }
                let near = sums(profile, public, signs, &weights, &kinds, a, b, 0, SHORT);
                let far = sums(profile, public, signs, &weights, &kinds, a, b, SHORT, profile.levels);
                for c in 0..q {
                    if kinds[c] < KINDS {
                        let l = profile.place(a, q * b + c);
                        let first = profile.own_short.wrapping_mul(signs[profile.points() + l].value());
                        let second = profile.own_long.wrapping_mul(signs[profile.second() + l].value());
                        short[l] = scale * Fp::reduce(first.wrapping_add(near[c]));
                        long[l] = Fp::reduce(second.wrapping_add(far[c]));
                    }
                }
            }
        }
        (short, long)
    })
}

#[cfg(test)]
mod tests;
