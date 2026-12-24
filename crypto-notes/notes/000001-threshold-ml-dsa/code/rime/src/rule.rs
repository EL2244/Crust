//! The rule of the open form, which gives respond, excuse or abstain. It reads secrets, so each comparison is a mask,
//! both branches are computed, and only the result may show.
use crate::params::Place;
use core::hint::black_box;

/// 1 if x < y, else 0, from the borrows of two subtractions on 64-bit halves.
fn lt(x: u128, y: u128) -> u64 {
    let low = (x as u64 as u128).wrapping_sub(y as u64 as u128) >> 127;
    black_box(((x >> 64).wrapping_sub(y >> 64).wrapping_sub(low) >> 127) as u64)
}

/// x if bit is 1, else y.
fn select(bit: u64, x: u128, y: u128) -> u128 {
    let m = black_box(0u64.wrapping_sub(bit));
    let (x1, x0, y1, y0) = ((x >> 64) as u64, x as u64, (y >> 64) as u64, y as u64);
    (((y1 ^ (m & (x1 ^ y1))) as u128) << 64) | (y0 ^ (m & (x0 ^ y0))) as u128
}

/// max(x, 0).
fn at_least_zero(x: i128) -> u128 {
    select((x as u128 >> 127) as u64, 0, x as u128)
}

/// (x y) >> 96, for x at most 2^96 and y below 2^96.
fn mul_shr96(x: u128, y: u128) -> u128 {
    let (x1, x0, y1, y0) = (x >> 64, x as u64 as u128, y >> 64, y as u64 as u128);
    let low = x0 * y0;
    let mid = x1 * y0 + x0 * y1;
    let sum = (low >> 64) + (mid as u64 as u128);
    let high = x1 * y1 + (mid >> 64) + (sum >> 64);
    high * (1 << 32) + ((sum as u64 as u128) >> 32)
}

/// The integer square root of x, in 64 steps that each make a masked choice.
fn root(x: u128) -> u128 {
    let mut r = 0u128;
    for step in 0..64u32 {
        let c = r + (1u128 << (63 - step));
        r = select(lt(x, c * c), r, c);
    }
    r
}

/// About 2^96 exp(-x / (2^32 Z)), for x clamped to 0..2^80 - 1 and the table t of Z.
fn exp(t: &[u128; 80], x: i128) -> u128 {
    let x = at_least_zero(x);
    let x = select(lt(x, 1 << 80), x, (1 << 80) - 1);
    let mut a = 1u128 << 96;
    for j in 0..80 {
        a = select(((x >> j) & 1) as u64, mul_shr96(a, t[j]), a);
    }
    a
}

/// 1 if x <= 2^32 y, for y at most 2^96. The product reaches 2^128 only at y = 2^96, which the first term covers.
fn le_shl32(x: u128, y: u128) -> u64 {
    (y >> 96) as u64 | (1 ^ lt(y << 32, x))
}

/// The rule at a rank with the integer Z and its table t, on the exponent e and the squared shift q of the rejection
/// test, the blur g, the committed coin u and the private coin v. It gives 1 for respond, 2 for excuse and 3 for
/// abstain. A coin below the forcing level gives no excuse: the signer responds by the test that a shift of the greatest
/// allowed length would meet, which the blur imitates, so that abstentions are as frequent for each share. Above the
/// level it responds with the weight that brings the total to that of the plain test.
pub(crate) fn rule(p: &Place, z: u64, t: &[u128; 80], e: i64, q: i64, g: i64, u: u64, v: u64) -> u8 {
    decide(p, z, t, [e, q, g], u, v, 0)
}
/// The rule of the clear form, whose shares are halved: the blur's deviation is 2 isqrt(2^63 room Z).
pub(crate) fn rule_halved(p: &Place, z: u64, t: &[u128; 80], e: i64, q: i64, g: i64, u: u64, v: u64) -> u8 {
    decide(p, z, t, [e, q, g], u, v, 1)
}
/// The rule, where the blur's deviation is isqrt(2^(65 - 2 halved) room Z) times 2^halved.
fn decide(p: &Place, z: u64, t: &[u128; 80], eqg: [i64; 3], u: u64, v: u64, halved: u32) -> u8 {
    let (e, q, g) = (eqg[0], eqg[1], eqg[2]);
    let room = p.ceiling as i128 - at_least_zero(q as i128) as i128;
    let level = p.forcing as u128;
    let floor = level * (1 << 32);
    let r = root(at_least_zero(room) * (1 << (65 - 2 * halved)) * z as u128) << halved;
    let a = exp(t, e as i128 * (1 << 32));
    let blurred = exp(t, (e as i128 + room) * (1 << 32) + ((r as i128 * g as i128) >> 28) + 1);
    let least = select(lt(blurred, floor), blurred, floor);
    let rise = at_least_zero(blurred as i128 - floor as i128);
    // Where a < floor the difference may wrap, and select drops it.
    let gap = select(lt(a, floor), rise, a.wrapping_sub(least));
    let v = v as u128 + 1;
    let forced = le_shl32(level * v, blurred);
    let free = le_shl32(((1u128 << 64) - level) * v, gap);
    select(lt(u as u128, level), (3 ^ (forced << 1)) as u128, (2 ^ (free * 3)) as u128) as u8
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::accept::exps;

    const Z: u64 = 64 * 240_400_000;
    const PLACE: Place = Place {
        v: 240_400_000,
        ln_m: 6_992_200_000,
        nom: 0,
        nb: 0,
        ceiling: 28_761_000,
        forcing: 39_923 << 48,
    };

    #[test]
    fn the_steps_on_wide_words_meet_their_plain_forms() {
        let values = [0, 1, 2, u64::MAX as u128, 1 << 64, (1 << 96) - 1, 1 << 96, (1 << 127) + 5, u128::MAX];
        for x in values {
            let r = root(x);
            assert!(r * r <= x && (r + 1).checked_mul(r + 1).is_none_or(|next| next > x));
            assert_eq!(at_least_zero(x as i128), (x as i128).max(0) as u128);
            for y in values {
                assert_eq!(lt(x, y), u64::from(x < y));
                assert_eq!((select(1, x, y), select(0, x, y)), (x, y));
            }
        }
    }

    #[test]
    fn exp_follows_the_exponential_and_clamps() {
        let t = exps(Z);
        for e in [0u64, 1, Z / 3, Z, 20 * Z] {
            let (got, want) =
                (exp(&t, (e as i128) << 32) as f64 / 2f64.powi(96), (-(e as f64) / Z as f64).exp());
            assert!((got / want - 1.0).abs() < 1e-9, "{e}");
        }
        assert_eq!((exp(&t, -5), exp(&t, 1 << 100)), (1 << 96, 0));
    }

    /// With the longest shift and no blur, the chance of a response is that of the plain test, exp(-e / Z).
    #[test]
    fn the_outcomes_split_at_the_weights_of_the_plain_test() {
        let (t, level) = (exps(Z), PLACE.forcing as f64 / 2f64.powi(64));
        let coin = |x: f64| (x * 2f64.powi(64)) as u64;
        let at = |e: i64, u: f64, v: f64| rule(&PLACE, Z, &t, e, PLACE.ceiling as i64, 0, coin(u), coin(v));
        // A weight of 0.8 lies above the level: a forced coin always responds, and a free one takes the rest.
        let (e, cut) = ((-(0.8f64.ln()) * Z as f64) as i64, (0.8 - level) / (1.0 - level));
        assert_eq!([at(e, 0.1, 0.999), at(e, 0.9, cut - 1e-6), at(e, 0.9, cut + 1e-6)], [1, 1, 2]);
        // A weight of 0.3 lies below it: a forced coin responds or abstains, and a free one always excuses.
        let (e, cut) = ((-(0.3f64.ln()) * Z as f64) as i64, 0.3 / level);
        assert_eq!([at(e, 0.1, cut - 1e-6), at(e, 0.1, cut + 1e-6), at(e, 0.9, 1e-6)], [1, 3, 2]);
    }
}
